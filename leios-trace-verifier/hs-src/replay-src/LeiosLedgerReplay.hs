{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Native validation followed by execution of the formal Dijkstra EB rule.
-- Translation is the native ledger's pinned conformance translation. Native
-- validation supplies the concrete cryptographic/script/serialization checks
-- that the executable formal ledger deliberately abstracts from.
module LeiosLedgerReplay where

import qualified Cardano.Crypto.Hash as Crypto
import Cardano.Crypto.Util (bytesToNatural)
import Cardano.Ledger.BaseTypes (Globals (..), Network (..), StrictMaybe (..), SlotNo (..))
import Cardano.Slotting.EpochInfo (EpochInfo (..))
import Cardano.Slotting.Slot (EpochNo (..), EpochSize (..))
import Cardano.Slotting.Time (getSlotLength)
import Cardano.Ledger.Allegra.Scripts (ValidityInterval (..))
import Cardano.Ledger.Binary (decodeFullAnnotator)
import Cardano.Ledger.Core (Tx, TopTx, ScriptHash (..), eraProtVerLow)
import Cardano.Ledger.Dijkstra (DijkstraEra)
import Cardano.Ledger.Dijkstra.Core (txIdTx, bodyTxL, vldtTxBodyL, subTransactionsTxBodyL)
import Cardano.Ledger.Dijkstra.PParams
  (ppMaxEndorserBlockReferencesSizeL, ppMaxEndorserBlockTxsSizeL)
import Cardano.Ledger.Dijkstra.Tx (Tx (MkDijkstraTx), decodeDijkstraTopTxInBlock)
import qualified Cardano.Ledger.Shelley.API as Native
import Cardano.Ledger.Conway.Governance (EnactState)
import Cardano.Ledger.State (utxoG)
import Control.Monad (foldM, unless)
import qualified Control.State.Transition as STS
import Data.Aeson
import Data.Foldable (toList)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as LBS
import qualified Data.Set as Set
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as T
import GHC.Generics (Generic)
import Data.Word (Word64)
import Data.Ratio (denominator, numerator)
import Lens.Micro ((^.))
import LeiosLedgerCapture
import LeiosLedgerGlobals
import qualified MAlonzo.Code.Ledger.Dijkstra.Foreign.API as Spec
import MAlonzo.Code.Leios.Ledger.Replay (ReplayParameters (MkReplayParameters), replayDijkstraEB)
import Test.Cardano.Ledger.Conformance.SpecTranslate.Base
  (SpecTranslate (..), runSpecTransM)
import Test.Cardano.Ledger.Conformance.SpecTranslate.Core (vkeyFromInteger, signatureFromInteger)
import Test.Cardano.Ledger.Conformance.SpecTranslate.Dijkstra.Ledger ()
import Test.Cardano.Ledger.Conformance.Utils (integerToHash)
import Cardano.Crypto.DSIGN (SignedDSIGN (..), verifySignedDSIGN)
import Cardano.Ledger.Keys (DSIGN, VKey (..))

data ReplayResult = ReplayResult
  { replayEB :: Text
  , replayContext :: Text
  , replaySlot :: Integer
  , outcome :: Text
  , detail :: Text
  } deriving (Eq, Show, Generic)

instance ToJSON ReplayResult

result :: Capture -> Text -> Text -> ReplayResult
result Capture{..} status message = ReplayResult
  ebHash (contextHash snapshot) (toInteger observedSlot) status message

-- | Malformed/missing input is reported separately from a ledger rejection.
-- No exception or translation failure is ever mapped to a Valid response.
replayCapture :: Capture -> Either Text ReplayResult
replayCapture capture = do
  globals <- restoreGlobals (snapshotGlobals (snapshot capture))
  replayCaptureWith globals capture

replayCaptureWith :: Globals -> Capture -> Either Text ReplayResult
replayCaptureWith globals capture@Capture{snapshot = snap@Snapshot{..}, ..} = do
  v <- snapshotVersion snap
  (body, rawTxs) <- captureBytes capture
  env <- decodeEnv v ledgerEnvCBOR
  state <- decodeSharedCBOR v ledgerStateCBOR
  enact <- decodeCBOR v enactStateCBOR :: Either Text (EnactState DijkstraEra)
  network <- case snapshotNetwork of
    "mainnet" -> Right Mainnet
    "testnet" -> Right Testnet
    _ -> Left "unsupported network"
  unless (network == networkId globals) $ Left "snapshot and genesis networks differ"
  policy <- traverse (\h -> do
    bytes <- hashBytes h
    maybe (Left "invalid policy hash") (Right . ScriptHash) (Crypto.hashFromBytes bytes)) policyHash
  nativeTxs <- traverse decodeTx rawTxs
  let SlotNo environmentSlot = Native.ledgerSlotNo env
  unless (contextSlot <= environmentSlot && environmentSlot <= observedSlot) $
    Left "ledger environment slot is outside the captured context/observation interval"
  epoch <- epochInfoEpoch_ (epochInfo globals) (Native.ledgerSlotNo env)
  EpochSize slots <- epochInfoSize_ (epochInfo globals) epoch
  slotDuration <- epochInfoSlotLength_ (epochInfo globals) (Native.ledgerSlotNo env)
  let milliseconds = toRational (getSlotLength slotDuration) * 1000
  unless (slots > 0 && denominator milliseconds == 1 && numerator milliseconds > 0) $
    Left "formal ledger replay requires positive epochs and integral millisecond slot lengths"
  -- Plutus validity-interval conversion must not fail because a capture
  -- omitted history. Such missing input is not a ledger rejection.
  sequence_ [mapM_ (epochInfoSlotToRelativeTime_ (epochInfo globals)) (intervalSlots interval)
    | tx <- nativeTxs
    , interval <- (tx ^. bodyTxL . vldtTxBodyL)
        : [sub ^. bodyTxL . vldtTxBodyL | sub <- toList (tx ^. bodyTxL . subTransactionsTxBodyL)]]
  ids <- traverse (runSpecTransM @DijkstraEra () . toSpecRep . txIdTx) nativeTxs
  unless (Set.size (Set.fromList ids) == length ids) $
    Left "duplicate transaction-body identity in EB"
  let pp = Native.ledgerPp env
      checkedNative
        | toInteger (BS.length body) > toInteger (pp ^. ppMaxEndorserBlockReferencesSizeL) =
            Left "EB wire body exceeds the captured protocol parameter"
        | sum (map (toInteger . BS.length) rawTxs) > toInteger (pp ^. ppMaxEndorserBlockTxsSizeL) =
            Left "EB wire transaction closure exceeds the captured protocol parameter"
        | otherwise = validateNative globals env state nativeTxs
  case checkedNative of
    Left e -> pure (result capture "Invalid" ("native Dijkstra validation: " <> e))
    Right _ -> do
      specEnv <- runSpecTransM @DijkstraEra (toStrictMaybe policy, enact) (toSpecRep env)
      specState <- runSpecTransM @DijkstraEra network (toSpecRep state)
      specTxs <- traverse (runSpecTransM @DijkstraEra () . toSpecRep) nativeTxs
      phaseOutcomes <- foldM addPhase Map.empty
        [(ident,Spec.txtopIsValid tx)
        | tx <- specTxs
        , let body' = Spec.txtopTxBody tx
        , ident <- Spec.txbtopTxId body'
            : [Spec.txbsubTxId (Spec.txsubTxBody sub) | sub <- Spec.txbtopTxSubTransactions body']]
      let hashes = zip ids (map (toInteger . bytesToNatural . Crypto.hashToBytes . Crypto.hashWith @Crypto.Blake2b_256 id) rawTxs)
          parameters = MkReplayParameters
            (toInteger slots - 1) (numerator milliseconds - 1)
            (case network of Testnet -> 0; Mainnet -> 1)
            (toInteger (maxLovelaceSupply globals)) (toInteger (quorum globals))
            (toInteger (maxKESEvo globals)) (toInteger (slotsPerKESPeriod globals))
            (toInteger (stabilityWindow globals)) (toInteger (randomnessStabilisationWindow globals))
          epochOfSlot s
            | s < 0 || s > toInteger (maxBound :: Word64) = error "formal ledger requested an out-of-range native slot"
            | otherwise = case epochInfoEpoch_ (epochInfo globals) (SlotNo (fromInteger s)) of
                Left e -> error (T.unpack e)
                Right (EpochNo e) -> toInteger e
          phaseOfTransaction ident = case Map.lookup ident phaseOutcomes of
            Nothing -> error "formal script evaluation has no checked native transaction context"
            Just valid -> valid
      case replayDijkstraEB externalFunctions epochOfSlot phaseOfTransaction parameters specEnv specState specTxs hashes (toInteger (BS.length body)) of
        Spec.Success _ -> pure (result capture "Valid" "native Dijkstra and formal EB transition accepted")
        Spec.Failure e -> pure (result capture "Invalid" ("formal Dijkstra validation: " <> e))
  where
    decodeTx :: BS.ByteString -> Either Text (Tx TopTx DijkstraEra)
    decodeTx = either (Left . T.pack . show) Right
      . decodeFullAnnotator (eraProtVerLow @DijkstraEra) "Leios transaction"
          (fmap MkDijkstraTx <$> decodeDijkstraTopTxInBlock)
      . LBS.fromStrict
    strictSlots SNothing = []
    strictSlots (SJust slot) = [slot]
    intervalSlots (ValidityInterval before after) = strictSlots before ++ strictSlots after
    addPhase table (ident,valid) = case Map.lookup ident table of
      Just old | old /= valid -> Left "ambiguous phase-2 outcome for a reused subtransaction identity"
      _ -> Right (Map.insert ident valid table)

validateNative :: Globals -> Native.LedgerEnv DijkstraEra -> Native.LedgerState DijkstraEra
               -> [Tx TopTx DijkstraEra] -> Either Text (Native.LedgerState DijkstraEra)
validateNative globals env initial txs = foldM apply initial txs
  where
    apply state tx = do
      let annotated = Native.mkStAnnTx (epochInfo globals) (systemStart globals)
            (Native.ledgerPp env) (state ^. utxoG) mempty tx
      -- Use the block LEDGER rule, not MEMPOOL's additional admission
      -- policy (which, for example, rejects transactions with no UTxO inputs).
      either (Left . T.pack . show) (Right . fst) $
        Native.ruleApplyTxValidation @"LEDGER" STS.ValidateAll globals env state annotated

-- Signatures are verified against their translated body hashes. Phase-2
-- outcomes are supplied separately per transaction after native validation;
-- the legacy foreign instance's single Plutus Boolean is not consulted.
externalFunctions :: Spec.ExternalFunctions
externalFunctions = Spec.dummyExternalFunctions
  { Spec.extIsSigned = \vk h sig -> case (vkeyFromInteger vk, integerToHash h, signatureFromInteger sig) of
      (Just key, Just hash, Just signature) ->
        either (const False) (const True) $
          verifySignedDSIGN @DSIGN @(Crypto.Hash Crypto.Blake2b_256 BS.ByteString)
            () (unVKey key) hash (SignedDSIGN signature)
      _ -> False }

-- 'StrictMaybe' is the native policy type expected by SpecTranslate.
toStrictMaybe :: Maybe a -> StrictMaybe a
toStrictMaybe Nothing = SNothing
toStrictMaybe (Just x) = SJust x
