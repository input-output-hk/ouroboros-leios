{-# LANGUAGE DataKinds #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeApplications #-}

module Spec.LedgerReplay (ledgerReplay, fixture, fixtureGlobals, writeTestDB) where

import Cardano.Crypto.DSIGN (deriveVerKeyDSIGN, genKeyDSIGN, signedDSIGN)
import Cardano.Crypto.Seed (mkSeedFromBytes)
import qualified Cardano.Crypto.Hash as Crypto
import Cardano.Ledger.BaseTypes
  (Globals (..), Network (..), ProtVer (..), SlotNo (..), TxIx (..), Milliseconds32 (..), StrictMaybe (..), boundRational, mkActiveSlotCoeff, nonZero)
import Cardano.Ledger.Binary (serialize', decodeFullAnnotator)
import Cardano.Ledger.Coin (Coin (..))
import Cardano.Ledger.Credential (Credential (..), StakeReference (..))
import Cardano.Ledger.Dijkstra (DijkstraEra)
import Cardano.Ledger.Dijkstra.Core
import Cardano.Ledger.Dijkstra.PParams
  (ppMaxEndorserBlockReferencesSizeL, ppMaxEndorserBlockTxsSizeL, ppMaxEndorserBlockExUnitsL,
   ppLeiosAnnouncementPeriodLengthL, ppLeiosVotePeriodLengthL, ppLeiosDiffusionPeriodLengthL)
import Cardano.Ledger.Dijkstra.Tx (Tx (MkDijkstraTx), decodeDijkstraTopTxInBlock, toCBORForBlockInclusion)
import Cardano.Ledger.Dijkstra.Scripts (DijkstraPlutusPurpose (..))
import Cardano.Ledger.Alonzo.Scripts (AlonzoScript (..))
import Cardano.Ledger.Alonzo.Tx (ScriptIntegrity (..), hashScriptIntegrity)
import Cardano.Ledger.Alonzo.TxWits (TxDats (..), Redeemers (..))
import Cardano.Ledger.Alonzo.PParams (getLanguageView)
import Cardano.Ledger.Plutus.Data (Data (..), Datum (..))
import Cardano.Ledger.Plutus.Language (Language (..), SLanguage (..))
import Cardano.Ledger.Plutus.ExUnits (ExUnits (..), OrdExUnits (..))
import qualified PlutusLedgerApi.V1 as Plutus
import Test.Cardano.Ledger.Plutus (alwaysFailsPlutus, testingCostModels)
import Test.Cardano.Ledger.Plutus.Examples (alwaysSucceedsWithDatum)
import Cardano.Ledger.Hashes (unsafeMakeSafeHash)
import Cardano.Ledger.Keys (DSIGN, VKey (..))
import Cardano.Ledger.Keys.WitVKey (WitVKey (..))
import Cardano.Ledger.Shelley.LedgerState (LedgerState)
import Cardano.Ledger.Shelley.Rules (LedgerEnv (..))
import Cardano.Ledger.State (UTxO (..), utxoL)
import Cardano.Ledger.TxIn (TxId (..), TxIn (..))
import Cardano.Ledger.Val (inject)
import Cardano.Slotting.EpochInfo (EpochInfo (..), fixedEpochInfo)
import Cardano.Slotting.Slot (EpochSize (..), EpochNo (..))
import Cardano.Slotting.Time (RelativeTime (..), SystemStart (..), mkSlotLength)
import Control.Exception (bracket)
import ChainEvents (ChainEvent (..))
import Codec.CBOR.Encoding (encodeBytes, encodeMapLen, encodeWord32)
import Codec.CBOR.Write (toStrictByteString)
import qualified Data.Aeson as Aeson
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as LBS
import Data.Default (def)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromJust)
import qualified Data.Sequence.Strict as Seq
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as T
import qualified Database.SQLite3 as SQL
import Lens.Micro ((&), (.~), (^.))
import LeiosLedgerCapture
import LeiosLedgerReplay
import LeiosLedgerTrace
import LeiosLedgerGlobals
import System.Directory (doesFileExist)
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import Test.Hspec

fixtureGlobals :: Globals
fixtureGlobals = Globals
  { epochInfo = fixedEpochInfo (EpochSize 100) (mkSlotLength 1)
  , slotsPerKESPeriod = 100, stabilityWindow = 30, randomnessStabilisationWindow = 40
  , securityParameter = fromJust (nonZero 10), maxKESEvo = 62, quorum = 5
  , maxLovelaceSupply = 45000000000000000
  , activeSlotCoeff = mkActiveSlotCoeff (fromJust (boundRational (1 / 20)))
  , networkId = Testnet, systemStart = SystemStart (read "2020-01-01 00:00:00 UTC") }

fixture :: Bool -> Capture
fixture = fixtureOn Testnet

fixtureOn :: Network -> Bool -> Capture
fixtureOn network signed = Capture snap 1 (digest ebBytes) (hex ebBytes) [hex txBytes]
  where
    sk = genKeyDSIGN @DSIGN (mkSeedFromBytes (BS.replicate 32 1))
    vk = VKey (deriveVerKeyDSIGN sk)
    addr = Addr network (KeyHashObj (hashKey vk)) StakeRefNull
    input = TxIn (TxId (unsafeMakeSafeHash (Crypto.castHash (Crypto.hashWith @Crypto.Blake2b_256 id ("fixture-utxo" :: BS.ByteString))))) (TxIx 0)
    txBody = mkBasicTxBody @DijkstraEra @TopTx
      & inputsTxBodyL .~ Set.singleton input
      & outputsTxBodyL .~ Seq.singleton (mkBasicTxOut addr (inject (Coin 9000000)))
      & feeTxBodyL .~ Coin 1000000
    witness = WitVKey (VKey (deriveVerKeyDSIGN sk)) (signedDSIGN @DSIGN () (extractHash (hashAnnotated txBody)) sk)
    tx = mkBasicTx txBody & witsTxL . addrTxWitsL .~ (if signed then Set.singleton witness else Set.empty)
    v = eraProtVerLow @DijkstraEra
    txBytes = serialize' v (toCBORForBlockInclusion tx)
    txHash = Crypto.hashToBytes (Crypto.hashWith @Crypto.Blake2b_256 id txBytes)
    ebBytes = toStrictByteString (encodeMapLen 1 <> encodeBytes txHash <> encodeWord32 (fromIntegral (BS.length txBytes)))
    pp = def & ppMaxTxSizeL .~ 16384 & ppMaxBBSizeL .~ 1000000
      & ppMaxValSizeL .~ 5000
      & ppProtocolVersionL .~ ProtVer v 0
      & ppMaxEndorserBlockReferencesSizeL .~ 1000000
      & ppMaxEndorserBlockTxsSizeL .~ 1000000
      & ppLeiosAnnouncementPeriodLengthL .~ Milliseconds32 1000
      & ppLeiosVotePeriodLengthL .~ Milliseconds32 4000
      & ppLeiosDiffusionPeriodLengthL .~ Milliseconds32 7000
    state :: LedgerState DijkstraEra
    state = def & utxoL .~ UTxO (Map.singleton input (mkBasicTxOut addr (inject (Coin 10000000))))
    env = LedgerEnv (SlotNo 1) (Just (EpochNo 0)) (TxIx 0) pp def
    snap = either (error . show) id $ makeSnapshot 0 (digest "fixture-parent")
      (fixtureGlobals {networkId = network}) [EpochNo 0] Nothing env state def

status :: Capture -> Either Text Text
status = fmap outcome . replayCapture

chainedFixture :: Bool -> Capture
chainedFixture reversed = Capture (snapshot c) 1 (digest body) (hex body) (map hex transactions)
  where
    c = fixture True
    raw = either (error . show) id (unhex (head (transactionCBOR c)))
    v = eraProtVerLow @DijkstraEra
    tx1 :: Tx TopTx DijkstraEra
    tx1 = either (error . show) id $ decodeFullAnnotator v "fixture transaction"
      (fmap MkDijkstraTx <$> decodeDijkstraTopTxInBlock) (LBS.fromStrict raw)
    sk = genKeyDSIGN @DSIGN (mkSeedFromBytes (BS.replicate 32 1))
    addr = Addr Testnet (KeyHashObj (hashKey (VKey (deriveVerKeyDSIGN sk)))) StakeRefNull
    body2 = mkBasicTxBody @DijkstraEra @TopTx
      & inputsTxBodyL .~ Set.singleton (TxIn (txIdTx tx1) (TxIx 0))
      & outputsTxBodyL .~ Seq.singleton (mkBasicTxOut addr (inject (Coin 8000000)))
      & feeTxBodyL .~ Coin 1000000
    witness = WitVKey (VKey (deriveVerKeyDSIGN sk)) (signedDSIGN @DSIGN () (extractHash (hashAnnotated body2)) sk)
    tx2 = mkBasicTx body2 & witsTxL . addrTxWitsL .~ Set.singleton witness
    bytes2 = serialize' v (toCBORForBlockInclusion tx2)
    transactions = if reversed then [bytes2,raw] else [raw,bytes2]
    reference bytes = encodeBytes (Crypto.hashToBytes (Crypto.hashWith @Crypto.Blake2b_256 id bytes))
      <> encodeWord32 (fromIntegral (BS.length bytes))
    body = toStrictByteString (encodeMapLen 2 <> foldMap reference transactions)

collateralFixture :: Bool -> Capture
collateralFixture mixed = Capture snap 1 (digest body) (hex body) (map hex transactions)
  where
    base = fixture True
    v = eraProtVerLow @DijkstraEra
    sk = genKeyDSIGN @DSIGN (mkSeedFromBytes (BS.replicate 32 1))
    addr = Addr Testnet (KeyHashObj (hashKey (VKey (deriveVerKeyDSIGN sk)))) StakeRefNull
    script :: Script DijkstraEra
    script = PlutusScript (fromJust (mkPlutusScript (alwaysFailsPlutus @'PlutusV3 1)))
    succeeding :: Script DijkstraEra
    succeeding = PlutusScript (fromJust (mkPlutusScript (alwaysSucceedsWithDatum SPlutusV3)))
    scriptAddr = Addr Testnet (ScriptHashObj (hashScript script)) StakeRefNull
    input label = TxIn (TxId (unsafeMakeSafeHash (Crypto.castHash (Crypto.hashWith @Crypto.Blake2b_256 id label)))) (TxIx 0)
    spending = input ("script-input" :: BS.ByteString)
    collateral = input ("collateral-input" :: BS.ByteString)
    successInput = input ("success-input" :: BS.ByteString)
    successCollateral = input ("success-collateral" :: BS.ByteString)
    datum = Data (Plutus.I 42)
    scriptOut = mkBasicTxOut scriptAddr (inject (Coin 9000000))
      & datumTxOutL .~ DatumHash (hashAnnotated datum)
    env0 = either (error . show) id (decodeEnv v (ledgerEnvCBOR (snapshot base)))
    state0 = either (error . show) id (decodeSharedCBOR v (ledgerStateCBOR (snapshot base))) :: LedgerState DijkstraEra
    UTxO old = state0 ^. utxoL
    state = state0 & utxoL .~ UTxO (Map.insert spending scriptOut
      (Map.insert collateral (mkBasicTxOut addr (inject (Coin 2000000)))
      (Map.insert successInput
        (mkBasicTxOut (Addr Testnet (ScriptHashObj (hashScript succeeding)) StakeRefNull) (inject (Coin 9000000))
          & datumTxOutL .~ DatumHash (hashAnnotated datum))
      (Map.insert successCollateral (mkBasicTxOut addr (inject (Coin 2000000))) old))))
    units = ExUnits 10000000 10000000000
    pp = ledgerPp env0 & ppCostModelsL .~ testingCostModels [PlutusV3]
      & ppMaxTxExUnitsL .~ units & ppMaxBlockExUnitsL .~ units
      & ppMaxEndorserBlockExUnitsL .~ OrdExUnits (ExUnits 20000000 20000000000)
      & ppMaxCollateralInputsL .~ 3 & ppCollateralPercentageL .~ 150
    datums = TxDats (Map.singleton (hashAnnotated datum) datum)
    redeemers = Redeemers (Map.singleton (DijkstraSpending (AsIx 0)) (Data (Plutus.I 0), units))
    integrity = hashScriptIntegrity (ScriptIntegrity redeemers datums (Set.singleton (getLanguageView pp PlutusV3)))
    txBody = mkBasicTxBody @DijkstraEra @TopTx
      & inputsTxBodyL .~ Set.singleton spending
      & collateralInputsTxBodyL .~ Set.singleton collateral
      & outputsTxBodyL .~ Seq.singleton (mkBasicTxOut addr (inject (Coin 8000000)))
      & feeTxBodyL .~ Coin 1000000 & scriptIntegrityHashTxBodyL .~ SJust integrity
    witness = WitVKey (VKey (deriveVerKeyDSIGN sk)) (signedDSIGN @DSIGN () (extractHash (hashAnnotated txBody)) sk)
    tx = mkBasicTx txBody & isPhase2ValidTxL .~ Phase2Invalid
      & witsTxL . addrTxWitsL .~ Set.singleton witness
      & witsTxL . scriptTxWitsL .~ Map.singleton (hashScript script) script
      & witsTxL . datsTxWitsL .~ datums & witsTxL . rdmrsTxWitsL .~ redeemers
    encoded = serialize' v (toCBORForBlockInclusion tx)
    body2 = txBody & inputsTxBodyL .~ Set.singleton successInput
      & collateralInputsTxBodyL .~ Set.singleton successCollateral
    witness2 = WitVKey (VKey (deriveVerKeyDSIGN sk)) (signedDSIGN @DSIGN () (extractHash (hashAnnotated body2)) sk)
    tx2 = tx & bodyTxL .~ body2 & isPhase2ValidTxL .~ Phase2Valid
      & witsTxL . addrTxWitsL .~ Set.singleton witness2
      & witsTxL . scriptTxWitsL .~ Map.singleton (hashScript succeeding) succeeding
    encoded2 = serialize' v (toCBORForBlockInclusion tx2)
    transactions = encoded : [encoded2 | mixed]
    reference bytes = encodeBytes (Crypto.hashToBytes (Crypto.hashWith @Crypto.Blake2b_256 id bytes))
      <> encodeWord32 (fromIntegral (BS.length bytes))
    body = toStrictByteString (encodeMapLen (fromIntegral (length transactions)) <> foldMap reference transactions)
    snap = either (error . show) id $ makeSnapshot 0 (digest "fixture-parent") fixtureGlobals [EpochNo 0]
      Nothing (env0 {ledgerPp = pp}) state def

ledgerReplay :: Spec
ledgerReplay = describe "captured Dijkstra ledger replay" $ do
  it "round-trips lossless native capture data through JSON" $
    Aeson.eitherDecode (Aeson.encode (fixture True)) `shouldBe` Right (fixture True)
  it "accepts a signed native payment through both native and Agda ledger rules" $
    status (fixture True) `shouldBe` Right "Valid"
  it "uses the captured mainnet identity instead of the foreign spec's testnet default" $
    status (fixtureOn Mainnet True) `shouldBe` Right "Valid"
  it "replays chained transactions against the state produced by the previous transaction" $
    status (chainedFixture False) `shouldBe` Right "Valid"
  it "preserves EB reference order instead of sorting chained transactions" $
    status (chainedFixture True) `shouldBe` Right "Invalid"
  it "preserves a declared collateral-only transaction after real Plutus evaluation" $
    status (collateralFixture False) `shouldBe` Right "Valid"
  it "supports mixed native phase-2 outcomes in a single EB" $
    status (collateralFixture True) `shouldBe` Right "Valid"
  it "rejects a native transaction whose spending witness is missing" $
    status (fixture False) `shouldBe` Right "Invalid"
  it "does not treat a missing body as successful validation" $
    status ((fixture True) {transactionCBOR = []}) `shouldSatisfy` either (const True) (const False)
  it "binds the EB identity to its exact wire body" $
    status ((fixture True) {ebHash = digest "different EB"}) `shouldSatisfy` either (const True) (const False)
  it "rejects corrupt transaction bytes rather than trusting reference metadata" $
    status ((fixture True) {transactionCBOR = ["00"]}) `shouldSatisfy` either (const True) (const False)
  it "refuses a capture from a different formal ledger revision" $ do
    let c = fixture True
    status (c {snapshot = (snapshot c) {formalLedgerRevision = "other"}}) `shouldSatisfy` either (const True) (const False)
  it "feeds a computed Valid result into the protocol's connected backend" $
    protocolStatus True True `shouldBe` Right "ok"
  it "rejects voting when the actual native ledger submission is Invalid" $
    protocolStatus False True `shouldSatisfy` (/= Right "ok")
  it "allows abstention for an Invalid EB even at the voting deadline" $
    protocolStatus False False `shouldBe` Right "ok"
  it "still requires a vote for a Valid EB by the deadline" $
    protocolStatus True False `shouldSatisfy` (/= Right "ok")
  it "reports missing vote inputs instead of falling back to acceptAll" $
    verifyLedgerTrace config [] (events (boundFixture True) True) `shouldSatisfy` either (const True) (const False)
  it "refuses a snapshot bound to another native header" $ do
    let c = boundFixture True
        wrong = c {snapshot = (snapshot c) {contextHash = digest "another parent"}}
    verifyLedgerTrace config [wrong] (events c True) `shouldSatisfy` either (const True) (const False)
  it "reads and verifies a complete native LeiosDB closure in reference order" $
    withSystemTempDirectory "leios-replay" $ \dir -> do
      let file = dir </> "leios.db"
      writeTestDB file False
      actual <- readClosure file (ebHash (fixture True))
      actual `shouldBe` captureBytes (fixture True)
  it "detects an allocated but zero-filled LeiosDB closure" $
    withSystemTempDirectory "leios-replay" $ \dir -> do
      let file = dir </> "leios.db"
      writeTestDB file True
      actual <- readClosure file (ebHash (fixture True))
      actual `shouldSatisfy` either (const True) (const False)
  it "does not create a database when the requested partition is absent" $
    withSystemTempDirectory "leios-replay" $ \dir -> do
      let file = dir </> "absent.db"
      actual <- readClosure file (ebHash (fixture True))
      actual `shouldSatisfy` either (const True) (const False)
      doesFileExist file `shouldReturn` False
  it "fails on missing epoch interpretation instead of inventing a schedule" $ do
    let c = fixture True
        snap = snapshot c
    status (c {snapshot = snap {snapshotGlobals = (snapshotGlobals snap) {capturedEpochs = []}}})
      `shouldSatisfy` either (const True) (const False)
  it "preserves changing epoch sizes and slot lengths in captured history" $ do
    let captured = snapshotGlobals (snapshot (fixture True))
        history = captured {capturedEpochs =
          [CapturedEpoch 0 0 100 (0,1) (1,1),CapturedEpoch 1 100 50 (100,1) (2,1)]}
    case restoreGlobals history of
      Left e -> expectationFailure (T.unpack e)
      Right globals -> do
        epochInfoSize_ (epochInfo globals) (EpochNo 1) `shouldBe` Right (EpochSize 50)
        epochInfoSlotToRelativeTime_ (epochInfo globals) (SlotNo 125) `shouldBe` Right (RelativeTime 150)
        epochInfoEpoch_ (epochInfo globals) (SlotNo 150) `shouldSatisfy` either (const True) (const False)
  it "does not silently discard unresolved votes in full replay mode" $
    parseReplayLog "{\"ns\":\"Consensus.LeiosKernel.Voted\",\"data\":{\"vote\":{\"rbHash\":\"missing\"}}}\n"
      `shouldSatisfy` either (const True) (const False)
  it "requires the complete closure, not just an acquired reference body" $ do
    let c = boundFixture True
    verifyLedgerTrace config [c] (filter (\e -> case e of CEBTxsAcquired{} -> False; _ -> True) (events c True))
      `shouldSatisfy` either (const True) (const False)
  it "uses an explicit validation-completion event instead of inferring one from a vote" $ do
    let c = boundFixture True
    verifyLedgerTrace config [c] (filter (\e -> case e of CEBValidated{} -> False; _ -> True) (events c True))
      `shouldSatisfy` either (const True) (const False)
  it "parses closure availability and validation completion from native output" $
    parseReplayLog
      "{\"ns\":\"Consensus.LeiosKernel.BlockTxsAcquired\",\"data\":{\"ebHash\":\"eb\",\"ebSlot\":1}}\n{\"ns\":\"Consensus.LeiosKernel.EbValidated\",\"data\":{\"ebHash\":\"eb\",\"ebSlot\":1}}\n"
      `shouldBe` Right [CEBTxsAcquired "eb" 1,CEBValidated "eb" 1]
  it "does not silently discard malformed vote events" $
    parseReplayLog "{\"ns\":\"Consensus.LeiosKernel.Voted\",\"data\":{}}\n"
      `shouldSatisfy` either (const True) (const False)

writeTestDB :: FilePath -> Bool -> IO ()
writeTestDB file corrupt = bracket (SQL.open (T.pack file)) SQL.close $ \db -> do
  let c = fixture True
      (body,txs) = either (error . show) id (captureBytes c)
      key = either (error . show) id (hashBytes (ebHash c))
      closure = BS.concat txs
      stored = if corrupt then BS.replicate (BS.length closure) 0 else closure
  SQL.exec db "CREATE TABLE ebBodies (ebHashBytes BLOB PRIMARY KEY, body BLOB NOT NULL)"
  SQL.exec db "CREATE TABLE ebClosures (ebHashBytes BLOB PRIMARY KEY, txs BLOB NOT NULL)"
  let insert query blobs = bracket (SQL.prepare db query) SQL.finalize $ \stmt -> do
        SQL.bind stmt (map SQL.SQLBlob blobs)
        _ <- SQL.step stmt
        pure ()
  insert "INSERT INTO ebBodies VALUES (?,?)" [key,body]
  insert "INSERT INTO ebClosures VALUES (?,?)" [key,stored]

boundFixture :: Bool -> Capture
boundFixture valid = let c = fixture valid in c {snapshot = (snapshot c) {contextSlot = 1}}

config :: ProtocolConfig
config = ProtocolConfig 2 [1000000000,1000000000,1000000000] 1 4 7 1000000 (Just [0,1,2])

events :: Capture -> Bool -> [ChainEvent]
events c voted =
  [CSlot 0,CSlot 1,CAnnouncementAccepted (ebHash c) 1,CEBAcquired (ebHash c) 1,CEBTxsAcquired (ebHash c) 1,
   CAdopted (contextHash (snapshot c)) 1 Nothing,CNewTip (contextHash (snapshot c)) 1,
   CSlot 2,CSlot 3,CSlot 4]
  ++ (if voted then [CEBValidated (ebHash c) 1,CVoted (ebHash c) 1] else [])
  ++ [CSlot s | s <- [5..8]]

protocolStatus :: Bool -> Bool -> Either Text Text
protocolStatus valid voted = do
  let c = boundFixture valid
  (_,(_, (status',_))) <- verifyLedgerTrace config [c] (events c voted)
  pure status'
