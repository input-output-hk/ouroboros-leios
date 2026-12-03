{-# LANGUAGE DataKinds #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Capture a historical/current ledger snapshot through one acquired local
-- state query. The point returned by that query, not a separately read tip,
-- labels the snapshot. The node must still retain the requested ledger point.
module Node (captureNodeSnapshot) where

import qualified Cardano.Api as Api
import qualified Cardano.Crypto.Hash as Crypto
import Cardano.Ledger.BaseTypes (Network (..), StrictMaybe (..))
import Cardano.Ledger.Conway.Governance (constitutionGovStateL, constitutionGuardrailsScriptHashL, mkEnactState)
import Cardano.Ledger.Core (ScriptHash (..))
import qualified Cardano.Ledger.Shelley.API as Native
import Cardano.Ledger.Shelley.Genesis (mkShelleyGlobals)
import Cardano.Ledger.State (utxoL)
import Cardano.Slotting.Slot (EpochNo (..), SlotNo (..))
import Control.Monad (unless)
import Data.Aeson (eitherDecodeFileStrict')
import Data.Bifunctor (first)
import qualified Data.ByteString.Short as SBS
import Data.Text (Text)
import qualified Data.Text as T
import Data.Word (Word64)
import Lens.Micro ((^.), (&), (.~))
import LeiosLedgerCapture

captureNodeSnapshot :: FilePath -> FilePath -> Maybe (Word64,Text) -> [Word64]
                    -> IO (Either Text Snapshot)
captureNodeSnapshot socket genesisFile requested epochs = do
  decoded <- eitherDecodeFileStrict' genesisFile
  case decoded of
    Left e -> pure (Left (T.pack e))
    Right (genesis :: Api.ShelleyGenesis) -> case targetPoint of
      Left e -> pure (Left e)
      Right target -> do
        let network = case Native.sgNetworkId genesis of
              Mainnet -> Api.Mainnet
              Testnet -> Api.Testnet (Api.NetworkMagic (Native.sgNetworkMagic genesis))
            conn = Api.LocalNodeConnectInfo
              { Api.localConsensusModeParams = Api.CardanoModeParams (Api.EpochSlots 21600)
              , Api.localNodeNetworkId = network, Api.localNodeSocketPath = Api.File socket }
        queried <- Api.executeLocalStateQueryExpr conn target $ do
          point <- Api.queryChainPoint
          history <- Api.queryEraHistory
          state <- Api.queryDebugLedgerState Api.ShelleyBasedEraDijkstra
          -- DebugNewEpochState is a QFNoTables query in this consensus
          -- revision: its in-state UTxO is unstowed. Fetch the table through
          -- the same acquired point and stow it before serializing replay.
          utxo <- Api.queryExpr (Api.QueryInEra (Api.QueryInShelleyBasedEra
            Api.ShelleyBasedEraDijkstra (Api.QueryUTxO Api.QueryUTxOWhole)))
          pure (point,history,state,utxo)
        pure $ do
          (pointResult, historyResult, stateResult, utxoResult) <- first (T.pack . show) queried
          point <- first (T.pack . show) pointResult
          history <- first (T.pack . show) historyResult
          serialised <- first (T.pack . show) stateResult >>= first (T.pack . show)
          utxo <- first (T.pack . show) utxoResult >>= first (T.pack . show)
          Api.DebugLedgerState nes <- first (T.pack . show) (Api.decodeDebugLedgerState serialised)
          let globals = mkShelleyGlobals genesis (Api.unLedgerEpochInfo (Api.toLedgerEpochInfo history))
              (slot,hash) = case point of
                Api.ChainPointAtGenesis -> (0,T.replicate 64 "0")
                Api.ChainPoint (Api.SlotNo s) h -> (s,hex (Api.serialiseToRawBytes h))
              env = Native.mkMempoolEnv nes (SlotNo slot)
              state = Native.mkMempoolState nes & utxoL .~ Api.toLedgerUTxO Api.ShelleyBasedEraDijkstra utxo
              gov = Native.utxosGovState (Native.lsUTxOState state)
              policy = case gov ^. constitutionGovStateL . constitutionGuardrailsScriptHashL of
                SNothing -> Nothing
                SJust (ScriptHash h) -> Just (hex (Crypto.hashToBytes h))
              covered = if null epochs then [Native.nesEL nes] else map EpochNo epochs
          case requested of
            Nothing -> pure ()
            Just wanted -> unless (wanted == (slot,hash)) $ Left "node returned a different ledger point"
          makeSnapshot slot hash globals covered policy env state (mkEnactState gov)
  where
    targetPoint = case requested of
      Nothing -> Right Api.VolatileTip
      Just (s,h) -> do
        bytes <- hashBytes h
        pure (Api.SpecificPoint (Api.ChainPoint (Api.SlotNo s) (Api.HeaderHash (SBS.toShort bytes))))
