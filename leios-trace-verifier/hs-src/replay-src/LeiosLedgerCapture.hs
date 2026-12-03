{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Lossless native capture format. Snapshot creation is a typed API that
-- can be called at a node validation boundary; the command-line exporter
-- adds bodies from either LeiosDB partition to a saved snapshot.
module LeiosLedgerCapture where

import Cardano.Crypto.Hash (Blake2b_256, hashToBytes, hashWith)
import Cardano.Ledger.BaseTypes (Globals (..), Network (..))
import Cardano.Slotting.Slot (EpochNo)
import Cardano.Slotting.EpochInfo (EpochInfo (..))
import Cardano.Ledger.Binary
  (DecCBOR (..), DecShareCBOR (..), Decoder, Version, decodeFull', decodeFullDecoder',
   decodeListLenOf, getVersion64, serialize')
import Cardano.Ledger.Core (eraProtVerLow)
import Cardano.Ledger.Conway.Governance (EnactState)
import Cardano.Ledger.Dijkstra (DijkstraEra)
import Cardano.Ledger.Shelley.LedgerState (LedgerState)
import Cardano.Ledger.Shelley.Rules (LedgerEnv (..))
import Control.Exception (bracket, try)
import Control.Monad (replicateM, unless, when)
import Data.Aeson
import qualified Data.ByteString as BS
import qualified Data.ByteString.Base16 as B16
import qualified Data.ByteString.Lazy as LBS
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import Data.Word (Word64)
import qualified Codec.CBOR.Decoding as CBOR
import qualified Codec.CBOR.Read as CBOR
import qualified Database.SQLite3 as SQL
import GHC.Generics (Generic)
import LeiosLedgerGlobals

nativeRevision, specRevision :: Text
nativeRevision = "9df9f98cce86c5f2195142b2c02dd9b39dd9dc7c"
specRevision = "ec066122d49631e9846a0218100901aedd2c5cce"

data Snapshot = Snapshot
  { formatVersion :: Int
  , nativeLedgerRevision :: Text
  , formalLedgerRevision :: Text
  , cborVersion :: Word64
  , contextSlot :: Word64
  , contextHash :: Text
  , snapshotNetwork :: Text
  , ledgerEnvCBOR :: Text
  , ledgerStateCBOR :: Text
  , enactStateCBOR :: Text
  , policyHash :: Maybe Text
  , snapshotGlobals :: CapturedGlobals
  } deriving (Eq, Show, Generic)

instance ToJSON Snapshot
instance FromJSON Snapshot

data Capture = Capture
  { snapshot :: Snapshot
  , observedSlot :: Word64
  , ebHash :: Text
  , ebBodyCBOR :: Text
  , transactionCBOR :: [Text]
  } deriving (Eq, Show, Generic)

instance ToJSON Capture
instance FromJSON Capture

hex :: BS.ByteString -> Text
hex = TE.decodeUtf8 . B16.encode

unhex :: Text -> Either Text BS.ByteString
unhex t = case B16.decode (TE.encodeUtf8 t) of
  Left e -> Left (T.pack e)
  Right b -> Right b

digest :: BS.ByteString -> Text
digest = hex . hashToBytes . hashWith @Blake2b_256 id

hashBytes :: Text -> Either Text BS.ByteString
hashBytes t = do
  b <- unhex t
  unless (BS.length b == 32 && hex b == t) $
    Left "expected a canonical, lowercase 32-byte hash"
  pure b

-- | The snapshot records the actual environment and ledger state supplied
-- to validation, including the ticked slot, protocol parameters, treasury,
-- certificate and governance state. Do not reconstruct these from a tip
-- queried after the validation has already happened.
makeSnapshot :: Word64 -> Text -> Globals -> [EpochNo] -> Maybe Text
             -> LedgerEnv DijkstraEra -> LedgerState DijkstraEra
             -> EnactState DijkstraEra -> Either Text Snapshot
makeSnapshot pointSlot pointHash globals epochs policy env state enact = do
  _ <- hashBytes pointHash
  _ <- traverse hashBytes policy
  currentEpoch <- epochInfoEpoch_ (epochInfo globals) (ledgerSlotNo env)
  g <- captureGlobals globals (currentEpoch : epochs)
  let v = eraProtVerLow @DijkstraEra
  pure Snapshot
    { formatVersion = 1, nativeLedgerRevision = nativeRevision
    , formalLedgerRevision = specRevision, cborVersion = getVersion64 v
    , contextSlot = pointSlot, contextHash = pointHash
    , snapshotNetwork = case networkId globals of Mainnet -> "mainnet"; Testnet -> "testnet"
    , ledgerEnvCBOR = hex (serialize' v env)
    , ledgerStateCBOR = hex (serialize' v state)
    , enactStateCBOR = hex (serialize' v enact), policyHash = policy, snapshotGlobals = g }

decodeCBOR :: forall a. DecCBOR a => Version -> Text -> Either Text a
decodeCBOR v h = do
  b <- unhex h
  either (Left . T.pack . show) Right (decodeFull' v b)

decodeSharedCBOR :: forall a. DecShareCBOR a => Version -> Text -> Either Text a
decodeSharedCBOR v h = do
  b <- unhex h
  either (Left . T.pack . show) Right $
    decodeFullDecoder' v "shared ledger state" (decShareCBOR mempty) b

snapshotVersion :: Snapshot -> Either Text Version
snapshotVersion Snapshot{..} = do
  unless (formatVersion == 1) $ Left "unsupported capture format version"
  unless (nativeLedgerRevision == nativeRevision && formalLedgerRevision == specRevision) $
    Left "capture and replay must use the same native/formal ledger revisions"
  _ <- hashBytes contextHash
  unless (snapshotNetwork == "mainnet" || snapshotNetwork == "testnet") $
    Left "snapshotNetwork must be mainnet or testnet"
  unless (cborVersion == getVersion64 (eraProtVerLow @DijkstraEra)) $
    Left "capture CBOR version differs from the pinned Dijkstra era"
  pure (eraProtVerLow @DijkstraEra)

decodeEnv :: Version -> Text -> Either Text (LedgerEnv DijkstraEra)
decodeEnv v h = do
  b <- unhex h
  either (Left . T.pack . show) Right $ decodeFullDecoder' v "LedgerEnv" decoder b
  where
    decoder :: forall s. Decoder s (LedgerEnv DijkstraEra)
    decoder = do
      decodeListLenOf 5
      LedgerEnv <$> decCBOR <*> decCBOR <*> decCBOR <*> decCBOR <*> decCBOR

-- | Decode the prototype's exact EB wire format, preserving reference order.
decodeReferences :: BS.ByteString -> Either Text [(BS.ByteString, Integer)]
decodeReferences b = case CBOR.deserialiseFromBytes decoder (LBS.fromStrict b) of
  Left e -> Left (T.pack (show e))
  Right (rest, refs) -> do
    unless (LBS.null rest) $ Left "trailing bytes after EB body"
    when (null refs) $ Left "empty EB"
    unless (Set.size (Set.fromList (map fst refs)) == length refs) $
      Left "duplicate transaction reference in EB"
    pure refs
  where
    decoder :: forall s. CBOR.Decoder s [(BS.ByteString, Integer)]
    decoder = do
      n <- CBOR.decodeMapLen
      replicateM n $ do
        h <- CBOR.decodeBytes
        unless (BS.length h == 32) $ fail "transaction reference must be 32 bytes"
        size <- CBOR.decodeWord32
        pure (h, toInteger size)

-- | Returns verified bytes in EB order. Missing/zero-filled closures are
-- capture errors, not invalid transactions and never successful validation.
captureBytes :: Capture -> Either Text (BS.ByteString, [BS.ByteString])
captureBytes Capture{..} = do
  _ <- snapshotVersion snapshot
  _ <- hashBytes ebHash
  body <- unhex ebBodyCBOR
  unless (digest body == ebHash) $ Left "EB hash does not match captured body"
  refs <- decodeReferences body
  txs <- traverse unhex transactionCBOR
  unless (length refs == length txs) $ Left "incomplete EB transaction set"
  sequence_ [do
    unless (toInteger (BS.length tx) == size) $ Left "transaction wire size does not match EB reference"
    unless (digest tx == hex h) $ Left "transaction wire hash does not match EB reference"
    | ((h, size), tx) <- zip refs txs]
  pure (body, txs)

-- | Read a consistent, read-only view of one LeiosDB partition. The schema
-- is pinned to the same prototype as the verifier. Split the closure using
-- the declared lengths and verify *every* hash, rather than trusting the
-- database's acquisition marker or its potentially zero-filled BLOB.
readClosure :: FilePath -> Text -> IO (Either Text (BS.ByteString, [BS.ByteString]))
readClosure path hash = do
  checked <- try (readClosure' path hash)
  pure $ case checked of
    Left (e :: SQL.SQLError) -> Left (T.pack (show e))
    Right found -> found

readClosure' :: FilePath -> Text -> IO (Either Text (BS.ByteString, [BS.ByteString]))
readClosure' path hash = case hashBytes hash of
  Left e -> pure (Left e)
  Right bytes -> bracket (SQL.open2 (T.pack path) [SQL.SQLOpenReadOnly] SQL.SQLVFSDefault) SQL.close $ \db ->
    bracket (SQL.prepare db
      "SELECT b.body,c.txs FROM ebBodies b JOIN ebClosures c ON b.ebHashBytes=c.ebHashBytes WHERE b.ebHashBytes=?")
      SQL.finalize $ \stmt -> do
        SQL.bind stmt [SQL.SQLBlob bytes]
        step <- SQL.step stmt
        case step of
          SQL.Done -> pure (Left "EB body or transaction closure is absent from this partition")
          SQL.Row -> do
            columns <- SQL.columns stmt
            pure $ case columns of
              [SQL.SQLBlob body, SQL.SQLBlob closure] -> do
                unless (digest body == hash) $ Left "LeiosDB EB hash mismatch"
                refs <- decodeReferences body
                let sizes = map (fromInteger . snd) refs
                    bounds = scanl (+) 0 sizes
                    txs = [BS.take size (BS.drop offset closure) | (offset, size) <- zip bounds sizes]
                unless (toInteger (BS.length closure) == sum (map snd refs)) $
                  Left "LeiosDB closure length mismatch"
                unless (and [digest tx == hex h | ((h, _), tx) <- zip refs txs]) $
                  Left "LeiosDB closure is incomplete or corrupt"
                pure (body, txs)
              _ -> Left "unexpected LeiosDB row shape"

readCapture :: FilePath -> IO (Either Text Capture)
readCapture path = either (Left . T.pack) Right . eitherDecode <$> LBS.readFile path

validateSnapshot :: Snapshot -> Either Text ()
validateSnapshot snap = do
  v <- snapshotVersion snap
  _ <- restoreGlobals (snapshotGlobals snap)
  _ <- decodeEnv v (ledgerEnvCBOR snap)
  _ <- decodeSharedCBOR v (ledgerStateCBOR snap) :: Either Text (LedgerState DijkstraEra)
  _ <- decodeCBOR v (enactStateCBOR snap) :: Either Text (EnactState DijkstraEra)
  pure ()

writeSnapshot :: FilePath -> Snapshot -> IO ()
writeSnapshot path snap = case validateSnapshot snap of
  Left e -> ioError (userError (T.unpack e))
  Right _ -> LBS.writeFile path (encode snap <> "\n")

writeCapture :: FilePath -> Capture -> IO ()
writeCapture path c = case captureBytes c of
  Left e -> ioError (userError (T.unpack e))
  Right _ -> LBS.writeFile path (encode c <> "\n")
