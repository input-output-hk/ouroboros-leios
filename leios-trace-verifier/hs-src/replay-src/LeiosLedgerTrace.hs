{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RecordWildCards #-}

-- | Bind computed ledger results to the node trace before passing them to
-- the protocol's context-aware validation backend. Native contexts that
-- collide under the existing abstract chain model are rejected explicitly.
module LeiosLedgerTrace where

import ChainEvents (ChainEvent (..), Raw (..), parseNodeLog, parseRaw)
import Cardano.Ledger.BaseTypes (Globals (..), Milliseconds32 (..), SlotNo (..))
import Cardano.Ledger.Core (ppMaxBBSizeL)
import Cardano.Ledger.Dijkstra.PParams
  (ppLeiosAnnouncementPeriodLengthL, ppLeiosVotePeriodLengthL, ppLeiosDiffusionPeriodLengthL)
import qualified Cardano.Ledger.Shelley.Rules as Native
import Cardano.Slotting.EpochInfo (EpochInfo (..))
import Cardano.Slotting.Time (getSlotLength)
import Control.Monad (foldM, unless)
import Data.Aeson
import Data.Aeson.Types (parseMaybe)
import Data.Char (ord)
import qualified Data.ByteString.Lazy.Char8 as BSL
import Data.Maybe (mapMaybe)
import Data.Ratio (numerator, denominator)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as T
import Data.Word (Word64)
import GHC.Generics (Generic)
import LedgerReplayTypes (LedgerVerdict (..))
import LeiosLedgerCapture
import LeiosLedgerReplay
import LeiosLedgerGlobals
import Lens.Micro ((^.))
import LinearLeiosLib (verifyChainTraceWithLedgerFromSlot)

data ProtocolConfig = ProtocolConfig
  { sutIndex :: Integer, stakes :: [Integer]
  , headerPeriod :: Integer, votePeriod :: Integer, diffusionPeriod :: Integer
  , rbBodyCapacity :: Integer, committeeSeats :: Maybe [Integer]
  } deriving (Eq, Show, Generic)
instance ToJSON ProtocolConfig
instance FromJSON ProtocolConfig

-- Unlike permissive streaming prefixes, a full ledger replay must account
-- for every logged vote and have enough header ancestry to bind contexts.
parseReplayLog :: BSL.ByteString -> Either Text [ChainEvent]
parseReplayLog bytes = do
  let raw = mapMaybe parseRaw (BSL.lines bytes)
      events = parseNodeLog bytes
      expected = length [() | RawVote True _ <- raw]
        + length [() | RawEvent (CVoted _ _) <- raw]
      resolved = length [() | CVoted _ _ <- events]
      envelopes = length [() | line <- BSL.lines bytes, Just True <- [decode line >>= parseMaybe voteEnvelope]]
  unless (expected == envelopes) $ Left "node log contains a malformed vote event"
  unless (expected == resolved) $ Left "node log contains a vote whose RB/EB linkage cannot be resolved"
  _ <- foldM ancestry Set.empty raw
  pure events
  where
    voteEnvelope = withObject "node log envelope" $ \o -> do
      ns <- o .: "ns"
      case ns :: Text of
        "Consensus.LeiosKernel.Voted" -> pure True
        "Consensus.LeiosKernel.TraceLeiosKernel" -> do
          d <- o .: "data"
          kind <- d .: "kind"
          pure (kind == ("LeiosVoted" :: Text))
        _ -> pure False
    ancestry known (RawSel _ _ (Just hs)) = case hs of
      [] -> Right known
      (_,_,first):_ -> do
        unless (first <= 1 || (first - 1) `Set.member` known) $
          Left "node log starts after the selected chain's ancestry; full replay needs the initial chain headers"
        pure (Set.union known (Set.fromList [n | (_,_,n) <- hs]))
    ancestry known _ = Right known

type Header = (Word64, Maybe Text)

modelContext :: [ChainEvent] -> Snapshot -> Either Text [[Integer]]
modelContext events Snapshot{..}
  | contextHash == T.replicate 64 "0" && contextSlot == 0 = Right [[]]
  | otherwise = do
      headers <- foldM header Map.empty events
      (slot, _) <- maybe (Left "captured context header is absent from the trace") Right (Map.lookup contextHash headers)
      unless (slot == contextSlot) $ Left "captured context slot disagrees with its native header"
      go headers Set.empty contextHash
  where
    header acc (CAdopted h slot parent) = case Map.lookup h acc of
      Just old | old /= (slot,parent) -> Left "conflicting parent/slot for a native header"
      _ -> Right (Map.insert h (slot,parent) acc)
    header acc _ = Right acc
    announcements = Map.fromListWith Set.union
      ([(slot,Set.singleton h) | CAnnouncementAccepted h slot <- events]
       ++ [(slot,Set.singleton h) | CEBForged h slot <- events])
    payload slot = case Map.lookup slot announcements of
      Nothing -> Right []
      Just hs -> case Set.toList hs of
        [h] -> Right (0 : map (toInteger . ord) (T.unpack h))
        _ -> Left "multiple EB announcements in one slot cannot be bound unambiguously by this trace model"
    go headers seen h = do
      unless (h `Set.notMember` seen) $ Left "cycle in captured context's header ancestry"
      (slot,parent) <- maybe (Left "context ancestry is incomplete; capture a trace from its initial chain") Right (Map.lookup h headers)
      -- The Praos model includes its empty genesis ranking block.
      prefix <- maybe (Right [[]]) (go headers (Set.insert h seen)) parent
      here <- payload slot
      pure (prefix ++ [here])

-- Records for two different native states may not silently collapse to one
-- modelled validation key, even if they happen to have the same verdict.
ledgerTable :: [ChainEvent] -> [(Capture, ReplayResult)] -> Either Text [LedgerVerdict]
ledgerTable events records = fmap (map value . Map.toList) $ foldM add Map.empty records
  where
    value ((h,ctx),(_,valid)) = LedgerVerdict h ctx valid
    add table (c,r) = do
      ctx <- modelContext events (snapshot c)
      let key = (ebHash c,ctx)
          val = (snapshot c,outcome r == "Valid")
      case Map.lookup key table of
        Just old | old /= val -> Left "distinct native validation contexts collide in the abstract chain model"
        _ -> Right (Map.insert key val table)

checkVoteCoverage :: [Capture] -> [ChainEvent] -> Either Text ()
checkVoteCoverage captures events = go (Nothing,Nothing,Set.empty,Map.empty,Set.empty) events
  where
    headers = Map.fromList [(h,s) | CAdopted h s _ <- events]
    present h tip now = any (\c -> ebHash c == h && contextHash (snapshot c) == tip && observedSlot c <= now) captures
    go _ [] = Right ()
    go (slot,tip,available,anns,completed) (event:rest) = do
      next <- case event of
        CSlot s -> Right (Just s,tip,available,anns,completed)
        CNewTip h _ -> Right (slot,Just h,available,anns,completed)
        CEBTxsAcquired h _ -> Right (slot,tip,Set.insert h available,anns,completed)
        CEBForged h s -> Right (slot,tip,Set.insert h available,Map.insert s h anns,completed)
        CAnnouncementAccepted h s -> Right (slot,tip,available,Map.insert s h anns,completed)
        CEBValidated h _ -> do
          parent <- maybe (Left "validation completion has no native chain context") Right tip
          unless (h `Set.member` available) $ Left "validation completion precedes complete transaction acquisition"
          Right (slot,tip,available,anns,Set.insert (h,parent) completed)
        CVoted h _ -> do
          now <- maybe (Left "vote precedes the first slot tick") Right slot
          parent <- maybe (Left "vote has no detailed native chain context") Right tip
          unless (h `Set.member` available) $ Left "vote precedes complete transaction acquisition"
          unless ((h,parent) `Set.member` completed) $ Left "vote has no explicit validation-completion observation for its context"
          unless (present h parent now) $
            Left "vote is missing a captured EB/ledger submission for its exact native chain context"
          Right (slot,tip,available,anns,completed)
        CUndetailed -> Left "full ledger replay requires detailed adopted headers"
        _ -> Right (slot,tip,available,anns,completed)
      checkHead next
      go next rest
    checkHead (Just now,Just tip,available,anns,_) = case Map.lookup tip headers >>= (`Map.lookup` anns) of
      Just h | h `Set.member` available -> unless (present h tip now) $
        Left "selected announced EB is missing ledger replay input for its native context"
      _ -> Right ()
    checkHead _ = Right ()

verifyLedgerTrace :: ProtocolConfig -> [Capture] -> [ChainEvent]
                  -> Either Text ([ReplayResult], ([Text], (Text,Text)))
verifyLedgerTrace ProtocolConfig{..} captures events = do
  unless (not (null stakes) && all (>= 0) stakes && sutIndex >= 0 && sutIndex < toInteger (length stakes)) $
    Left "invalid party/stake configuration"
  unless (headerPeriod > 0 && votePeriod >= 0 && diffusionPeriod >= 0 && rbBodyCapacity >= 0) $
    Left "invalid protocol timing or ranking-block capacity"
  seats <- maybe (Left "Dijkstra replay requires an explicit voting committee in protocol-config") Right committeeSeats
  unless (all (\i -> i >= 0 && i < toInteger (length stakes)) seats) $
    Left "committee seat refers to a party outside the configured stake distribution"
  mapM_ checkParameters captures
  checkVoteCoverage captures events
  results <- traverse replayCapture captures
  table <- ledgerTable events (zip captures results)
  start <- maybe (Left "trace has no slot ticks") (Right . toInteger) $
    case [s | CSlot s <- events] of [] -> Nothing; s:_ -> Just s
  let checked = verifyChainTraceWithLedgerFromSlot
        (toInteger (length stakes)) sutIndex stakes headerPeriod votePeriod diffusionPeriod
        rbBodyCapacity committeeSeats table events start
  pure (results, checked)
  where
    checkParameters c = do
      let snap = snapshot c
      v <- snapshotVersion snap
      env <- decodeEnv v (ledgerEnvCBOR snap)
      let SlotNo validationSlot = Native.ledgerSlotNo env
      unless (validationSlot == contextSlot snap) $
        Left "EB validation must use the announcing context's slot, as on the native voting path"
      globals <- restoreGlobals (snapshotGlobals snap)
      lengthOfSlot <- epochInfoSlotLength_ (epochInfo globals) (Native.ledgerSlotNo env)
      let millis = toRational (getSlotLength lengthOfSlot) * 1000
      unless (denominator millis == 1 && numerator millis > 0) $
        Left "protocol replay requires integral millisecond slots"
      let pp = Native.ledgerPp env
          period lens = let Milliseconds32 n = pp ^. lens in toInteger n
          captured = [period ppLeiosAnnouncementPeriodLengthL,period ppLeiosVotePeriodLengthL,period ppLeiosDiffusionPeriodLengthL]
          slotMillis = numerator millis
      unless (all ((== 0) . (`mod` slotMillis)) captured) $
        Left "slot-based protocol replay cannot exactly represent the captured millisecond periods"
      unless (map (`div` slotMillis) captured == [headerPeriod,votePeriod,diffusionPeriod]
        && toInteger (pp ^. ppMaxBBSizeL) == rbBodyCapacity) $
        Left "protocol-config disagrees with captured on-chain timing/capacity parameters"
