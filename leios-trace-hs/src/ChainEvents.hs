{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Native parser for a cardano-node tracing log (@node.log@) of a Leios
--   prototype node. Unlike the simulator's @TraceEvent@ JSONL schema, the node
--   emits the cardano tracing envelope @{"ns":…, "data":{…}, …}@.
--
--   w31+ nodes use per-event namespaces (@Consensus.LeiosKernel.BlockForged@
--   etc.); older nodes used a single @Consensus.LeiosKernel.TraceLeiosKernel@
--   envelope with a @kind@ dispatch. Both are handled below.
--
--   Votes are RB-keyed on the wire (@vote.rbHash@) while the verifier's
--   'CVoted'/'CVoteAcquired' carry the voted EB's hash and slot. The parse is
--   therefore a stateful fold maintaining two maps:
--
--     * election slot -> ebHash            (from @AnnouncementAccepted@; in
--       Linear Leios the announcing RB and its EB share the election slot)
--     * rbHash -> slot                     (from @AddedToCurrentChain@ and
--       @SwitchedToAFork@, the two ways ChainDB reports a new selection; both
--       carry the adopted tip in @newtip@, and a node votes on the RB it
--       selected however it came to select it)
--
--   composed at each vote event to resolve rbHash -> (ebHash, ebSlot).
--   Unresolvable votes (linkage missing, e.g. truncated log prefix) are
--   dropped rather than guessed.
--
--   The selection events also feed the verifier's Praos node, which needs
--   every block the node adopted with its parent.  ChainDB lists the adopted
--   headers, oldest first, only at @detail: DDetailed@; the parse then keeps
--   the selected chain by block number, so the parent of the first header is
--   the chain's block one below it (the fork point, on a switch) and that of
--   every later one is the header before it.  A selection event without the
--   headers yields 'CUndetailed', which the driver refuses.
module ChainEvents where

import Data.Aeson (Object, Value (String), decode, parseJSON, withObject, (.:), (.:?))
import Data.Aeson.Types (Parser, parseMaybe)
import qualified Data.ByteString.Lazy.Char8 as BSL8
import Data.List (mapAccumL)
import qualified Data.Map.Strict as Map
import Data.Maybe (mapMaybe, maybeToList)
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Read as TR
import Data.Word (Word64)
import GHC.Generics (Generic)

-- | A Leios-relevant event extracted from one node.log line. The @Text@ fields
--   are block hashes (the @ebHash@, or the RB hash); slots are absolute.
data ChainEvent
  = -- | @Forge.Loop.StartLeadershipCheck@: a per-slot tick for the SUT.
    CSlot !Word64
  | -- | @LeiosBlockForged@: the SUT forged an EB (ebHash, slot).
    CEBForged !Text !Word64
  | -- | @LeiosBlockAcquired@: the SUT received a peer EB (ebHash, ebSlot).
    CEBAcquired !Text !Word64
  | -- | @LeiosVoted@: the SUT cast a vote (ebHash, EB's slot).
    CVoted !Text !Word64
  | -- | @LeiosVoteAcquired@: the SUT received a vote (ebHash, EB's slot).
    CVoteAcquired !Text !Word64
  | -- | @Forge.Loop.ForgedBlock@: the SUT forged a ranking (Praos) block (hash, slot).
    CRBForged !Text !Word64
  | -- | @Forge.Loop.NodeIsLeader@: the SUT won the Praos slot lottery (slot).
    --   Emitted by consensus independently of anything Leios does, so it is a
    --   non-circular record of EB-production eligibility — the spec assumes
    --   @canProduceEB@ holds exactly when the node can make a ranking block. Unlike
    --   the cardano-api schedule it covers every epoch the log spans, which makes it
    --   usable as a fallback when the query cannot supply a schedule for an epoch.
    CNodeIsLeader !Word64
  | -- | @Consensus.LeiosKernel.AnnouncementAccepted@: the chain head now announces
    --   this EB (ebHash, election slot). This — not acquiring the body — is what
    --   makes an EB votable, so it is what the verifier must key voting obligations
    --   on. Also retained internally as vote-resolution linkage.
    CAnnouncementAccepted !Text !Word64
  | -- | @Consensus.LeiosKernel.NotVoted@: the SUT deliberately abstained from
    --   voting on an EB (ebHash, EB's election slot, reason). In Linear Leios an
    --   abstention is not a fault: the reason enumerates protocol-legal causes
    --   (@chainTipDoesNotAnnounce@ once the chain has extended past the announcer,
    --   @tooLate@, @notOnCommittee@). Corroborates a closed voting window.
    CNotVoted !Text !Word64 !Text
  | -- | A ranking block the SUT adopted into its selected chain (hash, slot,
    --   parent hash), from the headers of @ChainDB.AddBlockEvent.AddedToCurrentChain@
    --   / @SwitchedToAFork@, oldest first.  The parent is 'Nothing' where the log
    --   has not shown it, as for the first block of a log.
    CAdopted !Text !Word64 !(Maybe Text)
  | -- | The tip of the SUT's selected chain after a selection event (hash, slot).
    CNewTip !Text !Word64
  | -- | The (min, max) mempool size in bytes observed during one slot, aggregated
    --   from @Mempool.AddedTx@ / @Mempool.RemoveTxs@ (both report the resulting size
    --   absolutely, not as a delta). A range rather than a point because the node
    --   decides from a snapshot taken at an instant the log does not pin down, so a
    --   single reading would be a guess at what it saw. Emitted immediately before
    --   the slot tick that closes the slot it describes.
    CMempoolRange !Word64 !Word64
  | -- | The EB's complete transaction closure is available, rather than only
    -- its reference body. Full ledger replay starts validation at this event.
    CEBTxsAcquired !Text !Word64
  | -- | The node explicitly reports completion of EB transaction validation.
    CEBValidated !Text !Word64
  | -- | How the SUT split its mempool when it forged (slot, mempool txs, EB txs),
    --   from the end of @Forge.Loop.Call@ @take-rb-eb-txs@ (a Debug trace).  This
    --   is the mempool the forge actually used: under load the node can forge from
    --   a snapshot that lags its parent, comes back empty and is unlike anything
    --   the 'CMempoolRange' readings show.  An EB is owed exactly when the split
    --   puts transactions in it.
    CForgePartition !Word64 !Word64 !Word64
  | -- | A selection event without its headers: the node logs ChainDB at a
    --   detail below @DDetailed@, which the Praos layer cannot work from.
    CUndetailed
  deriving (Eq, Show, Generic)

-- | Internal: one parsed line — a directly-emittable event, a linkage fact
--   for the vote-resolution maps, or an RB-keyed vote awaiting resolution.
data Raw
  = RawEvent !ChainEvent
  | -- | announcement accepted: election slot, ebHash
    RawAnn !Word64 !Text
  | -- | a new selection: the tip (rbHash, slot) and, at @DDetailed@, the
    --   adopted headers (hash, slot, block number), oldest first.  Records
    --   rbHash -> slot for vote resolution and feeds the Praos node.
    RawSel !Text !Word64 !(Maybe [(Text, Word64, Word64)])
  | -- | vote (True = cast by the SUT, False = acquired from a peer): rbHash
    RawVote !Bool !Text
  | -- | deliberate abstention: ebHash, election slot, reason. EB-keyed.
    RawNotVoted !Text !Word64 !Text
  | -- | a mempool size reading in bytes, absolute rather than a delta.
    RawMempool !Word64

-- | Vote-resolution state, plus the mempool readings accumulated for the slot
--   currently in progress.
data LinkState = LinkState
  { lsEbBySlot :: !(Map.Map Word64 Text)
  , lsSlotByRb :: !(Map.Map Text Word64)
  , lsMemRange :: !(Maybe (Word64, Word64))
  -- ^ (min, max) of the readings seen since the last slot tick.
  , lsMemLast :: !(Maybe Word64)
  -- ^ Most recent reading, which seeds the next slot's range: the mempool as it
  --   stood when that slot began counts as one of its readings.
  , lsChain :: !(Map.Map Word64 Text)
  -- ^ The selected chain as far as the log has shown it, by block number.
  }

emptyLinkState :: LinkState
emptyLinkState = LinkState Map.empty Map.empty Nothing Nothing Map.empty

-- | Parse a whole node.log, keeping only the Leios events and preserving order.
--
--   Mempool readings are aggregated rather than passed through. A busy node emits
--   tens of thousands of them — 76,767 in one 1,000-slot run — and the verifier
--   needs only the range per slot, so each slot tick is preceded by a single
--   'CMempoolRange' summarising the slot just ending. Emitting it /before/ the tick
--   matters: a tick is what closes the previous slot downstream, so the range has
--   to arrive while that slot is still open.
parseNodeLog :: BSL8.ByteString -> [ChainEvent]
parseNodeLog =
  concat . snd . mapAccumL step emptyLinkState . mapMaybe parseRaw . BSL8.lines
 where
  step :: LinkState -> Raw -> (LinkState, [ChainEvent])
  step !st raw = case raw of
    -- A slot tick closes the slot just ending, so flush its mempool range first,
    -- then seed the new slot's range with the mempool as it now stands.
    RawEvent ev@(CSlot _) ->
      ( st{lsMemRange = (\l -> (l, l)) <$> lsMemLast st}
      , maybe [] (\(mn, mx) -> [CMempoolRange mn mx]) (lsMemRange st) <> [ev]
      )
    RawEvent ev -> (st, [ev])
    RawMempool b ->
      ( st
          { lsMemLast = Just b
          , lsMemRange = Just $ case lsMemRange st of
              Nothing -> (b, b)
              Just (mn, mx) -> (min mn b, max mx b)
          }
      , []
      )
    RawAnn slot ebHash ->
      ( st{lsEbBySlot = Map.insert slot ebHash (lsEbBySlot st)}
      , [CAnnouncementAccepted ebHash slot]
      )
    RawSel tipHash tipSlot Nothing ->
      ( st{lsSlotByRb = Map.insert tipHash tipSlot (lsSlotByRb st)}
      , [CUndetailed, CNewTip tipHash tipSlot]
      )
    RawSel tipHash tipSlot (Just hdrs) ->
      let (chain', adopted) = adopt (lsChain st) hdrs
          slots = foldr (\(h, s, _) -> Map.insert h s) (lsSlotByRb st) hdrs
       in ( st{lsSlotByRb = Map.insert tipHash tipSlot slots, lsChain = chain'}
          , adopted <> [CNewTip tipHash tipSlot]
          )
    RawVote ours rbHash ->
      ( st
      , maybeToList $ do
          slot <- Map.lookup rbHash (lsSlotByRb st)
          ebHash <- Map.lookup slot (lsEbBySlot st)
          pure $ (if ours then CVoted else CVoteAcquired) ebHash slot
      )
    RawNotVoted ebHash slot reason ->
      (st, [CNotVoted ebHash slot reason])

-- | Adopt headers, oldest first, into the selected chain: the first replaces
--   the chain from its block number on (a fork switch rolls back to there) and
--   links to the block below it, every later one links to the one before.
adopt :: Map.Map Word64 Text -> [(Text, Word64, Word64)] -> (Map.Map Word64 Text, [ChainEvent])
adopt chain [] = (chain, [])
adopt chain hdrs@((_, _, bn0) : _) =
  let kept = fst (Map.split bn0 chain)
      parent0 = if bn0 == 0 then Nothing else Map.lookup (bn0 - 1) kept
      go _ [] = []
      go p ((h, s, _) : rest) = CAdopted h s p : go (Just h) rest
   in ( foldr (\(h, _, bn) -> Map.insert bn h) kept hdrs
      , go parent0 hdrs
      )

-- | Parse a single log line; @Nothing@ for non-JSON banners and unrelated events.
parseRaw :: BSL8.ByteString -> Maybe Raw
parseRaw line = decode line >>= parseMaybe pRaw

pRaw :: Value -> Parser Raw
pRaw = withObject "logline" $ \o -> do
  ns <- o .: "ns"
  d <- o .: "data"
  case ns :: Text of
    "Forge.Loop.StartLeadershipCheck" -> RawEvent . CSlot <$> d .: "slot"
    "Forge.Loop.ForgedBlock" ->
      RawEvent <$> (CRBForged <$> d .: "block" <*> d .: "slot")
    "Forge.Loop.NodeIsLeader" -> RawEvent . CNodeIsLeader <$> d .: "slot"
    -- w31+ per-event namespaces
    "Consensus.LeiosKernel.BlockForged" ->
      RawEvent <$> (CEBForged <$> d .: "hash" <*> d .: "slot")
    "Consensus.LeiosKernel.BlockAcquired" ->
      RawEvent <$> (CEBAcquired <$> d .: "ebHash" <*> d .: "ebSlot")
    "Consensus.LeiosKernel.BlockTxsAcquired" ->
      RawEvent <$> (CEBTxsAcquired <$> d .: "ebHash" <*> d .: "ebSlot")
    "Consensus.LeiosKernel.EbValidated" ->
      RawEvent <$> (CEBValidated <$> d .: "ebHash" <*> d .: "ebSlot")
    "Consensus.LeiosKernel.AnnouncementAccepted" ->
      RawAnn <$> d .: "electionSlot" <*> d .: "ebHash"
    "Consensus.LeiosKernel.Voted" -> do
      v <- d .: "vote"
      RawVote True <$> v .: "rbHash"
    "Consensus.LeiosKernel.VoteAcquired" -> do
      v <- d .: "vote"
      RawVote False <$> v .: "rbHash"
    "Consensus.LeiosKernel.NotVoted" ->
      RawNotVoted <$> d .: "ebHash" <*> d .: "ebSlot" <*> d .: "reason"
    "Mempool.AddedTx" -> mempoolBytes d
    "Mempool.RemoveTxs" -> mempoolBytes d
    "Forge.Loop.Call" -> forgePartition d
    -- Extending the current chain and switching to a fork are the two ways
    -- ChainDB reports adopting a new tip, and both matter twice over: the tip
    -- advance retires any EB the superseded announcer carried, and the adopted
    -- RB is what a vote is keyed on. Ignoring the fork-switch case silently
    -- drops every vote for an RB that arrived on a fork.
    "ChainDB.AddBlockEvent.AddedToCurrentChain" -> selection d
    "ChainDB.AddBlockEvent.SwitchedToAFork" -> selection d
    -- pre-w31 envelope (kept for older logs)
    "Consensus.LeiosKernel.TraceLeiosKernel" -> do
      kind <- d .: "kind"
      case kind :: Text of
        "LeiosBlockForged" -> RawEvent <$> (CEBForged <$> d .: "hash" <*> d .: "slot")
        "LeiosBlockAcquired" -> RawEvent <$> (CEBAcquired <$> d .: "ebHash" <*> d .: "ebSlot")
        "LeiosBlockTxsAcquired" -> RawEvent <$> (CEBTxsAcquired <$> d .: "ebHash" <*> d .: "ebSlot")
        "LeiosEbValidated" -> RawEvent <$> (CEBValidated <$> d .: "ebHash" <*> d .: "ebSlot")
        "LeiosVoted" -> do
          v <- d .: "vote"
          RawEvent <$> (CVoted <$> v .: "ebHash" <*> v .: "slot")
        "LeiosVoteAcquired" -> do
          v <- d .: "vote"
          RawEvent <$> (CVoteAcquired <$> v .: "ebHash" <*> v .: "slot")
        _ -> fail "unhandled LeiosKernel kind"
    _ -> fail "unhandled ns"

-- | The end of the forge's mempool split, @take-rb-eb-txs@: the slot it was
--   called for and the split's mempool and EB transaction counts.  Any other
--   call, and its start, are unhandled.
forgePartition :: Object -> Parser Raw
forgePartition d = do
  name <- d .: "name"
  event <- d .: "event"
  if name == ("take-rb-eb-txs" :: Text) && event == ("End" :: Text)
    then do
      r <- d .: "result"
      RawEvent <$> (CForgePartition <$> d .: "argument" <*> r .: "mempoolTxs" <*> r .: "ebTxs")
    else fail "unhandled Forge.Loop.Call"

-- | The mempool size after a change, shared by the two Mempool traces.
mempoolBytes :: Object -> Parser Raw
mempoolBytes d = do
  ms <- d .: "mempoolSize"
  RawMempool <$> ms .: "bytes"

-- | A selection change, shared by ChainDB's two events: the newly adopted tip
--   and, at @DDetailed@, the headers adopted with it.
selection :: Object -> Parser Raw
selection d = do
  tip <- d .: "newtip"
  (h, s) <- maybe (fail "unparseable newtip") pure (parseTip tip)
  hdrs <- d .:? "headers"
  RawSel h s <$> traverse (mapM header) hdrs

-- | One adopted header: hash, slot and block number, which the node renders
--   as decimal strings.  The node renders the hash with its own quotes around
--   it (@"\"6652…\""@), unlike @newtip@, so they are dropped.
header :: Value -> Parser (Text, Word64, Word64)
header = withObject "header" $ \o ->
  (,,)
    <$> (T.dropAround (== '"') <$> o .: "hash")
    <*> (o .: "slotNo" >>= number)
    <*> (o .: "blockNo" >>= number)

-- | A natural number, as a JSON number or a decimal string.
number :: Value -> Parser Word64
number (String t) = case TR.decimal t of
  Right (n, rest) | T.null rest -> pure n
  _ -> fail "not a decimal"
number v = parseJSON v

-- | @"\<64 hex chars\>@\<decimal slot\>"@ from ChainDB's @newtip@ field.
parseTip :: Text -> Maybe (Text, Word64)
parseTip t = case T.splitOn "@" t of
  [h, s]
    | T.length h == 64 ->
        case TR.decimal s of
          Right (n, rest) | T.null rest -> Just (h, n)
          _ -> Nothing
  _ -> Nothing
