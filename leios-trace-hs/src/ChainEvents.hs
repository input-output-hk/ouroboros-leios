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
--       Linear Leios the announcing RB and its EB share the election slot.
--       11.2.3 nodes no longer trace it, and nothing in their log ties an
--       adopted RB to its EB when it is adopted.  The first EB header a peer
--       announces for a slot stands in, since headers precede their RB, and
--       @EbValidated@, which the node logs only for the EB of the RB it
--       adopted, corrects it after a slot battle.)
--     * rbHash -> slot                     (from @AddedToCurrentChain@ and
--       @SwitchedToAFork@, the two ways ChainDB reports a new selection; both
--       carry the adopted tip in @newtip@, and a node votes on the RB it
--       selected however it came to select it)
--
--   composed at each vote event to resolve rbHash -> (ebHash, ebSlot).  In a
--   slot battle two RBs share the election slot, so where the log names pools
--   (@electionPool@ in the announcement, @newSuffixSelectView.issuerHash@ at
--   adoption) the parse ties each adopted tip to its own EB, or to none, and
--   says so in 'CRBAnnounces'; that tie overrides the slot.  A
--   vote that names its EB itself (@LeiosVoted@ from 11.2.3 on) needs neither.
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
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Read as TR
import Data.Time (NominalDiffTime, UTCTime, diffUTCTime)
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
  | -- | A peer announced an EB's header (ebHash, ebSlot), which does not make it
    --   the EB of the slot: in a slot battle, the second EB of the slot arrives
    --   this way.  Unlike 'CEBAcquired', it says nothing about the body.
    CEBHeader !Text !Word64
  | -- | @EbValidated@: the node validated an EB (ebHash, ebSlot), which it does
    --   before voting for it.
    CEBValidated !Text !Word64
  | -- | The log comes from a node that traces validation (11.2.3 on), so an EB
    --   without @EbValidated@ was not validated.  Emitted once, at the first
    --   line only such a node logs.
    CTracesValidation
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
  | -- | Which EB an adopted ranking block announces, if any (RB hash, EB hash).
    --   Emitted just before the block's 'CAdopted', and late should the
    --   announcement arrive after the block, where the log decides it: the
    --   announcement names the pool that won the election slot
    --   (@electionPool@) and the adoption names the tip's issuer
    --   (@newSuffixSelectView.issuerHash@).  In a slot battle both RBs share the
    --   slot, so the slot alone cannot say which EB the winner announces; where
    --   the log does not decide it, the verifier falls back to the slot.
    CRBAnnounces !Text !(Maybe Text)
  | -- | A selection event without its headers: the node logs ChainDB at a
    --   detail below @DDetailed@, which the Praos layer cannot work from.
    CUndetailed
  deriving (Eq, Show, Generic)

-- | Internal: one parsed line — a directly-emittable event, a linkage fact
--   for the vote-resolution maps, or an RB-keyed vote awaiting resolution.
data Raw
  = RawEvent !ChainEvent
  | -- | announcement accepted: election slot, ebHash, and the pool that won
    --   the election slot where the trace names it.
    RawAnn !Word64 !Text !(Maybe Text)
  | -- | an EB header received from a peer (11.2.3): election slot, ebHash.
    RawHdr !Word64 !Text
  | -- | @EbValidated@: election slot, ebHash.  It names the EB the adopted RB
    --   announces, as 'RawAnn' without a pool, and says the EB was validated.
    RawValidated !Word64 !Text
  | -- | a line only a node that traces validation logs, and what it says.
    RawModern !Raw
  | -- | a new selection: the tip (rbHash, slot), the tip's issuer where the
    --   trace names it, and, at @DDetailed@, the adopted headers (hash, slot,
    --   block number), oldest first.  Records rbHash -> slot for vote
    --   resolution and feeds the Praos node.
    RawSel !Text !Word64 !(Maybe Text) !(Maybe [(Text, Word64, Word64)])
  | -- | vote (True = cast by the SUT, False = acquired from a peer): rbHash,
    --   and the voted EB (ebHash, slot) where the trace names it.
    RawVote !Bool !Text !(Maybe (Text, Word64))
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
  , lsHdrSeen :: !(Set.Set Text)
  -- ^ EBs whose header a peer has announced (11.2.3 logs).
  , lsAnnByPool :: !(Map.Map (Word64, Text) Text)
  -- ^ (election slot, winning pool) -> ebHash, where the announcement names
  --   the pool.
  , lsEbByRb :: !(Map.Map Text (Maybe Text))
  -- ^ The EB each adopted RB announces, where the log decides it.
  , lsRbByPool :: !(Map.Map (Word64, Text) Text)
  -- ^ (slot, issuer) -> rbHash of the adopted tips whose issuer is known, so
  --   that an announcement arriving after its RB still links to it.
  , lsSlot :: !(Maybe Word64)
  -- ^ The slot of the last tick emitted, logged or opened by the clock.
  , lsTip :: !(Maybe (Text, Word64))
  -- ^ The tip of the selected chain: its hash and slot.
  , lsModern :: !Bool
  -- ^ Whether 'CTracesValidation' has been emitted.
  }

-- | The network's slot clock, from the Shelley genesis: the system start and
--   the slot length.
data SlotClock = SlotClock
  { scSystemStart :: !UTCTime
  , scSlotLength :: !NominalDiffTime
  }
  deriving (Eq, Show)

-- | The slot a log timestamp falls in; 'Nothing' before the system start.
slotAt :: SlotClock -> UTCTime -> Maybe Word64
slotAt (SlotClock start len) t
  | d < 0 = Nothing
  | otherwise = Just (floor (d / len))
 where
  d = diffUTCTime t start

emptyLinkState :: LinkState
emptyLinkState =
  LinkState Map.empty Map.empty Nothing Nothing Map.empty Set.empty Map.empty Map.empty Map.empty Nothing Nothing False

-- | Parse a whole node.log, keeping only the Leios events and preserving order.
--
--   Mempool readings are aggregated rather than passed through. A busy node emits
--   tens of thousands of them — 76,767 in one 1,000-slot run — and the verifier
--   needs only the range per slot, so each slot tick is preceded by a single
--   'CMempoolRange' summarising the slot just ending. Emitting it /before/ the tick
--   matters: a tick is what closes the previous slot downstream, so the range has
--   to arrive while that slot is still open.
parseNodeLog :: BSL8.ByteString -> [ChainEvent]
parseNodeLog = parseNodeLogWith Nothing

-- | 'parseNodeLog' with the network's slot clock, which opens a slot from the
--   timestamps as well as from the ticks.  The node logs its leadership check
--   a few milliseconds into the slot, and an event of the new slot can come
--   first: on musashi a vote cast at 18:20:34.0039, in slot 411634, was logged
--   0.4 ms before that slot's tick, so it seemed to fall in slot 411633.  A
--   line timestamped in the slot after the last tick therefore opens it, and
--   the tick that follows is dropped.  The clock opens only that next slot: a
--   longer silence stays a gap in the ticks, as the verifier reports it.
parseNodeLogWith :: Maybe SlotClock -> BSL8.ByteString -> [ChainEvent]
parseNodeLogWith clock =
  concat . snd . mapAccumL timed emptyLinkState . mapMaybe parseLine . BSL8.lines
 where
  timed :: LinkState -> (Maybe UTCTime, Raw) -> (LinkState, [ChainEvent])
  timed !st (at, raw) = case raw of
    RawEvent (CSlot s) | maybe False (s <=) (lsSlot st) -> (st, [])
    RawEvent (CSlot s) -> tick st s
    _ -> case (lsSlot st, clock >>= \c -> at >>= slotAt c) of
      (Just cur, Just s)
        | s == cur + 1 ->
            let (st1, evs1) = tick st s
                (st2, evs2) = step st1 raw
             in (st2, evs1 <> evs2)
      _ -> step st raw
  -- A slot tick closes the slot just ending, so flush its mempool range first,
  -- then seed the new slot's range with the mempool as it now stands.
  tick :: LinkState -> Word64 -> (LinkState, [ChainEvent])
  tick st s =
    ( st{lsMemRange = (\l -> (l, l)) <$> lsMemLast st, lsSlot = Just s}
    , maybe [] (\(mn, mx) -> [CMempoolRange mn mx]) (lsMemRange st) <> [CSlot s]
    )
  step :: LinkState -> Raw -> (LinkState, [ChainEvent])
  step !st raw = case raw of
    RawEvent (CSlot s) -> tick st s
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
    -- Every peer announces the EB's header; the first is when the node received
    -- it.  In a slot battle several EBs share a slot, so this says nothing about
    -- which one the chain announces.
    RawHdr slot ebHash
      | Set.member ebHash (lsHdrSeen st) -> (st, [])
      | Map.member slot (lsEbBySlot st) ->
          (st{lsHdrSeen = Set.insert ebHash (lsHdrSeen st)}, [CEBHeader ebHash slot])
      | otherwise ->
          ( st
              { lsHdrSeen = Set.insert ebHash (lsHdrSeen st)
              , lsEbBySlot = Map.insert slot ebHash (lsEbBySlot st)
              }
          , [CAnnouncementAccepted ebHash slot]
          )
    RawAnn slot ebHash mPool ->
      let fresh = Map.lookup slot (lsEbBySlot st) /= Just ebHash
          st1 =
            st
              { lsEbBySlot = Map.insert slot ebHash (lsEbBySlot st)
              , lsAnnByPool = maybe id (\p -> Map.insert (slot, p) ebHash) mPool (lsAnnByPool st)
              }
          -- The RB of this pool and slot was adopted before its announcement.
          -- Without a pool, the announcement is @EbValidated@, which the node
          -- logs for the EB of the RB it adopted: the tip, if of this slot.
          late = do
            rb <- case mPool of
              Just p -> Map.lookup (slot, p) (lsRbByPool st)
              Nothing -> case lsTip st of
                Just (tip, s) | s == slot -> Just tip
                _ -> Nothing
            if Map.lookup rb (lsEbByRb st) == Just (Just ebHash) then Nothing else Just rb
       in ( maybe st1 (\rb -> st1{lsEbByRb = Map.insert rb (Just ebHash) (lsEbByRb st1)}) late
          , [CAnnouncementAccepted ebHash slot | fresh]
              <> [CRBAnnounces rb (Just ebHash) | rb <- maybeToList late]
          )
    RawModern r ->
      let (st1, evs) = step st{lsModern = True} r
       in (st1, [CTracesValidation | not (lsModern st)] <> evs)
    RawValidated slot ebHash ->
      let (st1, evs) = step st (RawAnn slot ebHash Nothing)
       in (st1, evs <> [CEBValidated ebHash slot])
    RawSel tipHash tipSlot _ Nothing ->
      ( st{lsSlotByRb = Map.insert tipHash tipSlot (lsSlotByRb st), lsTip = Just (tipHash, tipSlot)}
      , [CUndetailed, CNewTip tipHash tipSlot]
      )
    RawSel tipHash tipSlot mIssuer (Just hdrs) ->
      let (chain', adopted) = adopt (lsChain st) hdrs
          slots = foldr (\(h, s, _) -> Map.insert h s) (lsSlotByRb st) hdrs
          -- Only the tip's issuer is known; the other headers keep the slot rule.
          issuerOf h = if h == tipHash then mIssuer else Nothing
          links = Map.fromList [(h, m) | (h, s, _) <- hdrs, Just m <- [announces st s (issuerOf h)]]
          withLinks = concatMap withLink adopted
          withLink ev@(CAdopted h _ _) = [CRBAnnounces h m | Just m <- [Map.lookup h links]] <> [ev]
          withLink ev = [ev]
       in ( st
              { lsSlotByRb = Map.insert tipHash tipSlot slots
              , lsChain = chain'
              , lsEbByRb = Map.union links (lsEbByRb st)
              , lsRbByPool = maybe id (\p -> Map.insert (tipSlot, p) tipHash) mIssuer (lsRbByPool st)
              , lsTip = Just (tipHash, tipSlot)
              }
          , withLinks <> [CNewTip tipHash tipSlot]
          )
    RawVote ours _ (Just (ebHash, slot)) ->
      (st, [(if ours then CVoted else CVoteAcquired) ebHash slot])
    RawVote ours rbHash Nothing ->
      ( st
      , maybeToList $ do
          slot <- Map.lookup rbHash (lsSlotByRb st)
          ebHash <- case Map.lookup rbHash (lsEbByRb st) of
            Just (Just eb) -> Just eb
            _ -> Map.lookup slot (lsEbBySlot st)
          pure $ (if ours then CVoted else CVoteAcquired) ebHash slot
      )
    RawNotVoted ebHash slot reason ->
      (st, [CNotVoted ebHash slot reason])

-- | The EB the RB of this slot and issuer announces, where the log decides
--   it: 'Just' the answer, 'Nothing' at all for the RB announcing nothing.  It
--   decides when the issuer is known and some announcement of the slot names
--   its pool; then an RB whose pool announced nothing there announces nothing,
--   as the loser's competitor does in a slot battle.
announces :: LinkState -> Word64 -> Maybe Text -> Maybe (Maybe Text)
announces st slot mIssuer = do
  p <- mIssuer
  case Map.lookupGE (slot, T.empty) (lsAnnByPool st) of
    Just ((s, _), _) | s == slot -> Just (Map.lookup (slot, p) (lsAnnByPool st))
    _ -> Nothing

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
parseRaw line = snd <$> parseLine line

-- | 'parseRaw' with the line's timestamp, where it has one.
parseLine :: BSL8.ByteString -> Maybe (Maybe UTCTime, Raw)
parseLine line = do
  v <- decode line
  raw <- parseMaybe pRaw v
  pure (parseMaybe (withObject "logline" (.: "at")) v, raw)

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
    "Consensus.LeiosKernel.AnnouncementAccepted" ->
      RawAnn <$> d .: "electionSlot" <*> d .: "ebHash" <*> d .:? "electionPool"
    -- 11.2.3 no longer traces AnnouncementAccepted.  A peer's announcement
    -- delivers the EB header; validation names the EB the chain head announces.
    "LeiosNotify.Remote.Receive.BlockAnnouncement" -> do
      m <- d .: "msg"
      fmap RawModern . RawHdr <$> m .: "ebSlot" <*> m .: "ebHash"
    "Consensus.LeiosKernel.EbValidated" ->
      fmap RawModern . RawValidated <$> d .: "ebSlot" <*> d .: "ebHash"
    "Consensus.LeiosKernel.Voted" -> vote True d
    "Consensus.LeiosKernel.VoteAcquired" -> vote False d
    -- 11.2.3 moved received votes to the peer namespace.
    "Consensus.LeiosPeer.VoteAcquired" -> RawModern <$> vote False d
    "Consensus.LeiosKernel.NotVoted" ->
      RawNotVoted <$> d .: "ebHash" <*> d .: "ebSlot" <*> d .: "reason"
    "Mempool.AddedTx" -> mempoolBytes d
    "Mempool.RemoveTxs" -> mempoolBytes d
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
        "LeiosVoted" -> do
          v <- d .: "vote"
          RawEvent <$> (CVoted <$> v .: "ebHash" <*> v .: "slot")
        "LeiosVoteAcquired" -> do
          v <- d .: "vote"
          RawEvent <$> (CVoteAcquired <$> v .: "ebHash" <*> v .: "slot")
        _ -> fail "unhandled LeiosKernel kind"
    _ -> fail "unhandled ns"

-- | An RB-keyed vote, cast (True) or received.  From 11.2.3 on, @LeiosVoted@
--   also names the voted EB in @ebHash@ and @ebSlot@ beside the vote.
vote :: Bool -> Object -> Parser Raw
vote ours d = do
  v <- d .: "vote"
  ebHash <- d .:? "ebHash"
  ebSlot <- d .:? "ebSlot"
  RawVote ours <$> v .: "rbHash" <*> pure ((,) <$> ebHash <*> ebSlot)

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
  view <- d .:? "newSuffixSelectView"
  issuer <- maybe (pure Nothing) (.:? "issuerHash") view
  hdrs <- d .:? "headers"
  RawSel h s issuer <$> traverse (mapM header) hdrs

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
