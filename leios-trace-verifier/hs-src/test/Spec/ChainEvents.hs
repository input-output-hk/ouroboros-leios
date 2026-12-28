{-# LANGUAGE OverloadedStrings #-}

-- | Parser tests for the node.log 'ChainEvents' extraction, covering both
--   node trace schemas: the pre-w31 combined @TraceLeiosKernel@ namespace and
--   the w31+ per-event namespaces with RB-keyed votes. w31+ votes are
--   resolved via two linkage facts: @AnnouncementAccepted@ (election slot →
--   ebHash) composed with ChainDB's selection-change events,
--   @AddedToCurrentChain@ and @SwitchedToAFork@ (rbHash → slot).
--   Payload shapes mirror real node.log lines.
module Spec.ChainEvents (
  chainEvents,
) where

import ChainEvents (ChainEvent (..), SlotClock (..), parseNodeLog, parseNodeLogWith)
import qualified Data.ByteString.Lazy.Char8 as BSL8
import Data.Text (Text)
import qualified Data.Text as T
import Data.Time (UTCTime (..), fromGregorian)
import Test.Hspec (Spec, describe, it, shouldBe)

parse :: [BSL8.ByteString] -> [ChainEvent]
parse = parseNodeLog . BSL8.unlines

-- | A 64-hex-char RB hash (ChainDB's @newtip@ parser requires exactly 64).
rb64 :: BSL8.ByteString
rb64 = BSL8.concat (replicate 32 "ab")

rb64T :: Text
rb64T = T.replicate 32 "ab"

-- | A peer's EB announcement (11.2.3 shape): ebHash, slot, connection.
ann :: BSL8.ByteString -> Int -> BSL8.ByteString -> BSL8.ByteString
ann h s c =
  "{\"ns\":\"LeiosNotify.Remote.Receive.BlockAnnouncement\",\"data\":{\"kind\":\"Recv\",\"msg\":{\"ebBodySize\":2925,\"ebHash\":\"" <> h <> "\",\"ebSlot\":" <> BSL8.pack (show s) <> ",\"kind\":\"MsgLeiosBlockAnnouncement\"},\"peer\":{\"connectionId\":\"" <> c <> "\"}}}"

-- | A 64-hex-char block hash named by a short prefix.
hx :: Text -> Text
hx n = T.justifyLeft 64 '0' n

-- | An adopted header as ChainDB renders it at @DDetailed@: the hash with its
--   own quotes inside the string, and slot and block number as decimal strings.
hdr :: Text -> Integer -> Integer -> Text
hdr n s b =
  "{\"kind\":\"ShelleyBlock\",\"hash\":\"\\\""
    <> hx n
    <> "\\\""
    <> "\",\"slotNo\":\""
    <> T.pack (show s)
    <> "\",\"blockNo\":\""
    <> T.pack (show b)
    <> "\"}"

-- | A selection event at @DDetailed@: the new tip and the adopted headers.
selectionLine :: Text -> Text -> Text -> Integer -> [Text] -> BSL8.ByteString
selectionLine ns kind tip s hs =
  BSL8.pack . T.unpack $
    "{\"ns\":\""
      <> ns
      <> "\",\"data\":{\"kind\":\""
      <> kind
      <> "\",\"newtip\":\""
      <> hx tip
      <> "@"
      <> T.pack (show s)
      <> "\",\"headers\":["
      <> T.intercalate "," hs
      <> "]}}"

-- | An announcement naming the pool that won the election slot (w47 shape).
annPool :: BSL8.ByteString -> Int -> BSL8.ByteString -> BSL8.ByteString
annPool h s p =
  "{\"ns\":\"Consensus.LeiosKernel.AnnouncementAccepted\",\"data\":{\"kind\":\"LeiosAnnouncementAccepted\",\"ebHash\":\"" <> h <> "\",\"electionSlot\":" <> BSL8.pack (show s) <> ",\"electionPool\":\"" <> p <> "\",\"ebBodySize\":1,\"equivocation\":false}}"

-- | A selection event naming the new tip's issuer.
selPool :: Text -> Text -> Text -> Integer -> Text -> [Text] -> BSL8.ByteString
selPool ns kind tip s issuer hs =
  BSL8.pack . T.unpack $
    "{\"ns\":\""
      <> ns
      <> "\",\"data\":{\"kind\":\""
      <> kind
      <> "\",\"newSuffixSelectView\":{\"issuerHash\":\""
      <> issuer
      <> "\",\"kind\":\"PraosTiebreakerView\"},\"newtip\":\""
      <> hx tip
      <> "@"
      <> T.pack (show s)
      <> "\",\"headers\":["
      <> T.intercalate "," hs
      <> "]}}"

-- | The SUT's RB-keyed vote (w47 shape).
voteOn :: Text -> BSL8.ByteString
voteOn rb =
  BSL8.pack . T.unpack $
    "{\"ns\":\"Consensus.LeiosKernel.Voted\",\"data\":{\"kind\":\"LeiosVoted\",\"vote\":{\"rbHash\":\"" <> rb <> "\",\"voterId\":3}}}"

added, switched :: Text -> Integer -> Integer -> [Text] -> BSL8.ByteString
added tip s _ = selectionLine "ChainDB.AddBlockEvent.AddedToCurrentChain" "AddedToCurrentChain" tip s
switched tip s _ = selectionLine "ChainDB.AddBlockEvent.SwitchedToAFork" "TraceAddBlockEvent.SwitchedToAFork" tip s

chainEvents :: Spec
chainEvents = do
  describe "Forge.Loop events" $ do
    it "parses StartLeadershipCheck" $
      parse ["{\"ns\":\"Forge.Loop.StartLeadershipCheck\",\"data\":{\"kind\":\"TraceStartLeadershipCheck\",\"slot\":571219}}"]
        `shouldBe` [CSlot 571219]
    it "parses ForgedBlock" $
      parse ["{\"ns\":\"Forge.Loop.ForgedBlock\",\"data\":{\"kind\":\"TraceForgedBlock\",\"slot\":42,\"block\":\"aa11\",\"blockNo\":7}}"]
        `shouldBe` [CRBForged "aa11" 42]

  describe "pre-w31 combined namespace (TraceLeiosKernel + kind)" $ do
    it "parses LeiosBlockForged" $
      parse ["{\"ns\":\"Consensus.LeiosKernel.TraceLeiosKernel\",\"data\":{\"kind\":\"LeiosBlockForged\",\"hash\":\"eb01\",\"slot\":100}}"]
        `shouldBe` [CEBForged "eb01" 100]
    it "parses LeiosBlockAcquired" $
      parse ["{\"ns\":\"Consensus.LeiosKernel.TraceLeiosKernel\",\"data\":{\"kind\":\"LeiosBlockAcquired\",\"ebHash\":\"eb02\",\"ebSlot\":101}}"]
        `shouldBe` [CEBAcquired "eb02" 101]
    it "parses EB-keyed LeiosVoted / LeiosVoteAcquired" $
      parse
        [ "{\"ns\":\"Consensus.LeiosKernel.TraceLeiosKernel\",\"data\":{\"kind\":\"LeiosVoted\",\"vote\":{\"ebHash\":\"eb03\",\"slot\":102}}}"
        , "{\"ns\":\"Consensus.LeiosKernel.TraceLeiosKernel\",\"data\":{\"kind\":\"LeiosVoteAcquired\",\"vote\":{\"ebHash\":\"eb03\",\"slot\":102}}}"
        ]
        `shouldBe` [CVoted "eb03" 102, CVoteAcquired "eb03" 102]

  describe "w31+ per-event namespaces" $ do
    it "parses BlockForged" $
      parse ["{\"ns\":\"Consensus.LeiosKernel.BlockForged\",\"data\":{\"kind\":\"LeiosBlockForged\",\"hash\":\"eb04\",\"slot\":200,\"numTxs\":2011,\"ebSize\":78000}}"]
        `shouldBe` [CEBForged "eb04" 200]
    it "parses BlockAcquired (real node.log shape)" $
      parse ["{\"at\":\"2026-07-27T08:57:45.5Z\",\"ns\":\"Consensus.LeiosKernel.BlockAcquired\",\"data\":{\"ebHash\":\"a23c6d\",\"ebSlot\":571219,\"kind\":\"LeiosBlockAcquired\"},\"sev\":\"Info\",\"thread\":\"125\",\"host\":\"starbook\"}"]
        `shouldBe` [CEBAcquired "a23c6d" 571219]
    it "resolves RB-keyed votes via AnnouncementAccepted + AddedToCurrentChain" $
      parse
        [ "{\"ns\":\"Consensus.LeiosKernel.AnnouncementAccepted\",\"data\":{\"kind\":\"LeiosAnnouncementAccepted\",\"ebHash\":\"eb05\",\"electionSlot\":300,\"ebBodySize\":70347,\"equivocation\":false}}"
        , "{\"ns\":\"ChainDB.AddBlockEvent.AddedToCurrentChain\",\"data\":{\"kind\":\"AddedToCurrentChain\",\"newtip\":\"" <> rb64 <> "@300\"}}"
        , "{\"ns\":\"Consensus.LeiosKernel.Voted\",\"data\":{\"kind\":\"LeiosVoted\",\"vote\":{\"rbHash\":\"" <> rb64 <> "\",\"voterId\":20},\"weight\":1.22e-2}}"
        , "{\"ns\":\"Consensus.LeiosKernel.VoteAcquired\",\"data\":{\"kind\":\"LeiosVoteAcquired\",\"vote\":{\"rbHash\":\"" <> rb64 <> "\",\"voterId\":32}}}"
        ]
        `shouldBe` [CAnnouncementAccepted "eb05" 300, CUndetailed, CNewTip rb64T 300, CVoted "eb05" 300, CVoteAcquired "eb05" 300]
    -- 11.2.3 nodes no longer trace AnnouncementAccepted.  The first peer
    -- BlockAnnouncement for a slot stands in for it, a later EB of the same
    -- slot (a slot battle) is only received, and EbValidated, which names the
    -- EB of the RB the node adopted, corrects the guess.  LeiosVoted names the
    -- EB itself; received votes, now in the LeiosPeer namespace, resolve
    -- through the RB.
    it "resolves 11.2.3 announcements and votes, through a slot battle" $
      parse
        [ ann "eb09" 800 "a b"
        , ann "eb08" 800 "a b"
        , ann "eb09" 800 "a c"
        , "{\"ns\":\"ChainDB.AddBlockEvent.AddedToCurrentChain\",\"data\":{\"kind\":\"AddedToCurrentChain\",\"newtip\":\"" <> rb64 <> "@800\"}}"
        , "{\"ns\":\"Consensus.LeiosKernel.EbValidated\",\"data\":{\"applied\":123,\"ebHash\":\"eb08\",\"ebSlot\":800,\"kind\":\"LeiosEbValidated\",\"reapplied\":2065}}"
        , "{\"ns\":\"Consensus.LeiosKernel.Voted\",\"data\":{\"ebHash\":\"eb08\",\"ebSlot\":800,\"kind\":\"LeiosVoted\",\"vote\":{\"rbHash\":\"" <> rb64 <> "\",\"voterId\":148}}}"
        , "{\"ns\":\"Consensus.LeiosPeer.VoteAcquired\",\"data\":{\"kind\":\"LeiosVoteAcquired\",\"peer\":{\"connectionId\":\"a b\"},\"tally\":4.4e-3,\"vote\":{\"rbHash\":\"" <> rb64 <> "\",\"voterId\":135},\"weight\":4.3e-3}}"
        ]
        `shouldBe` [CTracesValidation, CAnnouncementAccepted "eb09" 800, CEBHeader "eb08" 800, CUndetailed, CNewTip rb64T 800, CAnnouncementAccepted "eb08" 800, CRBAnnounces rb64T (Just "eb08"), CEBValidated "eb08" 800, CVoted "eb08" 800, CVoteAcquired "eb08" 800]
    -- A slot battle in a log naming pools (w47): two RBs share slot 900, only
    -- pool p1's announces an EB, and pool p2's wins the tie-break.  The
    -- announcement names its pool, the adoption its tip's issuer, so the
    -- winner announces nothing.  An announcement arriving after its RB links
    -- to it late, and a vote on an RB resolves through the RB's own EB.
    it "links RBs to EBs by pool through a slot battle (w47)" $
      parse
        [ annPool "eb10" 900 "p1"
        , selPool "ChainDB.AddBlockEvent.AddedToCurrentChain" "AddedToCurrentChain" "a" 900 "p1" [hdr "a" 900 1]
        , selPool "ChainDB.AddBlockEvent.SwitchedToAFork" "TraceAddBlockEvent.SwitchedToAFork" "b" 900 "p2" [hdr "b" 900 1]
        , selPool "ChainDB.AddBlockEvent.AddedToCurrentChain" "AddedToCurrentChain" "c" 950 "p3" [hdr "c" 950 2]
        , annPool "eb11" 950 "p3"
        , voteOn (hx "c")
        ]
        `shouldBe` [ CAnnouncementAccepted "eb10" 900
                   , CRBAnnounces (hx "a") (Just "eb10")
                   , CAdopted (hx "a") 900 Nothing
                   , CNewTip (hx "a") 900
                   , CRBAnnounces (hx "b") Nothing
                   , CAdopted (hx "b") 900 Nothing
                   , CNewTip (hx "b") 900
                   , CAdopted (hx "c") 950 (Just (hx "b"))
                   , CNewTip (hx "c") 950
                   , CAnnouncementAccepted "eb11" 950
                   , CRBAnnounces (hx "c") (Just "eb11")
                   , CVoted "eb11" 950
                   ]
    -- An RB can be adopted by switching to a fork rather than by extending the
    -- current chain. Both report the adopted tip in 'newtip', and the node votes
    -- on whatever it selected, so both must feed the linkage map. Listening only
    -- to AddedToCurrentChain silently drops the vote, which reads downstream as
    -- an unexplained abstention. Distinct from the CChainExtended cases below:
    -- this pins the vote *resolving* through a fork switch, not merely the tip
    -- advance being reported.
    it "resolves votes for an RB adopted by switching to a fork" $
      parse
        [ "{\"ns\":\"Consensus.LeiosKernel.AnnouncementAccepted\",\"data\":{\"kind\":\"LeiosAnnouncementAccepted\",\"ebHash\":\"eb07\",\"electionSlot\":699,\"ebBodySize\":70347,\"equivocation\":false}}"
        , "{\"ns\":\"ChainDB.AddBlockEvent.SwitchedToAFork\",\"data\":{\"kind\":\"TraceAddBlockEvent.SwitchedToAFork\",\"newSuffixSelectView\":{\"blockNo\":32,\"kind\":\"PraosTiebreakerView\",\"slotNo\":699},\"newtip\":\"" <> rb64 <> "@699\"}}"
        , "{\"ns\":\"Consensus.LeiosKernel.Voted\",\"data\":{\"kind\":\"LeiosVoted\",\"vote\":{\"rbHash\":\"" <> rb64 <> "\",\"voterId\":2},\"weight\":0.333333333333}}"
        ]
        `shouldBe` [CAnnouncementAccepted "eb07" 699, CUndetailed, CNewTip rb64T 699, CVoted "eb07" 699]
    it "emits AnnouncementAccepted, which is what makes an EB votable" $
      parse ["{\"ns\":\"Consensus.LeiosKernel.AnnouncementAccepted\",\"data\":{\"kind\":\"LeiosAnnouncementAccepted\",\"ebHash\":\"eb06\",\"electionSlot\":301,\"ebBodySize\":1,\"equivocation\":false}}"]
        `shouldBe` [CAnnouncementAccepted "eb06" 301]
    it "parses NodeIsLeader" $
      parse ["{\"ns\":\"Forge.Loop.NodeIsLeader\",\"data\":{\"kind\":\"TraceNodeIsLeader\",\"slot\":7}}"]
        `shouldBe` [CNodeIsLeader 7]
    it "flags a tip advance without its headers (AddedToCurrentChain)" $
      parse ["{\"ns\":\"ChainDB.AddBlockEvent.AddedToCurrentChain\",\"data\":{\"kind\":\"AddedToCurrentChain\",\"newtip\":\"" <> rb64 <> "@432\"}}"]
        `shouldBe` [CUndetailed, CNewTip rb64T 432]
    it "flags a fork switch without its headers too (SwitchedToAFork)" $
      parse ["{\"ns\":\"ChainDB.AddBlockEvent.SwitchedToAFork\",\"data\":{\"kind\":\"TraceAddBlockEvent.SwitchedToAFork\",\"newtip\":\"" <> rb64 <> "@433\"}}"]
        `shouldBe` [CUndetailed, CNewTip rb64T 433]
    it "links the adopted headers to their parents (DDetailed)" $
      parse
        [ added "a" 10 1 [hdr "a" 10 1]
        , added "c" 12 3 [hdr "b" 11 2, hdr "c" 12 3]
        ]
        `shouldBe` [ CAdopted (hx "a") 10 Nothing
                   , CNewTip (hx "a") 10
                   , CAdopted (hx "b") 11 (Just (hx "a"))
                   , CAdopted (hx "c") 12 (Just (hx "b"))
                   , CNewTip (hx "c") 12
                   ]
    it "links a fork to the block it branches from (DDetailed)" $
      parse
        [ added "a" 10 1 [hdr "a" 10 1]
        , added "b" 11 2 [hdr "b" 11 2]
        , switched "c" 12 2 [hdr "c" 12 2]
        , added "d" 13 3 [hdr "d" 13 3]
        ]
        `shouldBe` [ CAdopted (hx "a") 10 Nothing
                   , CNewTip (hx "a") 10
                   , CAdopted (hx "b") 11 (Just (hx "a"))
                   , CNewTip (hx "b") 11
                   , CAdopted (hx "c") 12 (Just (hx "a"))
                   , CNewTip (hx "c") 12
                   , CAdopted (hx "d") 13 (Just (hx "c"))
                   , CNewTip (hx "d") 13
                   ]
    it "maps NotVoted (a deliberate, protocol-legal abstention) with its reason" $
      parse ["{\"ns\":\"Consensus.LeiosKernel.NotVoted\",\"data\":{\"kind\":\"LeiosNotVoted\",\"ebHash\":\"eb07\",\"ebSlot\":540,\"reason\":\"chainTipDoesNotAnnounce\"}}"]
        `shouldBe` [CNotVoted "eb07" 540 "chainTipDoesNotAnnounce"]
    -- Mempool readings are far too voluminous to pass through one per event, so they
    -- are aggregated to one range per slot, emitted just ahead of the tick that
    -- closes that slot. The range also carries forward: the mempool as it stood when
    -- a slot began is one of that slot's readings, which is why slot 2's range starts
    -- at 300 rather than at its own first reading.
    it "aggregates mempool readings into one range per slot" $
      parse
        [ "{\"ns\":\"Forge.Loop.StartLeadershipCheck\",\"data\":{\"slot\":1}}"
        , "{\"ns\":\"Mempool.AddedTx\",\"data\":{\"kind\":\"TraceMempoolAddedTx\",\"mempoolSize\":{\"bytes\":100,\"numTxs\":1},\"tx\":{\"txid\":\"a\"}}}"
        , "{\"ns\":\"Mempool.AddedTx\",\"data\":{\"kind\":\"TraceMempoolAddedTx\",\"mempoolSize\":{\"bytes\":300,\"numTxs\":2},\"tx\":{\"txid\":\"b\"}}}"
        , "{\"ns\":\"Forge.Loop.StartLeadershipCheck\",\"data\":{\"slot\":2}}"
        , "{\"ns\":\"Mempool.RemoveTxs\",\"data\":{\"kind\":\"TraceMempoolRemoveTxs\",\"mempoolSize\":{\"bytes\":40,\"numTxs\":0},\"txs\":[]}}"
        , "{\"ns\":\"Forge.Loop.StartLeadershipCheck\",\"data\":{\"slot\":3}}"
        ]
        `shouldBe` [ CSlot 1
                   , CMempoolRange 100 300
                   , CSlot 2
                   , CMempoolRange 40 300
                   , CSlot 3
                   ]
    it "drops votes whose linkage is missing (truncated log prefix)" $
      parse ["{\"ns\":\"Consensus.LeiosKernel.VoteAcquired\",\"data\":{\"kind\":\"LeiosVoteAcquired\",\"vote\":{\"rbHash\":\"" <> rb64 <> "\",\"voterId\":1}}}"]
        `shouldBe` []

  describe "the slot clock" $ do
    -- The node logged a vote 0.4 ms before the tick of the slot it was cast in.
    let clock = SlotClock (UTCTime (fromGregorian 2026 12 3) 0) 1
        tickAt at s = "{\"at\":\"" <> at <> "\",\"ns\":\"Forge.Loop.StartLeadershipCheck\",\"data\":{\"kind\":\"TraceStartLeadershipCheck\",\"slot\":" <> BSL8.pack (show (s :: Int)) <> "}}"
        votedAt at = "{\"at\":\"" <> at <> "\",\"ns\":\"Consensus.LeiosKernel.Voted\",\"data\":{\"ebHash\":\"e1\",\"ebSlot\":411631,\"kind\":\"LeiosVoted\",\"vote\":{\"rbHash\":\"" <> rb64 <> "\",\"voterId\":14}}}"
        lns =
          [ tickAt "2026-12-07T18:20:33.005395214Z" 411633
          , votedAt "2026-12-07T18:20:34.003911679Z"
          , tickAt "2026-12-07T18:20:34.004347721Z" 411634
          ]
    it "opens a slot from an event logged before its tick" $
      parseNodeLogWith (Just clock) (BSL8.unlines lns)
        `shouldBe` [CSlot 411633, CSlot 411634, CVoted "e1" 411631]
    it "without a clock, keeps the log's order" $
      parse lns `shouldBe` [CSlot 411633, CVoted "e1" 411631, CSlot 411634]
    it "opens only the next slot, leaving a longer silence a gap" $
      parseNodeLogWith (Just clock) (BSL8.unlines [lns !! 0, votedAt "2026-12-07T18:20:35.5Z"])
        `shouldBe` [CSlot 411633, CVoted "e1" 411631]

  describe "irrelevant input" $ do
    it "drops other Leios kinds, banners, and junk" $
      parse
        [ "==== run started at 2026-08-05T17:59:59Z (pid 177093) ===="
        , "{\"ns\":\"Consensus.LeiosKernel.Msg\",\"data\":{\"kind\":\"LeiosKernelMsg\",\"msg\":\"runLeiosVoting: disabled\"}}"
        , "{\"ns\":\"Consensus.LeiosKernel.BlockPointMissing\",\"data\":{\"kind\":\"LeiosBlockPointMissing\",\"ebHash\":\"x\",\"ebSlot\":1}}"
        , "{\"ns\":\"ChainDB.AddBlockEvent\",\"data\":{\"kind\":\"AddedBlockToQueue\"}}"
        ]
        `shouldBe` []
