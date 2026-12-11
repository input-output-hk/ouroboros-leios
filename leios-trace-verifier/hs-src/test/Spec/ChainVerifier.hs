{-# LANGUAGE OverloadedStrings #-}

-- | Behavioural tests for the chain verifier itself, as distinct from the node.log
--   parser covered by "Spec.ChainEvents". Each case is a hand-written event list run
--   through the whole pipeline — translation into spec actions, then the Agda
--   verifier — so what they pin down is the translator decisions that determine
--   whether an obligation is raised at all, and whether the spec then discharges it.
--
--   'verifyChainTraceFinalFromSlot' is used rather than the streaming entry point
--   because a fixed event list is a complete log: the trailing slot can be
--   adjudicated, so every slot in a fixture is checked.
module Spec.ChainVerifier (
  chainVerifier,
) where

import ChainEvents (ChainEvent (..))
import Data.Text (Text)
import LinearLeiosLib (verifyChainTraceFinalFromSlot)
import Test.Hspec (Spec, describe, it, shouldBe, shouldNotBe)

-- | Three equal-stake pools with the SUT last, mirroring the devnet the chain
--   verifier is exercised against. The figures have to be non-zero: vote
--   eligibility is the CIP-0164 committee, computed from the stake distribution
--   rather than a per-slot lottery.
stakeDist :: [Integer]
stakeDist = [1000000000, 1000000000, 1000000000]

-- | Verify a fixed event list starting at slot 0, returning just the status.
--
--   Timings are the ones the chain app hardcodes — Lhdr 1, Lvote 4, Ldiff 7 — under
--   which an announced EB's voting window opens at @ebSlot + 3 * Lhdr == ebSlot + 3@
--   and its deadline is @ebSlot + 3 * Lhdr + Lvote == ebSlot + 7@. Abstention is
--   licensed throughout the window by 'VT-Defer' and only forced at the deadline, so a
--   fixture testing a withheld vote has to run as far as @ebSlot + 7@.
--
--   The ranking block's body capacity is a small round number here, and fixtures give
--   their mempool ranges relative to it, so "an EB was owed" is legible at a glance.
capacity :: Integer
capacity = 100

-- | A mempool that cannot fit in the ranking block, so an EB is owed.
overflowing :: ChainEvent
overflowing = CMempoolRange 200 200

-- | A mempool that fits, so no EB is owed and abstaining is legal.
fitting :: ChainEvent
fitting = CMempoolRange 50 50

verify :: [Integer] -> Bool -> [ChainEvent] -> Text
verify slots authoritative evs =
  fst
    ( snd
        ( verifyChainTraceFinalFromSlot
            3
            2
            stakeDist
            1
            4
            7
            slots
            authoritative
            capacity
            evs
            0
        )
    )

-- | Eligibility taken from the log, as happens for any epoch the queried schedule
--   cannot cover.
fromLog :: [ChainEvent] -> Text
fromLog = verify [] False

-- | Verify from a given start slot, as a windowed verifier does for each window.
verifyFrom :: Integer -> [ChainEvent] -> Text
verifyFrom from evs =
  fst
    ( snd
        (verifyChainTraceFinalFromSlot 3 2 stakeDist 1 4 7 [] False capacity evs from)
    )

-- | An EB announced and acquired in slot 1 and voted in slot 4, the first slot of its
--   window. Runs to slot 8, past the deadline at 7, so that 'dropVotes' of this same
--   fixture reaches the slot where a vote is actually forced.
announcedAndVoted :: [ChainEvent]
announcedAndVoted =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "eb" 1
  , CEBAcquired "eb" 1
  ]
    <> adopt "rb1" 1 Nothing
    <> [CSlot 2, CSlot 3, CSlot 4, CVoted "eb" 1]
    <> [CSlot s | s <- [5 .. 8]]

-- | The same EB fetched but never announced on the chain, so nothing makes it
--   votable and abstaining is correct.
acquiredNotAnnounced :: [ChainEvent]
acquiredNotAnnounced =
  [ CSlot 0
  , CSlot 1
  , CEBAcquired "eb" 1
  , CSlot 2
  , CSlot 3
  , CSlot 4
  , CSlot 5
  ]

-- | The announcer heads the chain: the node adopted the ranking block of the EB's
--   election slot, and nothing after it. The window stays open and the vote is due.
adoptedAtAnnouncer :: [ChainEvent]
adoptedAtAnnouncer =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "eb" 1
  , CEBAcquired "eb" 1
  ]
    <> adopt "rb1" 1 Nothing
    <> [CSlot s | s <- [2 .. 8]]

-- | The chain moves strictly past the announcer, so the EB can no longer be
--   certified and the window closes. Abstaining at slot 4 is then correct.
adoptedPastAnnouncer :: [ChainEvent]
adoptedPastAnnouncer =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "eb" 1
  , CEBAcquired "eb" 1
  ]
    <> adopt "rb1" 1 Nothing
    <> [CSlot 2]
    <> adopt "rb2" 2 (Just "rb1")
    <> [CSlot s | s <- [3 .. 8]]

-- | A slot battle: the announcer is adopted, then a competing ranking block of
--   the same slot that announces nothing wins and heads the chain.  Nothing
--   is then votable.  Without the log's tie between ranking block and EB, the
--   slot alone credits the winner with the loser's EB, and abstaining fails.
slotBattleLost :: Bool -> [ChainEvent]
slotBattleLost linked =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "eb" 1
  , CEBAcquired "eb" 1
  ]
    <> [CRBAnnounces "rb1a" (Just "eb") | linked]
    <> adopt "rb1a" 1 Nothing
    <> [CRBAnnounces "rb1b" Nothing | linked]
    <> adopt "rb1b" 1 Nothing
    <> [CSlot s | s <- [2 .. 8]]

-- | The slot battle as an 11.2.3 node logs it: the log ties only the loser to
--   the EB, the winner announces nothing and no link is logged for it.  The
--   rival's link rules out crediting the winner with the slot's EB.
slotBattleLostWinnerUnlinked :: [ChainEvent]
slotBattleLostWinnerUnlinked =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "eb" 1
  , CEBAcquired "eb" 1
  ]
    <> adopt "rb1a" 1 Nothing
    <> [CRBAnnounces "rb1a" (Just "eb"), CEBValidated "eb" 1]
    <> adopt "rb1b" 1 Nothing
    <> [CSlot s | s <- [2 .. 8]]

-- | An EB announced and adopted at slot 1 whose body arrives only in the given
--   slot, if at all; the node never votes.  Until the body is there the node
--   cannot have validated the EB, so it owes no vote for it.
bodyAt :: Maybe Integer -> [ChainEvent]
bodyAt mBody =
  [CSlot 0, CSlot 1, CAnnouncementAccepted "eb" 1]
    <> adopt "rb1" 1 Nothing
    <> concat [CSlot s : [CEBAcquired "eb" 1 | mBody == Just (toInteger s)] | s <- [2 .. 9]]

-- | A vote for an EB whose body never arrived: the node cannot have validated it.
votedWithoutBody :: [ChainEvent]
votedWithoutBody =
  [CSlot 0, CSlot 1, CAnnouncementAccepted "eb" 1]
    <> adopt "rb1" 1 Nothing
    <> [CSlot 2, CSlot 3, CSlot 4, CVoted "eb" 1]
    <> [CSlot s | s <- [5 .. 8]]

-- | The ranking block of slot 1 reaches the node only in slot 4, which adopts it
--   and votes for its EB in the same slot, as the CIP allows.
adoptedAndVotedLate :: [ChainEvent]
adoptedAndVotedLate =
  [CSlot 0, CSlot 1, CAnnouncementAccepted "eb" 1, CEBAcquired "eb" 1]
    <> [CSlot 2, CSlot 3, CSlot 4]
    <> adopt "rb1" 1 Nothing
    <> [CVoted "eb" 1]
    <> [CSlot s | s <- [5 .. 8]]

-- | A slot battle as an 11.2.3 node logs it: two EBs' headers for slot 1, both
--   ranking blocks adopted, and only then @EbValidated@ naming the winner's EB,
--   which the node votes for.
slotBattleValidatedLate :: [ChainEvent]
slotBattleValidatedLate =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "ebA" 1
  , CEBHeader "ebB" 1
  , CEBAcquired "ebA" 1
  , CEBAcquired "ebB" 1
  ]
    <> adopt "rb1a" 1 Nothing
    <> adopt "rb1b" 1 Nothing
    <> [CAnnouncementAccepted "ebB" 1, CRBAnnounces "rb1b" (Just "ebB")]
    <> [CSlot 2, CSlot 3, CSlot 4, CVoted "ebB" 1]
    <> [CSlot s | s <- [5 .. 8]]

-- | The same slot battle with @EbValidated@ only in the next slot: the block's
--   announcement has to come from reading ahead.
slotBattleValidatedNextSlot :: [ChainEvent]
slotBattleValidatedNextSlot =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "ebA" 1
  , CEBHeader "ebB" 1
  , CEBAcquired "ebA" 1
  , CEBAcquired "ebB" 1
  ]
    <> adopt "rb1a" 1 Nothing
    <> adopt "rb1b" 1 Nothing
    <> [CSlot 2, CAnnouncementAccepted "ebB" 1, CRBAnnounces "rb1b" (Just "ebB"), CEBValidated "ebB" 1]
    <> [CSlot 3, CSlot 4, CVoted "ebB" 1]
    <> [CSlot s | s <- [5 .. 8]]

-- | A log that traces validation (another EB is validated in slot 0), with an EB
--   whose body arrives in slot 1 and which is validated in the given slot, if at
--   all; voted in slot 4 if asked.
validatedAt :: Maybe Integer -> Bool -> [ChainEvent]
validatedAt mValid voted =
  [CSlot 0, CEBValidated "other" 0, CSlot 1, CAnnouncementAccepted "eb" 1, CEBAcquired "eb" 1]
    <> adopt "rb1" 1 Nothing
    <> concat
      [ CSlot s : [CEBValidated "eb" 1 | mValid == Just (toInteger s)] <> [CVoted "eb" 1 | voted, s == 4]
      | s <- [2 .. 9]
      ]

-- | A log marked as tracing validation that has shown no @EbValidated@ yet, as a
--   verifier started mid-log sees it: an EB with its body but never validated
--   owes no vote.
markedUnvalidated :: [ChainEvent]
markedUnvalidated =
  [CTracesValidation, CSlot 0, CSlot 1, CAnnouncementAccepted "eb" 1, CEBAcquired "eb" 1]
    <> adopt "rb1" 1 Nothing
    <> [CSlot s | s <- [2 .. 9]]

-- | The EB a ranking block announces, named by @EbValidated@ two slots after the
--   block's adoption, then voted for.
validatedTwoSlotsLate :: [ChainEvent]
validatedTwoSlotsLate =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "ebA" 1
  , CEBHeader "ebB" 1
  , CEBAcquired "ebA" 1
  ]
    <> adopt "rb1" 1 Nothing
    <> [CSlot 2, CSlot 3, CEBAcquired "ebB" 1, CAnnouncementAccepted "ebB" 1, CRBAnnounces "rb1" (Just "ebB"), CEBValidated "ebB" 1]
    <> [CSlot 4, CVoted "ebB" 1]
    <> [CSlot s | s <- [5 .. 8]]

-- | One EB hash in two slots: the EB of slot 1 is superseded, and the producer of
--   slot 3 endorses the same transactions, so its EB has the same hash.  The node
--   votes for the second.
hashReused :: [ChainEvent]
hashReused =
  [CSlot 0, CSlot 1, CAnnouncementAccepted "eb" 1, CEBAcquired "eb" 1]
    <> adopt "rb1" 1 Nothing
    <> [CSlot 2, CSlot 3, CAnnouncementAccepted "eb" 3, CEBAcquired "eb" 3]
    <> adopt "rb3" 3 (Just "rb1")
    <> [CSlot 4, CNotVoted "eb" 1 "Superseded (SlotNo 3)"]
    <> [CSlot 5, CSlot 6, CVoted "eb" 3]
    <> [CSlot s | s <- [7 .. 11]]

-- | A repeat vote far from the original, and the bounded window a windowed verifier
--   would see when it reaches slot 20: overlap is 4, so the window starts at 16 and
--   contains neither the announcement nor the first vote.
votedTwiceFar :: [ChainEvent]
votedTwiceFar =
  [CSlot 0, CSlot 1, CAnnouncementAccepted "eb" 1, CEBAcquired "eb" 1]
    <> adopt "rb1" 1 Nothing
    <> [CSlot s | s <- [2 .. 3]]
    <> [CSlot 4, CVoted "eb" 1]
    <> [CSlot s | s <- [5 .. 19]]
    <> [CSlot 20, CVoted "eb" 1]
    <> [CSlot 21]

windowOfVotedTwiceFar :: [ChainEvent]
windowOfVotedTwiceFar =
  [CSlot s | s <- [16 .. 19]]
    <> [CSlot 20, CVoted "eb" 1]
    <> [CSlot 21]

-- | The same EB voted twice: once in its one legal slot 4, then again in slot 5.
votedTwice :: [ChainEvent]
votedTwice =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "eb" 1
  , CEBAcquired "eb" 1
  ]
    <> adopt "rb1" 1 Nothing
    <> [ CSlot 2
       , CSlot 3
       , CSlot 4
       , CVoted "eb" 1
       , CSlot 5
       , CVoted "eb" 1
       , CSlot 6
       ]

-- | Two announced EBs, each voted in its own slot. Requires the EB payload to be
--   derived from the hash: a constant one collapses both to the same spec-level
--   hash, and the second vote is then rejected as already cast.
twoVotes :: [ChainEvent]
twoVotes =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "eb1" 1
  , CEBAcquired "eb1" 1
  ]
    <> adopt "rb1" 1 Nothing
    <> [ CSlot 2
       , CSlot 3
       , CSlot 4
       , CVoted "eb1" 1
       , CSlot 5
       , CAnnouncementAccepted "eb2" 5
       , CEBAcquired "eb2" 5
       ]
    <> adopt "rb5" 5 (Just "rb1")
    <> [ CSlot 6
       , CSlot 7
       , CSlot 8
       , CVoted "eb2" 5
       , CSlot 9
       ]

-- | An EB announced and acquired, and voted, but its ranking block never adopted:
--   the chain head does not announce it, so the vote is not legal.
votedNotAdopted :: [ChainEvent]
votedNotAdopted =
  [ CSlot 0
  , CSlot 1
  , CAnnouncementAccepted "eb" 1
  , CEBAcquired "eb" 1
  , CSlot 2
  , CSlot 3
  , CSlot 4
  , CVoted "eb" 1
  , CSlot 5
  ]

-- | The node forges a ranking block in a slot it leads, on the tip it selected.
forgedOnTip :: [ChainEvent]
forgedOnTip =
  [CSlot 0, CSlot 1]
    <> adopt "rb1" 1 Nothing
    <> [CSlot 2, CNodeIsLeader 2, CRBForged "rb2" 2]
    <> adopt "rb2" 2 (Just "rb1")
    <> [CSlot 3]

-- | The node adopts a ranking block (hash, slot, parent) and it becomes the tip of
--   its selected chain.  An EB is votable only once the block of its election slot
--   heads the chain the Praos node selects.
adopt :: Text -> Integer -> Maybe Text -> [ChainEvent]
adopt h s p = [CAdopted h (fromInteger s) p, CNewTip h (fromInteger s)]

dropVotes :: [ChainEvent] -> [ChainEvent]
dropVotes = filter (not . isVote)
 where
  isVote (CVoted _ _) = True
  isVote _ = False

chainVerifier :: Spec
chainVerifier = do
  describe "slot ticks alone" $
    it "accepts a run in which the node does nothing" $
      fromLog [CSlot 0, CSlot 1, CSlot 2] `shouldBe` "ok"

  describe "EB production" $ do
    it "accepts an EB forged in a slot the log records as won" $
      fromLog [CSlot 0, CNodeIsLeader 0, CEBForged "eb" 0, CSlot 1] `shouldBe` "ok"
    it "rejects an EB forged with no leadership record" $
      fromLog [CSlot 0, CEBForged "eb" 0, CSlot 1] `shouldNotBe` "ok"
    it "accepts an EB forged in a slot an authoritative schedule says was won" $
      verify [0] True [CSlot 0, CEBForged "eb" 0, CSlot 1] `shouldBe` "ok"
    -- An EB is owed only when the mempool could not have fitted in the RB, so these
    -- two differ purely in the mempool reading. Without one at all, nothing is shown
    -- to be owed and abstaining is legal — the third case.
    it "rejects abstention in a slot an authoritative schedule says was won" $
      verify [0] True [CSlot 0, overflowing, CSlot 1] `shouldNotBe` "ok"
    it "accepts abstention when the mempool would have fitted in the ranking block" $
      verify [0] True [CSlot 0, fitting, CSlot 1] `shouldBe` "ok"
    it "accepts abstention when the log carries no mempool reading" $
      verify [0] True [CSlot 0, CSlot 1] `shouldBe` "ok"
    -- A range straddling the capacity cannot settle the question, and is excused
    -- rather than flagged: the node decides from a snapshot the log does not pin
    -- down, and a false violation ends the whole session.
    it "excuses abstention when the mempool range straddles the capacity" $
      verify [0] True [CSlot 0, CMempoolRange 50 200, CSlot 1] `shouldBe` "ok"
    -- A forge drains the mempool, and that drain is after the decision, so the low
    -- end of the range is the post-decision state. Reading the minimum here would
    -- excuse the slot precisely because the node's own block emptied the mempool —
    -- the case the rule exists to catch. Identical ranges, opposite verdicts,
    -- decided only by whether a ranking block was forged.
    it "judges a forge by the mempool before its own block drained it" $
      verify [0] True [CSlot 0, CRBForged "rb" 0, CMempoolRange 50 200, CSlot 1]
        `shouldNotBe` "ok"
    it "judges a slot with no forge by the low end of the range" $
      verify [0] True [CSlot 0, CMempoolRange 50 200, CSlot 1] `shouldBe` "ok"

  describe "voting" $ do
    it "accepts a vote cast in the first slot of the window" $
      fromLog announcedAndVoted `shouldBe` "ok"
    -- Abstention is licensed throughout the window by 'VT-Defer'; only at the deadline,
    -- ebSlot + 3 * Lhdr + Lvote, does neither it nor 'No-VT-Role' apply and a vote is
    -- forced. So this fixture has to reach slot 8 to be a violation at all.
    it "rejects a vote withheld to the deadline" $
      fromLog (dropVotes announcedAndVoted) `shouldNotBe` "ok"
    it "raises no obligation for an EB acquired but never announced" $
      fromLog acquiredNotAnnounced `shouldBe` "ok"
    it "accepts votes for two distinct EBs in one run" $
      fromLog twoVotes `shouldBe` "ok"
    -- What distinguishes these two is the obligation: with the announcer at the
    -- head a vote is forced at the deadline, past it there is none to force.
    it "keeps the window open when the tip only reaches the announcer" $
      fromLog adoptedAtAnnouncer `shouldNotBe` "ok"
    it "closes the window when the tip moves past the announcer" $
      fromLog adoptedPastAnnouncer `shouldBe` "ok"
    it "owes no vote when the slot battle's winner announces nothing" $
      fromLog (slotBattleLost True) `shouldBe` "ok"
    it "falls back to the slot when the log does not tie RB and EB" $
      fromLog (slotBattleLost False) `shouldNotBe` "ok"
    it "owes no vote when only the slot battle's loser is tied to the EB" $
      fromLog slotBattleLostWinnerUnlinked `shouldBe` "ok"
    it "refuses a repeat vote in the slot after the legal one" $
      fromLog votedTwice `shouldNotBe` "ok"
    it "refuses a repeat vote long after the legal one" $
      fromLog votedTwiceFar `shouldNotBe` "ok"
    -- Characterises what bounding the verified prefix would cost, rather than
    -- asserting it is desirable. Verification from slot 16 sees neither the
    -- acquisition nor the first vote, so CVoted names an EB the verifier does not
    -- know and is dropped, no VT-Role is raised, and the stale vote passes unnoticed. Any
    -- windowing scheme has to carry the announcement history forward, or accept
    -- this blind spot: the overlap width is sized for legitimate obligations and
    -- says nothing about how far back a spurious event may reach.
    it "loses a stale vote when the prefix cannot see the announcement" $
      verifyFrom 16 windowOfVotedTwiceFar `shouldBe` "ok"
    it "owes no vote for an EB whose body never arrives" $
      fromLog (bodyAt Nothing) `shouldBe` "ok"
    it "owes no vote for an EB whose body arrives after the deadline" $
      fromLog (bodyAt (Just 9)) `shouldBe` "ok"
    it "owes a vote for an EB whose body arrives inside the window" $
      fromLog (bodyAt (Just 3)) `shouldNotBe` "ok"
    it "refuses a vote for an EB whose body never arrived" $
      fromLog votedWithoutBody `shouldNotBe` "ok"
    it "accepts a vote cast in the slot that adopts its late ranking block" $
      fromLog adoptedAndVotedLate `shouldBe` "ok"
    it "accepts a vote for the slot battle's winner named after both adoptions" $
      fromLog slotBattleValidatedLate `shouldBe` "ok"
    it "accepts a vote for the slot battle's winner named in the next slot" $
      fromLog slotBattleValidatedNextSlot `shouldBe` "ok"
    it "owes no vote for an EB the node never validated, body or not" $
      fromLog (validatedAt Nothing False) `shouldBe` "ok"
    it "owes a vote for an EB validated inside the window" $
      fromLog (validatedAt (Just 3) False) `shouldNotBe` "ok"
    it "accepts a vote for an EB validated before it" $
      fromLog (validatedAt (Just 3) True) `shouldBe` "ok"
    it "refuses a vote for an EB not yet validated, where the log traces validation" $
      fromLog (validatedAt Nothing True) `shouldNotBe` "ok"
    it "owes no vote for an unvalidated EB in a log marked as tracing validation" $
      fromLog markedUnvalidated `shouldBe` "ok"
    it "accepts a vote for an EB its ranking block is tied to two slots late" $
      fromLog validatedTwoSlotsLate `shouldBe` "ok"
    it "tells apart two EBs with one hash in different slots" $
      fromLog hashReused `shouldBe` "ok"
    it "refuses a vote for an EB whose ranking block the node never adopted" $
      fromLog votedNotAdopted `shouldNotBe` "ok"

  describe "the Praos layer" $ do
    it "accepts a ranking block forged on the selected tip" $
      fromLog forgedOnTip `shouldBe` "ok"
    it "rejects a ranking block forged in a slot the node did not lead" $
      fromLog (filter (/= CNodeIsLeader 2) forgedOnTip) `shouldNotBe` "ok"
    it "rejects a lead in which the node forged nothing" $
      fromLog ([CSlot 0, CSlot 1] <> adopt "rb1" 1 Nothing <> [CSlot 2, CNodeIsLeader 2, CSlot 3])
        `shouldNotBe` "ok"
    it "rejects a switch to a shorter chain" $
      fromLog
        ( [CSlot 0, CSlot 1]
            <> adopt "rb1" 1 Nothing
            <> [CSlot 2, CAdopted "rb2" 2 (Just "rb1"), CNewTip "rb1" 1, CSlot 3]
        )
        `shouldNotBe` "ok"
    it "accepts a switch to an equally long fork" $
      fromLog
        ( [CSlot 0, CSlot 1]
            <> adopt "rb1" 1 Nothing
            <> [CSlot 2]
            <> adopt "rb2" 2 (Just "rb1")
            <> adopt "rb2'" 2 (Just "rb1")
            <> [CSlot 3]
        )
        `shouldBe` "ok"
