-- | Imports from Agda.
module LinearLeiosLib (
  module P,
  module V,
  verifyChainTraceFromSlot,
  verifyChainTraceFinalFromSlot,
  verifyChainStreamFromSlot,
  verifyChainTraceWithLedgerFromSlot,
) where

import MAlonzo.Code.LinearLeiosVerifier as V
import qualified MAlonzo.Code.LinearLeiosVerifierChain as Chain
import ChainEvents (ChainEvent)
import LedgerReplayTypes (LedgerVerdict)
import Data.Text (Text)
import MAlonzo.Code.Parser as P

-- Legacy entry points retain their trace-only abstraction. Offline replay
-- uses the separate entry point, whose table comes from actual ledger checks.
verifyChainTraceFromSlot, verifyChainTraceFinalFromSlot ::
  Integer -> Integer -> [Integer] -> Integer -> Integer -> Integer -> [Integer] -> Bool -> Integer -> Maybe [Integer] -> [ChainEvent] -> Integer -> ([Text], (Text, Text))
verifyChainTraceFromSlot n sut stake hdr vote diff slots authoritative capacity seated =
  Chain.verifyChainTraceFromSlot n sut stake hdr vote diff slots authoritative capacity seated Nothing
verifyChainTraceFinalFromSlot n sut stake hdr vote diff slots authoritative capacity seated =
  Chain.verifyChainTraceFinalFromSlot n sut stake hdr vote diff slots authoritative capacity seated Nothing

verifyChainTraceWithLedgerFromSlot ::
  Integer -> Integer -> [Integer] -> Integer -> Integer -> Integer -> Integer -> Maybe [Integer] -> [LedgerVerdict] -> [ChainEvent] -> Integer -> ([Text], (Text, Text))
verifyChainTraceWithLedgerFromSlot n sut stake hdr vote diff capacity seated verdicts =
  Chain.verifyChainTraceFinalFromSlot n sut stake hdr vote diff [] False capacity seated (Just verdicts)

verifyChainStreamFromSlot ::
  Integer -> Integer -> [Integer] -> Integer -> Integer -> Integer -> [Integer] -> Bool -> Integer -> Maybe [Integer] -> [ChainEvent] -> Integer -> [ChainEvent] -> [(Integer, ([Text], (Text, Text)))]
verifyChainStreamFromSlot n sut stake hdr vote diff slots authoritative capacity seated =
  Chain.verifyChainStreamFromSlot n sut stake hdr vote diff slots authoritative capacity seated Nothing
