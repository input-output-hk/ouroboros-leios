-- | Results produced by native + formal ledger replay, keyed by the EB
-- and the trace model's selected-chain context. Not a serialized input API.
module LedgerReplayTypes (LedgerVerdict (..)) where

import Data.Text (Text)

data LedgerVerdict = LedgerVerdict !Text ![[Integer]] !Bool
  deriving (Eq, Show)
