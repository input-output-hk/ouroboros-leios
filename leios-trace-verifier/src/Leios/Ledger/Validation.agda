{-# OPTIONS --safe #-}

-- Compatibility import for the verifier's ledger backends. The interface,
-- state machine, checker and generic proofs belong to the formal spec.
module Leios.Ledger.Validation where

open import Leios.Validation.Functionality public

-- A trace without transaction bodies abstracts from ledger validity.
acceptAll : ∀ {EB} → Backend EB
acceptAll = record { verdict = λ _ → accept }
