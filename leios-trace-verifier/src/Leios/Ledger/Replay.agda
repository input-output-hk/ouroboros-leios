-- Executable foreign boundary for replaying captured Dijkstra submissions.
-- The caller supplies decoded/translated transactions and their independently
-- checked Leios wire hashes. No ledger acceptance boolean crosses the FFI.
module Leios.Ledger.Replay where

open import Ledger.Prelude
open import Ledger.Prelude.Foreign.HSTypes
open import Class.Convertible
open import Class.Convertible.Foreign
open import Class.HasHsType
open import Class.HasHsType.Foreign
open import Tactic.Derive.HsType
open import Tactic.Derive.Convertible
open import Foreign.Haskell.Coerce
open import Ledger.Core.Foreign.ExternalFunctions
import Ledger.Dijkstra.Foreign
import Ledger.Dijkstra.Foreign.HSStructures
open import Ledger.Dijkstra.Foreign.Transaction
open import Ledger.Dijkstra.Foreign.Ledger
open import Ledger.Dijkstra.Specification.Abstract
import Ledger.Dijkstra.Specification.Transaction
import Ledger.Dijkstra.Specification.Ledger
import Ledger.Dijkstra.Specification.Leios.Types

-- Import the types used by the upstream native-to-spec translators, so
-- the generated package owns one consistent set of foreign types.
import Ledger.Core.Foreign.Address
import Ledger.Core.Foreign.Crypto.Base
import Ledger.Core.Foreign.Epoch
open import Ledger.Core.Specification.Epoch using (GlobalConstants; ℕEpochStructure)
import Ledger.Core.Specification.Epoch as E

record ReplayParameters : Type where
  field
    epochSizeMinusOne slotMillisMinusOne network maxSupply quorum
      maxKesEvo slotsPerKes stability randomness : ℕ

instance
  HsTy-ReplayParameters = autoHsType ReplayParameters ⊣ withConstructor "MkReplayParameters"
  Conv-ReplayParameters = autoConvert ReplayParameters

replayGlobals : ReplayParameters → GlobalConstants
replayGlobals p = record Ledger.Core.Foreign.Epoch.HSGlobalConstants
  { SlotsPerEpochᶜ = suc (ReplayParameters.epochSizeMinusOne p)
  ; Positive-ActiveSlotCoeff = GlobalConstants.Positive-ActiveSlotCoeff Ledger.Core.Foreign.Epoch.HSGlobalConstants
  ; NonZero-SlotsPerEpochᶜ = it
  ; SlotLengthᶜ = suc (ReplayParameters.slotMillisMinusOne p)
  ; NonZero-SlotLengthᶜ = it
  ; NetworkId = ReplayParameters.network p
  ; MaxLovelaceSupplyᶜ = ReplayParameters.maxSupply p
  ; Quorum = ReplayParameters.quorum p
  ; MaxKESEvoᶜ = ReplayParameters.maxKesEvo p
  ; SlotsPerKESPeriodᶜ = ReplayParameters.slotsPerKes p
  ; StabilityWindowᶜ = ReplayParameters.stability p
  ; RandomnessStabilisationWindowᶜ = ReplayParameters.randomness p
  }

private
  open Ledger.Dijkstra.Foreign.HSStructures using (DummyTransactionStructure; DummyAbstractFunctions)
  module DT = Ledger.Dijkstra.Specification.Transaction.TransactionStructure DummyTransactionStructure
  module DL = Ledger.Dijkstra.Specification.Ledger DummyTransactionStructure DummyAbstractFunctions

module _ (ext : ExternalFunctions) where
  open import Ledger.Dijkstra.Foreign.ExternalStructures ext
    using (HSTransactionStructure; HSAbstractFunctions)
  open Ledger.Dijkstra.Specification.Transaction.TransactionStructure HSTransactionStructure
  open import Ledger.Dijkstra.Specification.Ledger HSTransactionStructure HSAbstractFunctions
    using (LedgerEnv; LedgerState)
  open import Ledger.Dijkstra.Specification.Leios.Types cryptoStructure leiosCryptoStructure
    using (EndorserBlock)
  import Ledger.Dijkstra.Foreign.Script.Structure ext as HS
  import Ledger.Dijkstra.Specification.Script.ScriptPurpose HSTransactionStructure as SP
  open Computational

  lastContext : List ℕ → ℕ
  lastContext [] = 0
  lastContext (x ∷ []) = x
  lastContext (_ ∷ xs) = lastContext xs

  -- Wire hashes are indexed by the transaction-body identity. The importer
  -- rejects duplicate body identities and verifies each hash from the CBOR.
  digestOf : List (ℕ × ℕ) → TopLevelTx → ℕ
  digestOf [] tx = 0
  digestOf ((k , h) ∷ hashes) tx with k ≟ TxBody.txId (Tx.txBody tx)
  ... | yes _ = h
  ... | no _ = digestOf hashes tx

  -- Reference sizes use the ledger's logical transaction-size measure.
  -- The importer separately checks the exact raw-wire lengths and limits;
  -- Dijkstra's fee-size encoding and its Leios wire encoding differ.
  replay : HsType ((ℕ → ℕ) → (ℕ → Bool) → ReplayParameters → DL.LedgerEnv → DL.LedgerState → List DT.TopLevelTx
           → List (ℕ × ℕ) → ℕ → ComputationResult String DL.LedgerState)
  replay epochFunction scriptOutcome parameters lenv lst txs hashes bytes = replayResult
    where
      p = from parameters
      -- EB/LEDGERS uses epoch(slot) and epoch ordering, not reward-update
      -- first-slot arithmetic. Use the captured interpreter for epoch(slot)
      -- and retain a monotone natural-number embedding for epoch ordering.
      baseEpochs = E.ℕEpochStructure (replayGlobals p)
      es = record baseEpochs
        { epoch = from epochFunction
        ; +ᵉ≡+ᵉ' = λ {a} {b} → E.EpochStructure.+ᵉ≡+ᵉ' baseEpochs {a} {b}
        ; e<sucᵉ = λ {e} → E.EpochStructure.e<sucᵉ baseEpochs {e}
        ; ≤-predᵉ = λ {e} {e′} → E.EpochStructure.≤-predᵉ baseEpochs {e} {e′}
        }
      -- Native full validation establishes each top-level transaction's
      -- aggregate phase-2 outcome, including declared collateral-only txs.
      -- Contexts carry their transaction id, so mixed outcomes in one EB
      -- do not share the executable foreign instance's single Boolean.
      p2 = record HS.HSP2ScriptStructure
        { validPlutusScript = λ _ args _ _ → from scriptOutcome (lastContext args) ≡ true
        ; ExUnit-CommutativeMonoid = PlutusStructure.ExUnit-CommutativeMonoid HS.HSP2ScriptStructure
        ; Hashable-PlutusScript = PlutusStructure.Hashable-PlutusScript HS.HSP2ScriptStructure
        ; DecEq-CostModel = PlutusStructure.DecEq-CostModel HS.HSP2ScriptStructure
        ; DecEq-LangDepView = PlutusStructure.DecEq-LangDepView HS.HSP2ScriptStructure
        ; Show-CostModel = PlutusStructure.Show-CostModel HS.HSP2ScriptStructure
        ; DecEq-Language = PlutusStructure.DecEq-Language HS.HSP2ScriptStructure
        ; Show-Language = PlutusStructure.Show-Language HS.HSP2ScriptStructure
        ; ≤ᵉᵘ-Dec = PlutusStructure.≤ᵉᵘ-Dec HS.HSP2ScriptStructure
        ; DecEq-ExUnits = PlutusStructure.DecEq-ExUnits HS.HSP2ScriptStructure
        ; DecEQ-Prices = PlutusStructure.DecEQ-Prices HS.HSP2ScriptStructure
        ; Show-ExUnits = PlutusStructure.Show-ExUnits HS.HSP2ScriptStructure
        ; Show-Prices = PlutusStructure.Show-Prices HS.HSP2ScriptStructure
        ; Dec-validPlutusScript = λ {x} {args} {eu} {script} → ⁇ (from scriptOutcome (lastContext args) ≟ true)
        }
      scripts = record HS.HSScriptStructure { ps = p2 }
      tsStructure = record HSTransactionStructure
        { globalConstants = replayGlobals p
        ; epochStructure = es
        ; scriptStructure = coerce ⦃ TrustMe ⦄ scripts
        ; Hashable-ScriptIntegrity = coerce ⦃ TrustMe ⦄ (Ledger.Dijkstra.Specification.Transaction.TransactionStructure.Hashable-ScriptIntegrity HSTransactionStructure)
        ; govParams = coerce ⦃ TrustMe ⦄ (Ledger.Dijkstra.Specification.Transaction.TransactionStructure.govParams HSTransactionStructure)
        }
      hs = from hashes
      sz = from bytes
      abs : AbstractFunctions tsStructure
      abs = record (coerce ⦃ TrustMe ⦄ HSAbstractFunctions)
        { txRefHash = λ tx → digestOf hs (coerce ⦃ TrustMe ⦄ tx)
        ; ebSize = λ _ → sz
        ; valContext = λ info _ → coerce ⦃ TrustMe ⦄ (SP.TxInfo.txId (coerce ⦃ TrustMe ⦄ info))
        }
      open import Leios.Ledger.Validation.Dijkstra tsStructure abs 0 as D
      module RT = Ledger.Dijkstra.Specification.Transaction.TransactionStructure tsStructure
      ts : List RT.TopLevelTx
      ts = coerce ⦃ TrustMe ⦄ (map (from ⦃ Conv-Tx-TxLevelTop ⦄) txs)
      eb : EndorserBlock
      eb = record { ebTxRefs = map (λ tx → digestOf hs (coerce ⦃ TrustMe ⦄ tx) , RT.Tx.txSize tx) ts }
      replayResult : HsType (ComputationResult String DL.LedgerState)
      replayResult with D.decideEB ((coerce ⦃ TrustMe ⦄ (from ⦃ Conv-LedgerEnv ⦄ lenv)) , ts)
                          (coerce ⦃ TrustMe ⦄ (from ⦃ Conv-LedgerState ⦄ lst)) eb
      ... | yes (ls′ , _) = to (success {Err = String} {R = DL.LedgerState} (coerce ⦃ TrustMe ⦄ ls′))
      ... | no _ = to (failure {R = DL.LedgerState} "Dijkstra EB transition rejected the captured submission")

  {-# COMPILE GHC replay as replayDijkstraEB #-}
