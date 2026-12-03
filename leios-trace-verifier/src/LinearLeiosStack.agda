-- Linear Leios connected to its base and validation services. Validation
-- requests are outputs of the protocol adapter; composition feeds the
-- service's responses back into the node before a vote can leave it.
open import Leios.Prelude hiding (id; _⊗_; _>>=_; return)
open import Leios.Config
open import Leios.SpecStructure using (SpecStructure)
open import CategoricalCrypto hiding (id; _∘_; eval; Trace)
import CategoricalCrypto as CC
import CategoricalCrypto.Machine.Trace as MT
open MT using (Checker; Checkable)
open import CategoricalCrypto.Machine.Trace.Compose
open import Data.List.NonEmpty using (List⁺; _∷_)
open import Leios.Ledger.Validation
open import Data.Bool using (if_then_else_)

module LinearLeiosStack
  (⋯ : SpecStructure) (let open SpecStructure ⋯) (params : Params)
  (BaseM : Machine (BaseAbstract.BaseNetwork B') (BaseAbstract.BaseIO B'))
  (baseᶜ : Checker BaseM)
  (baseH : Checkable.Hint baseᶜ)
  (baseMsg : Checkable.Hint baseᶜ → String)
  (valBackend : Backend (SpecStructure.EndorserBlock ⋯ × List (SpecStructure.Hash ⋯))) (Δ : ℕ)
  ⦃ _ : Show Hash ⦄ where

open import Leios.Linear.Trace.Verifier ⋯ params as V
  hiding (verifyTrace; Trace; StepWith; Entry; ⟨_,_⟩; ValidTrace; TraceErr)
import Leios.Linear.WithValidation ⋯ params as P
open Types params
open BaseAbstract B'

module VF = Functionality P.Submission P.Key
  (λ (eb , ctx) → getEBRef eb , ctx) valBackend Δ
open VF public using (ValState; ValHint; TICK; DONE)

BaseBelow = (FFD ⊗₀ BaseNetwork) ⊗₀ VotingC
BaseAbove = (FFD ⊗₀ BaseIO) ⊗₀ VotingC
Bottom = (BaseBelow ⊗₀ P.Ready) ⊗₀ VF.ValObs

Below : Machine Bottom P.Below
Below = (((CC.id ⊗₁ BaseM) ⊗₁ CC.id) ⊗₁ CC.id) ⊗₁ VF.ValM

belowᶜ : Checker Below
belowᶜ = (((idᶜ ⊗ᶜ baseᶜ) ⊗ᶜ idᶜ) ⊗ᶜ idᶜ) ⊗ᶜ VF.valᶜ

Stack : Machine Bottom (IO ⊗₀ Adv)
Stack = P.Protocol CC.∘ Below

stackᶜ : Checker Stack
stackᶜ = P.checker ∘ᶜ belowᶜ

H : Type
H = Checkable.Hint belowᶜ ⊎ P.Hint

ffdᴴ baseᴴ voteᴴ readyᴴ : H
ffdᴴ = inj₁ (inj₁ (inj₁ (inj₁ (inj₁ tt))))
baseᴴ = inj₁ (inj₁ (inj₁ (inj₁ (inj₂ baseH))))
voteᴴ = inj₁ (inj₁ (inj₁ (inj₂ tt)))
readyᴴ = inj₁ (inj₁ (inj₂ tt))

valᴴ : ValHint → H
valᴴ h = inj₁ (inj₂ h)

leiosᴴ : Action → H
leiosᴴ a = inj₂ (P.core a)

deliverᴴ : Checkable.Hint baseᶜ → H
deliverᴴ h = inj₁ (inj₁ (inj₁ (inj₁ (inj₂ h))))

leiosState : Machine.State Stack → LeiosState
leiosState s = P.node (proj₂ s)

valState : Machine.State Stack → VF.ValState
valState s = proj₂ (proj₁ s)

-- The existing translators initialise the base/core pair. The adapter
-- starts with no acquired EBs, pending requests or successful responses.
initStack : (((⊤ × Machine.State BaseM) × ⊤) × LeiosState) → ℕ → Machine.State Stack
initStack (b , s) n = ((b , tt) , VF.initValState n) , P.initial s

queryEB : Machine.State Stack → Action → Maybe EndorserBlock
queryEB s (VT-Role-Action _ eb _) = just eb
queryEB s (No-VT-Role-Action _) = case getCurrentEBHash (leiosState s) of λ where
  nothing → nothing
  (just h) → case LeiosState.lookupEB (leiosState s) h of λ where
    nothing → nothing
    (just eb) → if ⌊ ¿ P.key (leiosState s) eb ∈ˡ P.submitted (proj₂ s) ¿ ⌋ then just eb else nothing
queryEB _ _ = nothing

hintsFor : Machine.State Stack → Action → List⁺ H
hintsFor s a@(VT-Role-Action _ _ _) =
  ffdᴴ ∷ leiosᴴ a ∷ valᴴ (just Valid) ∷ inj₂ (P.answer (just Valid)) ∷ voteᴴ ∷ []
hintsFor s a@(No-VT-Role-Action _) with queryEB s a
... | nothing = ffdᴴ ∷ leiosᴴ a ∷ []
... | just eb = ffdᴴ ∷ leiosᴴ a
  ∷ valᴴ (just (VF.status (valState s) (P.key (leiosState s) eb)))
  ∷ inj₂ (P.answer nothing) ∷ []
hintsFor _ a@(EB-Role-Action _ _) = ffdᴴ ∷ leiosᴴ a ∷ ffdᴴ ∷ []
hintsFor _ a@(No-EB-Role-Action _) = ffdᴴ ∷ leiosᴴ a ∷ []
hintsFor _ a@(Base₁-Action _) = ffdᴴ ∷ leiosᴴ a ∷ baseᴴ ∷ []
hintsFor _ a@(Base₂-Action _) = ffdᴴ ∷ leiosᴴ a ∷ voteᴴ ∷ []
hintsFor _ a@(Slot-Action n) = ffdᴴ ∷ leiosᴴ a ∷ baseᴴ ∷ leiosᴴ (Chain-Action (suc n)) ∷ []
hintsFor _ a@(Cert₁-Action _) = voteᴴ ∷ leiosᴴ a ∷ baseᴴ ∷ []
hintsFor _ a@(Cert₂-Action _) = voteᴴ ∷ leiosᴴ a ∷ baseᴴ ∷ []
hintsFor _ a@(Cert₃-Action _) = voteᴴ ∷ leiosᴴ a ∷ voteᴴ ∷ []
hintsFor _ a = leiosᴴ a ∷ []

data StackInput : Type where
  ffdᵢ : FFDT Out → StackInput
  netᵢ : List BaseMsg → StackInput
  voteᵢ : VotingT In → StackInput
  ioᵢ : IOT In → StackInput
  obsᵢ : VF.ValObsF In → StackInput
  readyᵢ : P.ReadyF In → StackInput

opaque
  unfolding _⊗₀_

  toStackInput : StackInput → MT.Input Stack
  toStackInput (ffdᵢ i) = inj₁ (inj₁ (inj₁ (inj₁ (inj₁ i))))
  toStackInput (netᵢ bs) = inj₁ (inj₁ (inj₁ (inj₁ (inj₂ bs))))
  toStackInput (voteᵢ i) = inj₁ (inj₁ (inj₁ (inj₂ i)))
  toStackInput (ioᵢ i) = inj₂ (inj₁ i)
  toStackInput (obsᵢ o) = inj₁ (inj₂ o)
  toStackInput (readyᵢ r) = inj₁ (inj₁ (inj₂ r))

stack : MT.Checkable Stack toStackInput
stack = record
  { Hint = Checkable.Hint stackᶜ
  ; hintOf = Checkable.hintOf stackᶜ
  ; Err = λ h m → Checkable.Err stackᶜ h (toStackInput m)
  ; checkStep = λ h m → Checkable.checkStep stackᶜ h (toStackInput m) }

open MT.Verifier Stack stack public

-- Error reporting for the composed loop. A protocol rejection retains the
-- detailed core error; validation failures identify the offending service.
Layers : Machine (Bottom ⊗₀ P.Below) ((IO ⊗₀ Adv) ⊗₀ P.Below)
Layers = modifyStepRel ∘σ (Below ⊗₁ P.Protocol)

layersᶜ : Checker Layers
layersᶜ = reindexᶜ ∘σ ∘σ-back (belowᶜ ⊗ᶜ P.checker)

layerMsg : ∀ h i s → Checkable.Err layersᶜ h i s → String
layerMsg (inj₂ a) i s e
  with side {Bottom} {P.Below} {P.Below} {IO ⊗₀ Adv} {Below} {P.Protocol}
    (app (∘σ {Bottom} {P.Below} {IO ⊗₀ Adv} {In}) i)
... | inj₂ (m , _) = P.errorMessage a m (proj₂ s) e
... | inj₁ _ = "protocol hint on a lower-layer step"
layerMsg (inj₁ (inj₁ (inj₁ (inj₁ (inj₂ h))))) _ _ _ = baseMsg h
layerMsg (inj₁ (inj₂ _)) _ _ _ = "validation of EB: the service result contradicts the trace"
layerMsg _ _ _ _ = "a wire step was rejected"

loopMsg : ∀ {hs j s} → TrErr {A = Bottom} {B = IO ⊗₀ Adv} {C = P.Below} layersᶜ hs j s → String
loopMsg (here {h = h} {i = i} {s = s} e) = layerMsg h i s e
loopMsg (there _ _ e) = loopMsg e
loopMsg (short _ _) = "an internal protocol response has no checker hint"
loopMsg (long _ _) = "checker hints remain after an external output"

traceMsg : ∀ {s es} → TraceErr s es → String
traceMsg (here e) = loopMsg e
traceMsg (there _ e) = traceMsg e

data Item : Type where
  entry : Action → StackInput → Item
  deliver : Checkable.Hint baseᶜ → List BaseMsg → Item
  base : ℕ → Item
  val : ValHint → StackInput → Item
  acquired : EndorserBlock → Item
  completedᵢ : EBRef → Item
  inspectᵢ : ValidationResult → EBRef → Item

submitᵥ : EndorserBlock → Item
submitᵥ = acquired

tickᵥ : Item
tickᵥ = val nothing (obsᵢ TICK)

doneᵥ : EBRef → Item
doneᵥ = completedᵢ

expectᵥ : ValidationResult → EBRef → Item
expectᵥ = inspectᵢ

record Cursor : Type where
  constructor cursor
  field state : Machine.State Stack
        pending : Trace

flushItems : Machine.State Stack → Trace → String ⊎ Machine.State Stack
flushItems s es with verifyTrace s es
... | inj₁ e = inj₁ (traceMsg e)
... | inj₂ (s′ , _) = inj₂ s′

one : Machine.State Stack → Item → Trace
one s (entry a m) = ⟨ hintsFor s a , m ⟩ ∷ []
one s (deliver h bs) = ⟨ deliverᴴ h ∷ [] , netᵢ bs ⟩ ∷ []
one s (val h m) = ⟨ valᴴ h ∷ [] , m ⟩ ∷ []
one s (acquired eb) =
  ⟨ readyᴴ ∷ inj₂ (P.ready eb) ∷ valᴴ nothing ∷ inj₂ (P.answer nothing) ∷ [] , readyᵢ (P.READY eb) ⟩ ∷ []
one s (completedᵢ h) =
  ⟨ valᴴ nothing ∷ [] , obsᵢ (DONE (h , LeiosState.validationContext (leiosState s))) ⟩ ∷ []
one s (inspectᵢ r h) =
  ⟨ readyᴴ ∷ inj₂ (P.probe h) ∷ valᴴ (just r) ∷ inj₂ (P.answer (just r)) ∷ [] , readyᵢ (P.CHECK h) ⟩ ∷ []
one s (base n) with certRequest (leiosState s)
... | nothing = ⟨ hintsFor s (Base₁-Action n) , ffdᵢ FFDT.SLOT ⟩ ∷ []
... | just _ = ⟨ hintsFor s (Base₂-Action n) , ffdᵢ FFDT.SLOT ⟩
  ∷ ⟨ hintsFor s (Cert₁-Action n) , voteᵢ (CERT nothing) ⟩ ∷ []

-- A ledger response can make a newly selected EB need validation in a new
-- context. The protocol then submits it before the composed step returns.
-- Both alternatives are checked against the actual machine derivation.
flushOne : Machine.State Stack → Item → String ⊎ Machine.State Stack
flushOne s item@(entry a@(Slot-Action _) m) with flushItems s (one s item)
... | inj₂ s′ = inj₂ s′
... | inj₁ e with hintsFor s a
... | h ∷ hs = flushItems s
  (⟨ h ∷ (hs ++ valᴴ nothing ∷ inj₂ (P.answer nothing) ∷ []) , m ⟩ ∷ [])
flushOne s item = flushItems s (one s item)

-- Check each external event against its internally composed execution.
-- Hints and context identifiers are computed from the reached state.
stepItems : Cursor → List Item → String ⊎ Cursor
stepItems c [] = inj₂ c
stepItems (cursor s pending) (item ∷ items) with flushOne s item
... | inj₁ e = inj₁ e
... | inj₂ s′ = stepItems (cursor s′ pending) items

finishItems : Cursor → String ⊎ Machine.State Stack
finishItems (cursor s pending) = flushItems s (L.reverse pending)

verifyItems : Machine.State Stack → List Item → String ⊎ Machine.State Stack
verifyItems s items with stepItems (cursor s []) items
... | inj₁ e = inj₁ e
... | inj₂ c = finishItems c
