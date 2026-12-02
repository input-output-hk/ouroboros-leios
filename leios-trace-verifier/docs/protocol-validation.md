# Protocol-level validation

## Modules and composition

The formal spec owns the ledger-independent validation interface and machine:

- `Leios.Validation.Interface`: results, requests/responses, and observations.
- `Leios.Validation.Functionality`: submission state, clock, backend, checker,
  bounded `InProgress`, and stability of successful results.
- `Leios.Linear.WithValidation`: protocol transitions for submission, query,
  acknowledgement, and vote processing after a response.
- `Leios.Linear.WithValidation.Connected`: a composite node with the validation
  port internalised, parameterised by a context-aware backend.

The bare `Leios.Linear` machine remains the protocol core used by existing
network/property modules. Its vote rule now requires a cached successful
answer; `SpecStructure.isValidityChecked` has been removed. A connected node
uses `WithValidation`, which starts with an empty cache and is responsible for
populating it. The bare core's sample trace supplies that cache as fixture
state, whereas the adapter's tests exercise the request/response transitions.

`LinearLeiosStack.agda` composes the adapter with both Praos and validation:

```text
                      Linear Leios + validation adapter
                         |                    |
                      base port         validation port
                         |                    |
                       Praos              Validation
```

The trace translator reports acquisition and completion observations. It no
longer submits a free-standing `QUERY Valid` before a vote: the protocol emits
the query and consumes the service response through machine composition.
The checker's hints name the complete internal execution, including the
request, service response, and resumed voting rule.

## Context and responses

A validation key is `(EB reference, selected-chain hash sequence)`. This
identifies the chain as represented by the abstract model, not an additional
cryptographic commitment to a native ledger snapshot. Protocol parameters and
stake are fixed for a verifier instance; segmentation creates fresh instances.

Acquisition submits the EB in the current context. Selecting a chain that
announces an available EB submits it in that context if necessary. Repeating
a submission in the same context does not restart its deadline. A different
context has its own submission and completion state.

A vote query records the expected key and action. Its response must match the
request and the current context. The original voting rule is rechecked after
the response, including the slot, committee, announcement and previous vote.
`Invalid`, `InProgress` and `Unknown` cannot authorise a vote. Submission
acknowledgements only update the cache; they do not trigger voting.

A diagnostic status query, used for `NotVoted tooLate`, inspects the most
recent submission of the named EB, even when its announcer is no longer the
tip. Such a response cannot resume a voting action.

## Current trace abstraction

The legacy offline simulation and streaming entry points use `acceptAll`,
abstracting from transaction validity. Existing acquisition events stand in for availability
of validation input. A logged vote supplies a completion observation before
the protocol query; this checks that a consistent execution exists, rather
than independently measuring the node's validation completion.

Full ledger replay instead uses `BlockTxsAcquired` and `EbValidated`, supplied
by the pinned node, to distinguish complete transaction acquisition from a
reference body and to observe successful completion explicitly. It does not
infer completion from a vote.

## Offline Dijkstra replay

The backend parameter of the connected node and verifier stack accepts both
the EB and context. The actual Dijkstra backend remains in
`Leios.Ledger.Validation.Dijkstra`, checked by `make ledger-validation`.

The `linear-leios-ledger-replay` command supplies the capture, translation and
backend path described in [ledger replay](ledger-replay.md). It provides:

1. Native EB bodies and ordered transaction bytes, including witnesses and
   scripts, captured before pruning (for example, through LeiosDB).
2. An initial ledger state and sufficient chain data to reconstruct the exact
   ledger environment/state for each validation context.
3. A checked translation from native transactions, EBs and ledger state to the
   formal ledger's `Submission` type, with reference/size binding checks.
4. A resolver from the protocol's modelled context to that ledger submission.
   Missing input must keep an EB unsubmitted, not be interpreted as a ledger
   rejection or silently passed through `acceptAll`.

Ordinary traces still do not carry these inputs: replay captures them in a
native-CBOR sidecar, translates them using the pinned ledger's conformance
adapters, and executes both native full validation and the formal EB rule.
Computed results are bound to native and modelled contexts before the
protocol backend uses them. Missing data is never an `acceptAll` fallback.

## Formal-spec dependency

The Nix build uses the published formal-spec commit
`3fc35867d2d9efdc347e43f410f2e39fcc1f9c01` from
`yveshauser/protocol-validation`, pinned in `flake.nix` and `flake.lock`.
That revision includes the validation interface, generic machine, protocol
adapter, composition and regression checks, as well as removal of the static
oracle.
