# Capturing and replaying Dijkstra ledger validation

`linear-leios-ledger-replay` supplies the complete native transaction and
ledger inputs missing from ordinary node logs. It has four subcommands:
`snapshot`, `capture`, `replay`, and `verify`.

## 1. Save the ledger context

Capture the announcing ranking block's ledger state while the node still
retains that point. The voting implementation validates an EB against that
announcer's state, ticked to its announcing slot, not against a later tip.

```sh
nix run .#linear-leios-ledger-replay -- snapshot \
  --socket-path /path/to/node.socket \
  --shelley-genesis testnet/config/shelley-genesis.json \
  --context-slot 123 \
  --context-hash <announcing-ranking-block-hash> \
  --epoch 0 \
  --out-file snapshot-123.json
```

Omit **both** context options to acquire the current volatile tip instead.
The command queries the chain point, Dijkstra debug ledger state, complete
UTxO table, and era history through one acquired local-state-query connection.
The pinned consensus debug-state query omits the out-of-line UTxO table; the
exporter explicitly fetches and stows it. A failed historical
acquisition is an error; it does not substitute the current tip.

The snapshot contains native CBOR for the ledger environment, full ledger
state, and enactment state; the guardrails policy hash; and serialized globals.
Epoch sizes, starting slots, relative times, and slot lengths come from the
node's actual hard-fork interpreter. Include additional `--epoch` arguments
when transaction validity intervals or script evaluation need another epoch.
The acquired state's current epoch and genesis epoch are always captured.
Missing
history during replay is an input error, not an invented fixed epoch schedule.

The Shelley genesis file supplies the network's static globals and must be
the genesis used by the node. The captured native ledger state is a trusted
starting snapshot: this command does not independently replay the chain from
genesis or authenticate that state with a ledger-state commitment.

For instrumentation at an exact node validation boundary, the library exposes
`makeSnapshot` and `captureGlobals`, accepting the native environment, state,
enactment state, globals, and epochs. This avoids a subsequent node query.

## 2. Export the EB and its transaction bodies

```sh
nix run .#linear-leios-ledger-replay -- capture \
  --snapshot snapshot-123.json \
  --leios-db /path/to/node-db/leios.vol.db \
  --leios-db /path/to/node-db/leios.imm.db \
  --eb-hash <endorser-block-hash> \
  --observed-slot 124 \
  --out-file eb-123.json
```

Use the slot in which complete validation input became available, as recorded
by `Consensus.LeiosKernel.BlockTxsAcquired`. The reference-body event
`BlockAcquired` alone is insufficient.

Partitions are opened read-only and tried in argument order. The exporter
reads the EB body and concatenated transaction closure together, preserves
reference order, and checks:

- The exact EB body hashes to the requested EB identity.
- References are nonempty, have 32-byte hashes, and have no duplicate hashes.
- The closure has exactly the declared length.
- Every transaction's bytes match both its reference hash and wire size.

An absent/pruned or partially filled closure fails capture. In particular,
allocated zero-filled bytes do not count as acquired transaction bodies.

## 3. Replay a submission independently

```sh
nix run .#linear-leios-ledger-replay -- replay eb-123.json
```

The command prints one JSON result per capture. Successful validation runs:

1. Native Dijkstra `LEDGER` with `ValidateAll`, deriving state annotations
   against each reached ledger state. This supplies actual signature, Plutus,
   encoding, asset, and other concrete checks.
2. The pinned native ledger's conformance translation of transactions,
   environment, and ledger state.
3. `Leios.Ledger.Validation.Dijkstra.decideEB`, using the formal ledger's
   executable EB transition rule. Captured globals and an epoch-interpreter
   callback replace relevant executable-spec defaults; verified wire hashes
   and actual EB body size replace the dummy EB functions.

The foreign executable ledger retains its conformance abstractions, including
the coin-value projection and abstract script operations. The native pass is
therefore part of the acceptance criterion, not an optional fast path.
Plutus's external aggregate validity answer is supplied per transaction only
after full native validation has succeeded. This preserves mixed declared
phase-2 outcomes, including collateral-only transactions, rather than using
the executable foreign instance's one global Plutus Boolean. No captured
acceptance Boolean is trusted.

Dijkstra distinguishes its fee-size encoding from the Leios block-inclusion
wire encoding, which also includes the validity flag. Exact wire lengths and
wire capacity limits are checked before entering Agda. Reference sizes inside
the formal transition use the translated ledger size measure. Transaction-body
identities must be distinct so the verified wire-hash lookup is unambiguous.

`Valid` requires both passes to accept. A native or formal rejection produces
`Invalid` and a nonzero exit status. Malformed CBOR, missing data/history,
unsupported translation, and revision mismatches are input errors and also
exit nonzero; none become `Valid`.

## 4. Verify a complete node trace with ledger-backed answers

Save the actual run's indexed party/stake distribution and voting committee:

```json
{
  "sutIndex": 2,
  "stakes": [1000000000, 1000000000, 1000000000],
  "headerPeriod": 1,
  "votePeriod": 4,
  "diffusionPeriod": 7,
  "rbBodyCapacity": 90112,
  "committeeSeats": [0, 1, 2]
}
```

These numbers illustrate the format; use the actual indexed parties, stakes,
SUT, and keyed committee seats for the capture. Timing and capacity are checked
against captured on-chain protocol parameters. Periods must be exactly
representable by this slot-based protocol model. A run with changing parameters
must be checked in consistently parameterised segments.

```sh
nix run .#linear-leios-ledger-replay -- verify \
  --protocol-config protocol.json \
  --node-log node.log \
  eb-123.json eb-127.json
```

Supply captures for every acquired, selected announced EB/context that the
protocol needs to validate, including invalid candidates that were not voted
on. `verify` computes the ledger verdicts itself and supplies the resulting
context-keyed table to the connected protocol backend. This matters for
obligations as well as observed votes: an invalid candidate permits abstention,
while a valid candidate can require voting by the deadline.

Full mode uses `BlockTxsAcquired` to submit validation input and
`Consensus.LeiosKernel.EbValidated` as explicit successful-completion evidence.
It does **not** infer completion from `Voted`. A completion claim is checked
against the computed ledger result, and a vote requires a completion observation
for its native context. Enable both namespaces, as well as detailed ChainDB
selection headers and slot/leadership events, in the node trace configuration.

Each native context is bound to its detailed header ancestry in the log and
then to the verifier's modeled hash sequence, including its empty genesis
block. Missing ancestors, unresolved/malformed votes, or different native
contexts colliding under that abstraction are errors rather than guessed
bindings. The underlying protocol timing model remains slot-granular.
The ledger environment's slot must equal the announcing context's slot,
matching the pinned native voting implementation.

The older file/stream entry points retain their trace-only abstraction; use
this `verify` command to request full ledger-backed answers.

## Checks

The regression suite exercises signed native payments and real Plutus
success/failure (including collateral-only and mixed-outcome EBs) through both engines,
missing witnesses, raw-byte/reference binding, read-only SQLite extraction,
incomplete closures, epoch-history capture, explicit acquisition/completion,
and protocol voting/abstention with computed valid and invalid ledger results.

The native conformance sources are copied at build time from the exact native
ledger revision pinned in `cabal.project.trace-verifier`. Small compatibility
facades/adaptations bind them to the verifier's generated formal ledger types;
the native and formal revisions are recorded and checked in every capture.
