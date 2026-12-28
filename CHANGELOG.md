# Changelog for the leios-prototype

We are using the ouroboros-leios repository to cut releases on preliminary versions of the cardano-node. This is the change log of things in the prototype and may be useful to keep track of what to expect also from deployed nodes on the Leios testnet.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/).
As a minor extension, we may also keep `UNRELEASED` changes on top of it.

## rc-2026w51a - 2026-12-20

Release built from the `cardano-node` [11.3.0 tag](ihttps://github.com/IntersectMBO/cardano-node/releases/tag/11.3.0) and the same three experimental features on top as `rc-2026w51` (egress scheduler, fetch policy, adaptive endorsements).

> [!IMPORTANT]
>
> **Use this instead of `rc-2026w51` on musashi**: The released `11.3` ledger changes Dijkstra rules compared to `rc-2026w51`, so if we ensure the musashi dojo remains compatible with 11.3 and the upcoming 12.0 releases, use this version.
>
> No resync needed, it's a drop-in replacement to `rc-2026w51`.

- Built on the `cardano-node` [11.3.0](https://github.com/IntersectMBO/cardano-node/releases/tag/11.3.0) release, with `cardano-ledger`, `cardano-api` 11.14 and `cardano-cli` 11.9 as released to CHaP
  - The experimental features are merged onto the `ouroboros-consensus` 6.0.0.0, `ouroboros-network` 3.0.0.0 and `cardano-config` 4.0.0.1 releases.
- A legacy-mode transaction may withdraw zero from an account whatever its balance [ledger#6362](https://github.com/IntersectMBO/cardano-ledger/pull/6362)
- A transaction with PlutusV1-V3 scripts that sets starting account balance intervals fails with `StartingAccountBalanceIntervalsNotSupported` [ledger#6382](https://github.com/IntersectMBO/cardano-ledger/pull/6382)
- The governance votes of retired stake pools are removed [ledger#6379](https://github.com/IntersectMBO/cardano-ledger/pull/6379)
- A block and an endorser block hold at most 65535 transactions [ledger#6365](https://github.com/IntersectMBO/cardano-ledger/pull/6365)
- `cardano-cli query leios-committee` shows the `poolId` of each seat [ledger#6378](https://github.com/IntersectMBO/cardano-ledger/pull/6378)
  - Query this node with the `cardano-cli` of this release; the encoding of the result changed.
- `cardano-cli stake-pool bls-registration-certificate` checks the network of the node before it reads a pool's parameters [cli#1525](https://github.com/IntersectMBO/cardano-cli/pull/1525)

## rc-2026w51 - 2026-12-17

Release built from all `main`, `master` and `release-node-11.3` branches with only the three experimental features on top (egress scheduler, fetch policy, adaptive endorsements) experimental Leios features on top.

> [!IMPORTANT]
>
> **Requires respin:** This node cannot read the current `musashi` chain, which holds indefinite-length byte strings that 11.3 rejects [ledger#6326](https://github.com/IntersectMBO/cardano-ledger/pull/6326). Wait for the respin of `musashi` scheduled for 2026-12-18, then delete your local state, including `leios.vol.db` and `leios.imm.db`, and sync from genesis with the new network config from https://book.play.dev.cardano.org/adv-musashi.html (also in [testnet/config](testnet/config)).

- Built on the `cardano-node` 11.3 release branch [node#6805](https://github.com/IntersectMBO/cardano-node/pull/6805)
- The fetch policy fetches certified endorser blocks first, oldest first [#2594](https://github.com/IntersectMBO/ouroboros-consensus/pull/2594), [#2513](https://github.com/IntersectMBO/ouroboros-consensus/pull/2513)
  - It runs on the reworked progress driver [network#5477](https://github.com/IntersectMBO/ouroboros-network/pull/5477)
- A peer may queue at most 1 MB of LeiosFetch requests [#2593](https://github.com/IntersectMBO/ouroboros-consensus/pull/2593)
- LeiosNotify sends the votes that follow in its log in one message [#2596](https://github.com/IntersectMBO/ouroboros-consensus/pull/2596), and forgets a peer's votes sooner [#2590](https://github.com/IntersectMBO/ouroboros-consensus/pull/2590)
- The ledger checks each transaction of an endorser block against the hash and size the block references [ledger#6341](https://github.com/IntersectMBO/cardano-ledger/pull/6341)
- Configurable `TxSubmissionMaxUnacknowledgedTxIds` and `TxSubmissionMaxTxIdsToRequest`, `10` by default, set the tx-submission window with `TxSubmissionLogicV2` [node#6810](https://github.com/IntersectMBO/cardano-node/pull/6810), [#2600](https://github.com/IntersectMBO/ouroboros-consensus/pull/2600)
- Fixed adaptive endorsements tracing as `Leios.AdaptiveEndorsements`, with the `leiosAdaptiveEbCapacityScale` metric [#2569](https://github.com/IntersectMBO/ouroboros-consensus/pull/2569)
- `cardano-cli query pool-state` shows a pool's BLS key as `key` and `registeredIn` [ledger#6366](https://github.com/IntersectMBO/cardano-ledger/pull/6366)
- A mempool monitoring client sees now whether a Dijkstra transaction is phase-2 valid [#2578](https://github.com/IntersectMBO/ouroboros-consensus/pull/2578)

## rc-2026w50 - 2026-12-14

A bit later than expected, and built from the `leios-main-compat` branch of each repository: Main-based build that resembles very closely what `cardano-node` 11.3 will become, but with [ledger#6326](https://github.com/IntersectMBO/cardano-ledger/pull/6326) reverted, so that the node can still read the current `musashi` chain. This release adds the experimental new fetching policy for endorser blocks and migrates the Leios trace namespaces to what 11.3 will have.

> [!NOTE]
>
> No respin. This node syncs the current `musashi` chain from rc-2026w49 nodes. We only tested syncing from genesis.
>
> **Update your trace configuration.** The Leios traces moved out of `Consensus.LeiosKernel` and `Consensus.LeiosPeer` into `Leios.Voting`, `Leios.VoteState`, `LeiosFetch.Client`, `LeiosFetch.Server` and `LeiosDB`. The node logs the old names as `Config namespace error: Illegal namespace Consensus.LeiosKernel` at startup, and their settings no longer apply. [testnet/config](testnet/config/config.json) uses the new names.
>
> We might be respinning soon though. The `musashi` chain holds indefinite-length byte strings, which node versions 11.3 and 12.0 no longer accept, so rc-2026w51 will likely need a respin.

- Endorser block closures are fetched with a new fetch and hedge policy [#2513](https://github.com/IntersectMBO/ouroboros-consensus/pull/2513), [network#5477](https://github.com/IntersectMBO/ouroboros-network/pull/5477)
  - A peer offers a closure only once it holds all of it, and the node turns to another peer when one is too slow.
  - An endorser block that references a transaction above `maxTxSize` is rejected [#2581](https://github.com/IntersectMBO/ouroboros-consensus/pull/2581)
- Block producers certify an endorser block only if they hold its closure and the closure applies, and otherwise forge an ordinary block [#2558](https://github.com/IntersectMBO/ouroboros-consensus/pull/2558)
  - A block whose header turns out invalid is dropped instead of sent to peers that would disconnect.
  - Blocks no longer exceed the ledger's reference script limits through sub-transactions [#2580](https://github.com/IntersectMBO/ouroboros-consensus/pull/2580)
- Reading the mempool no longer waits for transactions being added [#2582](https://github.com/IntersectMBO/ouroboros-consensus/pull/2582)
- A vote that claims a committee seat that does not exist is rejected as it arrives [#2584](https://github.com/IntersectMBO/ouroboros-consensus/pull/2584)
- `cardano-cli query pool-state`, `pool-params` and `leios-committee` work over node-to-client v24, without the patch of rc-2026w49a [#2572](https://github.com/IntersectMBO/ouroboros-consensus/pull/2572)
- Built against ouroboros-network 3.0 [network#5492](https://github.com/IntersectMBO/ouroboros-network/pull/5492)
  - Tx-submission fetches a transaction again when a peer re-announces it after it left that peer's mempool [network#5490](https://github.com/IntersectMBO/ouroboros-network/pull/5490)
  - Egress scheduling reports how connections rank as `Net.Egress.Standing`, with `egress.standing.*` metrics [network#5473](https://github.com/IntersectMBO/ouroboros-network/pull/5473)
- Dijkstra block bodies are validated with the ledger's fixed checks, and Dijkstra transactions can fail with `OutsideForecast` [ledger#6336](https://github.com/IntersectMBO/cardano-ledger/pull/6336), [ledger#6350](https://github.com/IntersectMBO/cardano-ledger/pull/6350)
- `cardano-cli` balances Dijkstra transactions with sub-transactions, also signed ones against a running node [api#1402](https://github.com/IntersectMBO/cardano-api/pull/1402), [cli#1507](https://github.com/IntersectMBO/cardano-cli/pull/1507)
- Leios traces are split by component and their kinds lose the `Leios` prefix [#2559](https://github.com/IntersectMBO/ouroboros-consensus/pull/2559), [node#6806](https://github.com/IntersectMBO/cardano-node/pull/6806)
  - For example `VoteAcquired` is now `Leios.VoteState.VoteAdded`, and `FetchBodyArrival` is now `LeiosFetch.Client.BlockArrived`.
  - New metrics `cumulativeTxs`, `cumulativeTxBytes`, `cumulativeTxExUnitsMem` and `cumulativeTxExUnitsSteps`.
  - Adaptive endorsements trace nothing for now [#2569](https://github.com/IntersectMBO/ouroboros-consensus/pull/2569)
  - The dashboards and the visualizer in this repository read the new traces. Panels without a source in this node are gone.
- `PreparedForging`, `true` by default, replaces `PreparedForgingLeadSlots` [node#6808](https://github.com/IntersectMBO/cardano-node/pull/6808)
  - New `LeiosAnnouncementAgeLimits` with `Send` and `Receive` in seconds, `300` and `600` by default: the node relays announcements up to `Send` old and disconnects a peer that relays one older than `Receive`.
  - The startup warnings `unrecognised configuration key(s): PreparedForgingLeadSlots` and `Missing EgressBudgetMbps` are harmless.

## rc-2026w49a - 2026-12-04

A small patch release on top of w49 that patches the Node-to-Client v23 API to support the new queries.

> [!NOTE]
>
> No state wipe and no respin: chain, database and wire formats are unchanged from w49.

- `cardano-cli query pool-state`, `pool-params` and `leios-committee`, and `stake-pool bls-registration-certificate` reading a pool's parameters from a node, no longer fail with `Unsupported feature for the node-to-client protocol version` [consensus@9a86feebb6](https://github.com/IntersectMBO/ouroboros-consensus/commit/9a86feebb6e95625f5f0acf8d60a82a989ead3a4)

### Known issues

- `cardano-cli stake-pool bls-registration-certificate` with `--current-params` prints `Old BLS key: none (first registration)` for a pool that already has a BLS key; the certificate it writes is correct.

## rc-2026w49 - 2026-12-03

Contains all production-grade features, while some of the Leios/Dijkstra work in still in-review. Built from the `leios-main` branch of each repository. It no longer carries the prototype's wire and certificate formats, so it requires a respin.

> [!IMPORTANT]
>
> **Requires respin:** This node can neither talk to rc-2026w48 or prototype nodes nor read their chain. Wait for the respin of `musashi` on 2026-12-04, then delete your local state, including `leios.vol.db` and `leios.imm.db`, and sync from genesis with the new network config from https://book.play.dev.cardano.org/adv-musashi.html (also in [testnet/config](testnet/config)).

- LeiosFetch requests an endorser block's transactions with a sparse bitmap [consensus#2541](https://github.com/IntersectMBO/ouroboros-consensus/pull/2541)
- Node-to-client ChainSync sends a certifying block with its endorser block's transactions [consensus#2566](https://github.com/IntersectMBO/ouroboros-consensus/pull/2566)
- The LeiosNotify server no longer keeps every finished reply until shutdown [consensus#2505](https://github.com/IntersectMBO/ouroboros-consensus/pull/2505)
- Egress scheduling across peers credits the bytes the chain freshly announces, including endorser block closures [network#5473](https://github.com/IntersectMBO/ouroboros-network/pull/5473), [consensus#2565](https://github.com/IntersectMBO/ouroboros-consensus/pull/2565)
- Tx-submission bounds what a peer advertises but never delivers [network#5458](https://github.com/IntersectMBO/ouroboros-network/pull/5458)
- BLS keys and proofs of possession are encoded uncompressed [ledger#6290](https://github.com/IntersectMBO/cardano-ledger/pull/6290)
- A pool's proof of possession is checked when its BLS key is registered and not kept in the ledger state [ledger#6226](https://github.com/IntersectMBO/cardano-ledger/pull/6226)
- `cardano-cli` queries `leios-committee` and `pool-state`, and `stake-pool bls-registration-certificate` takes a pool's parameters from a node [cli#1478](https://github.com/IntersectMBO/cardano-cli/pull/1478), [cli#1490](https://github.com/IntersectMBO/cardano-cli/pull/1490)
- `cardano-cli node key-gen-BLS` writes to stdout [cli#1514](https://github.com/IntersectMBO/cardano-cli/pull/1514)
- The node no longer exits with an error from the ledger metrics tracer on shutdown [node#6782](https://github.com/IntersectMBO/cardano-node/pull/6782)
- A pool's new parameters, including a new BLS key, take effect one epoch boundary later, after the stake snapshot, so delegators get an epoch to react [ledger#6310](https://github.com/IntersectMBO/cardano-ledger/pull/6310)
- Plutus 1.73, with the full PlutusV4 cost model of 369 parameters in the Dijkstra genesis [api#1433](https://github.com/IntersectMBO/cardano-api/pull/1433), [ledger@fa5547e6f3](https://github.com/IntersectMBO/cardano-ledger/commit/fa5547e6f32509839e725f82f8b4e7edd0d1be63)
- `tx-firehose` and `mempool-monitor` are built from `leios-main` too

### Known issues

- `cardano-cli query pool-state`, `pool-params` and `leios-committee` fail with `Unsupported feature for the node-to-client protocol version`, because the node does not offer the node-to-client version these queries need; use `query ledger-state` instead.

### Configuration compared to the prototype

- New `PreparedForgingLeadSlots`: how many slots ahead to prepare a block, `1` by default, `0` turns it off. Producers of full endorser blocks may want more.
- `LeiosDbConfig` is ignored: the LeiosDB is always SQLite, as `leios.vol.db` and `leios.imm.db` in the database directory.
- `LeiosMinOfferLead` is ignored: this node has no such limit.
- `EgressBudgetMbps` and `EgressPollInterval` work as on the prototype: `250` by default, `0` turns scheduling off.
- `LeiosAdaptiveEndorsements` works as on the prototype, disabled by default, can be enabled with `Enabled`, `Decrease`, `Increase` and `MinScale`.
- `--shelley-bls-key` takes a file with one text envelope or a JSON array of them. Bulk credentials take the keys as a fourth entry.
- At startup the node warns about `unrecognised configuration key(s)` for the Leios keys. That check does not know them; only `LeiosDbConfig` and `LeiosMinOfferLead` really are ignored.
- The Dijkstra protocol parameter update in `cardano-cli` takes `--ref-inputs-cost-per-multi-asset-byte`, which replaces `--ref-inputs-cost-per-multi-asset-policy`.

### Traces compared to the prototype

All Leios events are structured. Nothing is written to stderr any more, and the prototype's free-form `Msg` events are gone.

- `Consensus.LeiosKernel`
  - Unchanged: `BlockForged`, `BlockAnnounced`, `BlockCertified`, `BlockAcquired`, `BlockTxsAcquired`, `EbValidated`, `Voted`, `NotVoted`, `Certified`, `AdaptiveEb`, `BodyHits`, `Db`, `Db.WriteAbandoned`, and at `Debug` `FetchBodyArrival`, `FetchTxsArrival` and `Db.WriteJobDone`.
  - `Voted` and `Certified` name the slot of the endorser block. `AdaptiveEb` no longer reports the stake that voted.
  - New: `QuorumMissed`, `AggregationFailed` (`Warning`), `Db.WriterQueueFull`, and at `Debug` `VoteAwaitingWindow` and `FetchTimings`, the stages of storing a fetched endorser block.
  - Gone: `BlockStored`, `BlockPointMissing`, `VoteScheduled`, `CertifiedAndAnnounced`, `AnnouncementAccepted`, `FetchDecision`, `FreshBytes`, `DbException`, `Db.Copied`, `Db.Evicted`, `Db.SweepError`, `Db.CopyError`, `Db.FillsRejected`.
- `Consensus.LeiosPeer` replaces the prototype's `Msg`, `Announcement` and `DbException` with events that name the peer
  - `BlockServed` and `BlockTxsServed` with their sizes, `VoteTooLate`.
  - `InvalidRequest` and `DbFailure` at `Warning`.
  - At `Debug`: `BlockRequested`, `BlockTxsRequested` and `VoteAcquired`, which was under `Consensus.LeiosKernel` and now adds the vote's `weight` and the `tally` for its announcement.
- `Forge.Loop` adds `ForgePrepared`, `ForgePreparedPartial` and `ForgeUnprepared`, saying whether a block was prepared in time.
- `Leios.Voting` traces the voter itself: `EbValidating`, `EbValidated` with how long the validation took, `EbTxApplying` at `Debug`, and `Voted`.
- `LeiosNotify.Remote` is unchanged and `LeiosFetch.Remote` renders a transactions request's bitmap as sparse bitmap chunks. Vote messages dominate the log at `Debug`, so silence them unless needed:
  ```json
  "LeiosNotify.Remote.Receive.Votes": { "severity": "Silence" },
  "LeiosNotify.Remote.Send.Votes": { "severity": "Silence" }
  ```
- A fetched block's trace no longer lists its transaction ids [cardano-node](https://github.com/IntersectMBO/cardano-node/tree/ch1bo/trace-no-block-txids)
- Metrics keep the prototype's names: `leiosFetch{Body,Txs}{Good,Extra,Evicted,Invalid}Bytes` and `leiosDb{Volatile,Immutable,Copied,Evicted}Ebs`, `leiosDbWalBytes`, `leiosDbWritesAbandoned`. Gone: `leiosFreshBytes`, `leiosDbCopyErrors`, `leiosDbSweepErrors`, `leiosDbFillsRejected`.

### PR list 

Built from these pull requests on top of each repository's `main` (or `master`):

- `ouroboros-consensus` [leios-main](https://github.com/IntersectMBO/ouroboros-consensus/tree/leios-main)
  - The Leios stack: [#2529](https://github.com/IntersectMBO/ouroboros-consensus/pull/2529), [#2402](https://github.com/IntersectMBO/ouroboros-consensus/pull/2402), [#2535](https://github.com/IntersectMBO/ouroboros-consensus/pull/2535), [#2557](https://github.com/IntersectMBO/ouroboros-consensus/pull/2557), [#2558](https://github.com/IntersectMBO/ouroboros-consensus/pull/2558), [#2559](https://github.com/IntersectMBO/ouroboros-consensus/pull/2559), [#2569](https://github.com/IntersectMBO/ouroboros-consensus/pull/2569)
  - [#2541](https://github.com/IntersectMBO/ouroboros-consensus/pull/2541), [#2505](https://github.com/IntersectMBO/ouroboros-consensus/pull/2505), [#2499](https://github.com/IntersectMBO/ouroboros-consensus/pull/2499), [#2566](https://github.com/IntersectMBO/ouroboros-consensus/pull/2566), [#2565](https://github.com/IntersectMBO/ouroboros-consensus/pull/2565)
- `ouroboros-network` [leios-main](https://github.com/IntersectMBO/ouroboros-network/tree/leios-main): [#5473](https://github.com/IntersectMBO/ouroboros-network/pull/5473), [#5458](https://github.com/IntersectMBO/ouroboros-network/pull/5458)
- `cardano-ledger` [leios-main](https://github.com/IntersectMBO/cardano-ledger/tree/leios-main): [#6304](https://github.com/IntersectMBO/cardano-ledger/pull/6304), [#6290](https://github.com/IntersectMBO/cardano-ledger/pull/6290), [#6226](https://github.com/IntersectMBO/cardano-ledger/pull/6226), [#6310](https://github.com/IntersectMBO/cardano-ledger/pull/6310), and PlutusV4 genesis cost models of 369 parameters [fa5547e6f3](https://github.com/IntersectMBO/cardano-ledger/commit/fa5547e6f32509839e725f82f8b4e7edd0d1be63)
- `cardano-base` [leios-main](https://github.com/IntersectMBO/cardano-base/tree/leios-main): [#707](https://github.com/IntersectMBO/cardano-base/pull/707)
- `cardano-keys` [leios-main](https://github.com/IntersectMBO/cardano-keys/tree/leios-main): [#14](https://github.com/IntersectMBO/cardano-keys/pull/14)
- `cardano-api` [leios-main](https://github.com/IntersectMBO/cardano-api/tree/leios-main): [#1383](https://github.com/IntersectMBO/cardano-api/pull/1383), [#1433](https://github.com/IntersectMBO/cardano-api/pull/1433)
- `cardano-cli` [leios-main](https://github.com/IntersectMBO/cardano-cli/tree/leios-main): [#1478](https://github.com/IntersectMBO/cardano-cli/pull/1478), [#1490](https://github.com/IntersectMBO/cardano-cli/pull/1490), [#1514](https://github.com/IntersectMBO/cardano-cli/pull/1514)
- `cardano-node` [leios-main](https://github.com/IntersectMBO/cardano-node/tree/leios-main): [#6785](https://github.com/IntersectMBO/cardano-node/pull/6785), [#6782](https://github.com/IntersectMBO/cardano-node/pull/6782), and several configuration and tracing commits

## rc-2026w48 - 2026-11-29

First node built from `main`, with the Leios work in review there, instead of `leios-prototype`. In fact, it is built in a compatible way from the namesake `leios-main-compat` branch. This is only temporary to have these nodes join the Musashi Dojo next to prototype nodes, before a proper respin with more rigorous checks.

> [!IMPORTANT]
>
> **Resync from genesis.** The ledger and the LeiosDB changed. Remove the database directory before starting this version.
>
> Prototype nodes of rc-2026w47 and this node can talk to each other. We saw several peers use other builds that may negotiate the same `NodeToNodeV_16` and still fail to decode each other's Leios messages, which ends their connection.

- Built from the Leios stack in review on `ouroboros-consensus` main ([#2515](https://github.com/IntersectMBO/ouroboros-consensus/pull/2515), [#2523](https://github.com/IntersectMBO/ouroboros-consensus/pull/2523), [#2529](https://github.com/IntersectMBO/ouroboros-consensus/pull/2529), [#2557](https://github.com/IntersectMBO/ouroboros-consensus/pull/2557), [#2558](https://github.com/IntersectMBO/ouroboros-consensus/pull/2558)), plus the prototype's wire and certificate formats on [leios-main-compat](https://github.com/IntersectMBO/ouroboros-consensus/tree/leios-main-compat)
- Block producers prepare their block ahead of a slot they lead [#2558](https://github.com/IntersectMBO/ouroboros-consensus/pull/2558)
  - On our 12-node devnet, forging took 37 ms at the median (the prototype takes 5–90 ms), and the devnet sustained 307 tx/s with three slots of lead.
- A block that certifies an endorser block also announces one
- A pool votes with several BLS keys, to keep voting across a key rotation [#2529](https://github.com/IntersectMBO/ouroboros-consensus/pull/2529)
- Egress scheduling across peers, still experimental [network](https://github.com/IntersectMBO/ouroboros-network/tree/karknu/leios.main)
  - Its allowance now counts the closures of fresh endorser blocks, not just their blocks and references [consensus](https://github.com/IntersectMBO/ouroboros-consensus/tree/karknu/leios.main)
- The LeiosTxCache runs its IO-specialised code in the node [#2509](https://github.com/IntersectMBO/ouroboros-consensus/pull/2509)
- Adaptive endorsements, still experimental and off by default [consensus](https://github.com/IntersectMBO/ouroboros-consensus/tree/ch1bo/leios-adaptive-endorsements)
- `cardano-cli` from this release is needed to read this node's protocol state, for example for leadership schedules
- `tx-firehose` and `mempool-monitor` are still built from `leios-prototype`

## rc-2026w47 - 2026-11-20

Hotfix to mitigate vote storms, but also improves reactivity of the fetch loop. Both should lead to lower diffusion times and highe resiliency. Last build that was made from `leios-prototype` branch.

- Less naiive dedup of votes [consensus#2534](https://github.com/IntersectMBO/ouroboros-consensus/pull/2534) and only decompress signatures of relevant votes [consensus#2535](https://github.com/IntersectMBO/ouroboros-consensus/pull/2536)
- Reduce fetch loop interval for higher reactivity [consensus#2531](https://github.com/IntersectMBO/ouroboros-consensus/pull/2531)

> [!NOTE]
>
> No resync, no respin.

## rc-2026w46 - 2026-11-15

Small consensus release: Voters validate large endorser blocks much faster, and a memory leak in the LeiosNotify server is fixed.

- Voters validate an endorser block's transactions at a constant cost per transaction, instead of one that grows with the endorser block [consensus#2498](https://github.com/IntersectMBO/ouroboros-consensus/pull/2498)
  - Fewer votes arrive `tooLate` on large endorser blocks.
- The LeiosNotify server no longer leaks memory through its busy counter [consensus#2500](https://github.com/IntersectMBO/ouroboros-consensus/pull/2500)

> [!NOTE]
>
> No resync, no respin. Nodes of this and the w45 release can talk to each other, and a w45 configuration loads unchanged.

## rc-2026w45 - 2026-11-06

Small release with a few consensus internal changes: Adaptive endorsements react only to missed quorums, block producers stop fetching their own endorser blocks back, and the mempool waits for a committee that can reach a quorum.

- Block producers scale down their endorser blocks only when certifiable announcements miss their quorum [consensus#2480](https://github.com/IntersectMBO/ouroboros-consensus/pull/2480)
  - Each miss scales the capacity by `Decrease`, each quorum reached adds `Increase`, and it never drops below `MinScale`.
  - The w44 keys `GainP`, `Attack`, `Release` and `AliveWindow` are ignored.
  - Still experimental and off by default. Enable it with:
    ```yaml
    LeiosAdaptiveEndorsements:
      Enabled: true
    ```
- A block producer no longer fetches its own endorser block's transactions back from peers [consensus#2477](https://github.com/IntersectMBO/ouroboros-consensus/pull/2477)
- The fetch client writes endorser blocks and their transactions to the LeiosDb before handling the next reply [consensus#2477](https://github.com/IntersectMBO/ouroboros-consensus/pull/2477)
  - Quick test balloon whether we need the book keeping complexity in practice
- The mempool makes room for endorser blocks only once the epoch's committee can reach a quorum [consensus#2481](https://github.com/IntersectMBO/ouroboros-consensus/pull/2481)
- `tx-firehose --pad-bytes N` pads every transaction with about `N` bytes of metadata

> [!NOTE]
>
> No resync, no respin. Nodes of this and the w44 release can talk to each other, and a w44 configuration loads unchanged.

## rc-2026w44 - 2026-10-31

Several experimental network and consensus features: Nodes schedule their egress in tiers, block producers forge smaller endorser blocks while votes fall short, and bulk credentials can carry a BLS key per pool.

> [!IMPORTANT]
>
> **Enable all experimental features.** To make most of this version on the musashi dojo, turn egress scheduler, adaptive endorsements and the V2 transaction submission logic all on. The attached `config.json` sets them:
>
> ```json
> "EgressBudgetMbps": 250,
> "LeiosAdaptiveEndorsements": { "Enabled": true },
> "TxSubmissionLogicVersion": "TxSubmissionLogicV2"
> ```
>
> Otherwise, no resync, no respin. Databases and wire formats are unchanged, so nodes of this and the w43 release can talk to each other. Should this release make any problems, feel free to revert back to w43.

- Nodes schedule their egress across peers [network](https://github.com/IntersectMBO/ouroboros-network/tree/karknu/egress_scheduler.leios)/[consensus](https://github.com/IntersectMBO/ouroboros-consensus/tree/karknu/egress_scheduler.leios)
  - New `EgressBudgetMbps` node configuration sets the budget shared among all peers, defaulting to 250. Set it to `0` to turn scheduling off.
  - New metrics count, per tier, the peers served and how much the order slowed them (`egress.tier.<tier>.slowed.<n>x`), and the bytes sent and read per mini-protocol.
- Inbound transaction submission polls most peers less often [network:egress_scheduler](https://github.com/IntersectMBO/ouroboros-network/tree/karknu/egress_scheduler.leios)
  - Local roots, peers that recently delivered new transactions, and a few inbound peers rotated at random are polled at full speed. Every other peer waits between requests.
  - A peer is asked for up to 10 transaction ids at once, from 6 before.
  - A `MsgReplyTxs` listing a transaction twice is rejected with `ProtocolErrorTxNotRequested`.
  - Fixes the transaction-submission counters no longer being emitted under heavy load.
- Block producers scale down the endorser blocks they forge if recent announcements lose their quorum margin [#2475](https://github.com/IntersectMBO/ouroboros-consensus/pull/2475)
  - The margin is the stake that voted on any recent announcement minus the quorum threshold, so the controller works the same whether 97% or 80% of the stake votes, with no target to pick.
  - Off by default. Enable it with a `LeiosAdaptiveEndorsements` section in the node configuration, shown here with the defaults:
    ```yaml
    LeiosAdaptiveEndorsements:
      Enabled: true
    ```
  - Each sample is traced as `LeiosAdaptiveEb`, with the stake that voted, the stake alive, the margin share and the resulting capacity scale.
- Voters open and close their voting window as the protocol parameters say [consensus:adaptive-endorsements](https://github.com/IntersectMBO/ouroboros-consensus/tree/ch1bo/leios-adaptive-endorsements)
  - The window opens `3 * L_hdr` after the announcing slot and closes after `L_vote`. Before, it opened after 3s and closed 4s later, whatever the parameters.
- `TraceLeiosEbValidated` reports how long validating an endorser block's transactions took, and how many bytes, execution units and reference-script bytes were validated in full [consensus#2443](https://github.com/IntersectMBO/ouroboros-consensus/pull/2443)
- A node no longer serves a certifying block to local clients without its endorser block's transactions [consensus#2454](https://github.com/IntersectMBO/ouroboros-consensus/pull/2454)
  - Where it would have, it now ends the client's connection with `CertRbWithoutEbTxs`.
- Bulk credentials accept a BLS signing key per pool [cardano-node#6749](https://github.com/IntersectMBO/cardano-node/pull/6749)
  - Each entry is `[opcert, vrf, kes]` or `[opcert, vrf, kes, bls]`, where `bls` is one key envelope or an array of them.
- `tx-firehose` can vary its submission rate over time with `--tps-schedule`, e.g. `0:20,3600:250` ramps from 20 to 250 tx/s over an hour
  - `--schedule-start` lets a restarted firehose resume the schedule.

## rc-2026w43 - 2026-10-25

A small consensus-only release: more efficient storing and serving of endorser blocks, block producers forge certifying blocks without reapplying the mempool, and the mempool fills to its byte capacity more consistently. This improved the forge loop timings and generally result in faster release of announcements and smoother data diffusion. 

> [!IMPORTANT]
>
> **Requires resync, not a respin.** The LeiosDb stores endorser blocks in a new layout that a w42 node's databases are not migrated to. Delete the chain database along with `leios.vol.db` and `leios.imm.db`, and sync again. Wire formats are unchanged, so nodes of both versions can talk to each other.

- The LeiosDb stores each endorser block's transactions as one blob [consensus#2449](https://github.com/IntersectMBO/ouroboros-consensus/pull/2449)
  - Serving an endorser block's transactions reads bytes and never decodes.
  - Transactions the node already has from other endorser blocks are copied locally, and only if their bytes hash to the listed transaction. Copies that do not are traced as `FillsRejected` and fetched instead.
- Forging no longer reapplies the whole mempool [consensus#2449](https://github.com/IntersectMBO/ouroboros-consensus/pull/2449)
  - The mempool keeps a second view of its transactions with the announced endorser block's closure applied, so a block certifying it is forged from that view in milliseconds, which took up to 0.9s before.
  - Adopting such a block makes that view the mempool's state instead of revalidating every transaction (`SwitchedToCertifyingView` trace).
  - A block without a certificate is forged from the mempool's state as is, as long as no transaction's validity interval or the epoch ends before its slot.
- The mempool no longer limits admission by the transactions' validation time
- Fixes a `V2LSM` node segfaulting when reading more than 65,536 UTxO keys at once [consensus#2449](https://github.com/IntersectMBO/ouroboros-consensus/pull/2449)
  - This can only be hit on really high Leios configurations, e.g. syncing a mempool with 10 MB worth of transactions
  - `V2InMemory` nodes, were not affected.
- Fixes the transaction cache holding on to one batch of transactions longer than needed [consensus#2436](https://github.com/IntersectMBO/ouroboros-consensus/pull/2436)
  - A batch can be a whole endorser block's transactions. The retention was bounded, not a leak.

## rc-2026w42 - 2026-10-16

Ships all the good things that happened since `11.2` on ledger, api and cli `master` branches. Consensus-wise it fixes how endorser blocks carry a transaction's script validity and an endorser block can no longer be certified across an epoch boundary, and the CLI gains a query for the Leios committee.

> [!IMPORTANT]
>
> **Requires respin.** Endorser blocks reference and carry their transactions in a new encoding, so a w42 node can neither exchange endorser blocks with an earlier one nor read its chain. Delete the chain database along with `leios.vol.db` and `leios.imm.db`, and sync the respun network from genesis. As w41 was not yet used on a public testnet, see below for more changes that are coming with this.

> [!IMPORTANT]
>
> **Certification is one slot earlier.** A block producer now certifies an endorser block as soon as the announcement, voting and diffusion periods have elapsed (14 slots on the default parameters), where earlier releases waited one slot more. This matches CIP-164 and the header check of the upstream node, so prototype and production-grade nodes agree on when a block may certify.

- Fixes a transaction whose Plutus script fails spending the script's outputs once its endorser block is certified [consensus#2410](https://github.com/IntersectMBO/ouroboros-consensus/pull/2410)
  - Change the `LeiosFetch` network message format to use the ledger's block encoding of a transaction, which always carries the `is_valid` flag.
  - A node remembers which protocol version it validated a transaction under, and validates it again before voting under another.

- An endorser block can no longer be certified across an epoch boundary [consensus#2415](https://github.com/IntersectMBO/ouroboros-consensus/pull/2415)
  - A header that does is rejected with `LeiosCertWithoutAnnouncement`.
  - A block producer does not certify an endorser block announced in the previous epoch.

- `LeiosFetch` messages follow [consensus#2416](https://github.com/IntersectMBO/ouroboros-consensus/pull/2416), as proposed for upstream
  - `MsgLeiosBlockTxs` carries only the transactions, no longer echoing the request's point and bitmaps.
  - Each transaction is CBOR-in-CBOR, `#6.24(bytes .cbor block_transaction)`, where it was a plain byte string.
  - The [cardano-blueprint](https://cardano-scaling.github.io/cardano-blueprint/network/node-to-node/leios-fetch/index.html?leios=on) specifies the new message and the transactions' block encoding.

- The ledger is on cardano-ledger `master` at [07d904eb](https://github.com/IntersectMBO/cardano-ledger/commit/07d904eb2c1e3fb6ea4d1787012b0786ceffaa2e)
  - Sub-transactions are validated as upstream again, undoing the revert from w38a. Their Plutus scripts are evaluated along with those of the enclosing transaction, and their execution units count towards the transaction and block limits and the minimum fee.
  - Re-registering a pool with the BLS key it already has keeps the epoch that key was registered in, so the key expires as if it had not been re-registered.
  - A transaction's treasury value and reference script size are checked even when it is phase-2 invalid.
  - A VRF key shared by two pools stays taken while either still uses it, so a third pool can no longer register it once one of them moves to another key.
  - A transaction body listing the same required top-level guard twice no longer decodes.

- `cardano-cli` and `cardano-api` are on their `master` branches at [3aecd3d3](https://github.com/IntersectMBO/cardano-cli/commit/3aecd3d3e5ca06f5f52bd7ac0c68b50cb990324b) and [aa8f2ec1](https://github.com/IntersectMBO/cardano-api/commit/aa8f2ec1adaf74cc9d44c49bfc4fc6547b857a05)
  - New `cardano-cli dijkstra sub-transaction` commands build, sign and identify sub-transactions, and `dijkstra transaction build-raw --signed-sub-tx-file` embeds them.
  - Dijkstra transactions can use Plutus V4 scripts, and sub-transactions can require top-level guards.

- New `cardano-cli query leios-committee` shows the Leios voting committees of the current and the next epoch
  - `query stake-snapshot` no longer reports the committee.

- `cardano-cli query pool-state` reports each pool's state as the ledger keeps it
  - The epoch a pool's BLS key was registered in is now the real one.
  - The output is now one object per pool, with its future parameters and retirement epoch as fields.

> [!TIP]
>
> See the [cardano-blueprint](https://cardano-scaling.github.io/cardano-blueprint/network/node-to-node/leios-fetch/index.html?leios=on) for the latest network mini-protocols and certificate verification rules. Make sure to flip **Leios changes: on**.

## rc-2026w41 - 2026-10-11

A release candidate that moves the prototype onto the latest cardano-node 11.2. This includes upstreaming of several prototype components already. On top come hardened endorser block diffusion, a higher endorser block ceiling and Leios mini-protocols that shut down gracefully.

> [!IMPORTANT]
>
> **Requires respin.** Header, block and Leios mini-protocol wire formats all changed, so a w41 node can neither talk to an earlier one nor read its chain. Delete the chain database along with `leios.vol.db` and `leios.imm.db`, and sync the respun network from genesis with its new configuration:
>
> - The Dijkstra genesis needs eight new keys: `perasMinCandidateBlockAge`, `perasHealingFactor`, `perasCertBoost`, `perasTargetCommitteeSize`, `perasBootstrapRound`, `perasQuorumThresholdSafetyMargin`, `refInputsCostPerMultiAssetPolicy` and `refInputsCostPerDatumByte`. The node does not start on a genesis without them.
> - The node configuration needs `LeiosMinOfferLead` for "low k" networks or no endorser block is ever relayed and nothing gets certified (see below).
>
> Was not used on a public testnet as `w42` superseded before a respin happened.

- Dijkstra runs on upstream `Praos2` [consensus#2400](https://github.com/IntersectMBO/ouroboros-consensus/pull/2400)
  - Eras before Dijkstra use the unchanged Praos header codecs again; the Leios fields only start with Dijkstra [consensus#2282](https://github.com/IntersectMBO/ouroboros-consensus/pull/2282).
  - Invalid Leios headers are rejected with upstream's `LeiosEbTooBig`, `LeiosCertWithoutAnnouncement` and `LeiosCertTooYoung`.
  - The LeiosDb now lives in upstream's `Storage.LeiosDB` modules, keeping the prototype's schema, file names and configuration.
- Fixes a node whose chain was still in Conway rejecting every Dijkstra header that announced an endorser block with `LeiosEbTooBig`, and disconnecting honest peers with `ExnInvalidLeiosAnnouncement` [consensus#2400](https://github.com/IntersectMBO/ouroboros-consensus/pull/2400)
- Endorser block diffusion follows the rules of the design [consensus#2282](https://github.com/IntersectMBO/ouroboros-consensus/pull/2282), [ledger#6064](https://github.com/IntersectMBO/cardano-ledger/pull/6064)
  - A node fetches an endorser block only for an election it saw or a certificate it verified. A peer's offer only says who can serve it.
  - A peer offering an endorser block it never announced, offering one twice, or offering one older than our immutable tip loses the connection with `ExnLeiosInvalidOffer`.
  - An announcement giving the wrong size for its endorser block is neither relayed nor voted for.
  - A certificate is checked as soon as its block arrives, against the committee forecast from the block before it.
  - The LeiosFetch server disconnects a request it cannot answer, or one asking for more than an honest client would, instead of replying with what it found.
- New node configuration `LeiosMinOfferLead`: how many slots younger than the node's immutable tip an endorser block must be for the node to relay it [consensus#2282](https://github.com/IntersectMBO/ouroboros-consensus/pull/2282)
  - The default of 3600 slots suits mainnet but suppresses every offer on a network whose immutable tip trails the selection by less, so test networks set their own. For devnets we used 30.
- The endorser block ceiling rises from 512 KiB to 600 kB [consensus#2392](https://github.com/IntersectMBO/ouroboros-consensus/pull/2392)
  - A node refuses to run with `maxEndorserBlockReferencesSize` above it, failing with `maxEndorserBlockReferencesSize (…) exceeds the LeiosFetch message limit (600000)`.
- LeiosNotify gained `MsgQuit` and `MsgCanceled`, so demoting a peer from hot to warm no longer drops the connection for lack of Leios traffic [consensus#2344](https://github.com/IntersectMBO/ouroboros-consensus/pull/2344)
  - The messages of both Leios mini-protocols are renumbered from zero [consensus#2363](https://github.com/IntersectMBO/ouroboros-consensus/pull/2363).

> [!TIP]
>
> The latest network mini-protocols of this version are documented on this branch of the [cardano-blueprint](https://cardano-scaling.github.io/cardano-blueprint/pr-preview/pr-67/network/node-to-node/leios-notify/index.html?leios=on).

From the upstream releases, the changes noticeable on a Leios network:

- `cardano-cli` no longer byte-reverses the IPv4 address of a pool relay, neither in the registration certificate nor in `query pool-state` [cli#1451](https://github.com/IntersectMBO/cardano-cli/pull/1451)
- A node only accepts node-to-client connections from `NodeToClientV_23` onwards. Tools built against an older node stack fail to connect, so use the `cardano-cli` from this release.
- A ledger snapshot delay or rate limit at least as long as the snapshot interval is reported at startup as an `ImplausibleSnapshotPolicy` warning. Short slots make this likely on a testnet whose snapshot settings came from mainnet.
- `db-truncater --leios` truncates `leios.vol.db` and `leios.imm.db` along with the ImmutableDB.
- `slotsMissed_int` no longer counts the slots that pass while forging is disabled.

Integrated with [ledger#6166](https://github.com/IntersectMBO/cardano-ledger/pull/6166), [network#5449](https://github.com/IntersectMBO/ouroboros-network/pull/5449), [consensus#2400](https://github.com/IntersectMBO/ouroboros-consensus/pull/2400), [api#1375](https://github.com/IntersectMBO/cardano-api/pull/1375), [cli#1459](https://github.com/IntersectMBO/cardano-cli/pull/1459) and [node#6733](https://github.com/IntersectMBO/cardano-node/pull/6733).

## prototype-2026w40a - 2026-10-06

Purely internal change that (memory) bounds the voting state.

- Bound the vote state to the most recent 128 points - [ouroboros-consensus#2367](https://github.com/IntersectMBO/ouroboros-consensus/pull/2367)

Users should see improvements in memory retention.

## prototype-2026w40 - 2026-10-04

A small release with internal changes. The node stores endorser block
transactions a new way so that keeping up with the chain costs it less, and the
Leios decoders now reject malformed data from a peer instead of trusting it. No
ledger change, and no change to any network protocol.

> [!IMPORTANT]
>
> **Requires a state wipe.** The LeiosDb schema changed and there is no migration, so a node started on an existing database exits at once with
>
> ```
> cardano-node: ErrorError: "no such table: ebTxBytes"
> ```
>
> Delete the chain database along with `leios.vol.db` and `leios.imm.db`, then re-sync from genesis or sideload from the IOG relays.
>
> Deleting only the two `leios.*.db` files is not enough: a chain that already holds certified blocks then fails to resolve their closures, the same way it did in w38.

> [!NOTE]
>
> No respin. Wire formats and header codecs are unchanged, so w39 and w40 nodes still talk to each other.

- Endorser block transactions are stored per endorser block instead of by transaction hash [consensus#2334](https://github.com/IntersectMBO/ouroboros-consensus/pull/2334)
  - Storing an endorser block is now a sequential write and discarding one is a single delete, so the database keeps pace with chain selection more easily.
  - A transaction that several endorser blocks reference is stored once for each of them. That costs disk space in exchange for the cheaper writes.
  - A transaction the node already holds is reused when a later endorser block references it, rather than being downloaded a second time.
  - A peer that disconnects while the endorser block it sent is still being written can no longer leave that block stranded, neither held nor fetchable.
- A peer can no longer make the node allocate memory on a claim the node has not checked [consensus#2358](https://github.com/IntersectMBO/ouroboros-consensus/pull/2358)
  - Closes LEI-004, LEI-005 and LEI-009 from the Anastasia Labs audit.
  - Transaction and endorser block hashes are fixed at 32 bytes, so a peer sending any other length is rejected rather than stored.
  - Every count a peer declares is now checked before the node allocates for it.
  - A reply whose transaction count disagrees with what was asked for is rejected, as are requests with empty, out-of-range or repeated indices.
- A peer that encodes a transaction request with a definite CBOR length is no longer refused; both encodings are accepted [consensus#2358](https://github.com/IntersectMBO/ouroboros-consensus/pull/2358)
- A database written by an older build that holds a malformed hash, or more transactions for an endorser block than can be served, now fails with a `LeiosDbException` naming the problem instead of being read past [consensus#2358](https://github.com/IntersectMBO/ouroboros-consensus/pull/2358)
- A Praos header announcing an endorser block whose hash is not 32 bytes no longer decodes. No honest node produces one, so this only matters if a malicious block producer is on the network.

## prototype-2026w39 - 2026-09-25

> [!NOTE]
>
> No state wipe and no respin: schema and wire formats are unchanged from the previous version.

This weeks release fixes some contention bugs introduced in w38 and improves Mempool performance by enabling lock-free reads
- Reduce WAL footprint [ouroboros-consensus#2332](https://github.com/IntersectMBO/ouroboros-consensus/pull/2332)
- Fix LeiosDB contention in block application [ouroboros-consensus#2315](https://github.com/IntersectMBO/ouroboros-consensus/pull/2315)
- Lock-free Mempool reads [ouroboros-consensus#2308](https://github.com/IntersectMBO/ouroboros-consensus/pull/2308)
- Close the LeiosDb handle, and stop the copier taking the caller down with it [ouroboros-consensus#2314](https://github.com/IntersectMBO/ouroboros-consensus/pull/2314)

## prototype-2026w38a - 2026-09-22

A patch release on w38: reverts a ledger incompatibility, and stops unbounded memory growth when syncing a node.

> [!NOTE]
>
> No state wipe and no respin: schema and wire formats are unchanged from w38. A w38 database is picked up as it is, and a node w38 had stranded carries on.

- Fixes ledger validation for `musashi` which errored with `ValidationTagMismatch Phase2Valid (FailedUnexpectedly (PlutusFailure))`.
  - The integrated ledger had begun evaluating sub-transaction Plutus scripts and charging their execution units, for every protocol version ([ledger@309978c4](https://github.com/IntersectMBO/cardano-ledger/commit/309978c46b)). Reverted here; it needs to be gated by a hard fork or respin before it can come back.

- Fixes memory usage when syncing [consensus@fdd31732](https://github.com/IntersectMBO/ouroboros-consensus/commit/fdd31732d)
  - Making a block immutable awaited the LeiosDb writer queue once per certified block, so copying lagged chain selection without bound and the LedgerDB held a ledger state per block not yet immutable. 
  - Endorser blocks are pinned one batch per copying pass now.
  - The copier keeps up as a result, so `leios.vol.db` no longer grows for the whole sync.

- Fixes the LeiosDb copier erroring with `UNIQUE constraint failed: ebs.ebSlot, ebs.ebHashBytes` after an unclean shutdown [consensus@fdd31732](https://github.com/IntersectMBO/ouroboros-consensus/commit/fdd31732d)
  - The copy is idempotent now, so a database already wedged repairs itself on the first pass after the upgrade.

## prototype-2026w38 - 2026-09-20

> [!CAUTION]
>
> :warning: This release brought in ledger changes that turned out to be incompatible with the musashi dojo network at time of release. Use **prototype-2026w38a** instead :warning:

Continues the LeiosDb work from w35 with a proper single-writer redesign, sizes the mempool from the protocol parameters, and lets a producer vote with more than one BLS key at once.

> [!IMPORTANT]
>
> **Requires a state wipe:** the LeiosDb is now two partitions under new names, so the old `leios.db` is not picked up and a chain that already holds certified blocks dies on the missing closures (`resolveAndApplyLeiosClosure: failed to resolve closure LeiosClosureMissing`). Delete the chain database along with the old `leios.db` and re-sync from genesis, or sideload from the IOG relays.

> [!NOTE]
>
> No serialization or wire-format change, so this is not a network respin — only the local state has to go.

- LeiosDb improvements: separate volatile and immutable partitions [consensus#2261](https://github.com/IntersectMBO/ouroboros-consensus/pull/2261) and all writes are done on a single connection [consensus#2298](https://github.com/IntersectMBO/ouroboros-consensus/pull/2298)
  - `LeiosDbConfig` with `Backend: SQLite` no longer takes any paths: each partition now follows the node's own database path the way the VolatileDB and ImmutableDB do, so a `Filepath`/`VolatileFilepath`/`ImmutableFilepath` key is ignored if given.
    - `leios.vol.db` lands next to `volatile/`, `leios.imm.db` next to `immutable/`.
    - With a single `--database-path` both sit in that directory. With `--immutable-database-path` and `--volatile-database-path` they follow their own volume, so the partition that only grows stays off the performant one.
  - `volatileEbs`/`immutableEbs`/`walBytes` are exposed as node metrics.
  - Removes the writer-lock contention that could previously stall or even kill the node under load.

- The mempool is now sized from the protocol parameters, including the endorser block limits [consensus#2280](https://github.com/IntersectMBO/ouroboros-consensus/pull/2280)
  - Any `MempoolCapacityBytesOverride` in the configuration file can be dropped; it was only needed to stop the mempool bounding endorser block fill.

- A producer can vote with more than one BLS key at once
  - `--shelley-bls-key` now also accepts a file holding a JSON array of key envelopes, in addition to a single one; the node casts one vote per committee seat any of the keys holds.
  - Lets a rotation pair keep a pool voting across the epoch boundary where its key was rotated — only the currently-registered key matches a seat, so the old key alone would go dark there. Further lets a bundle of many pools' keys vote for every seat they collectively hold, useful for load-testing with many synthetic committee members.

## prototype-2026w36 - 2026-09-06

Adds Leios protocol parameters, selects the Leios committee at the epoch boundary, with voting keys that expire and need to be rotated (like KES keys). Plus, a forge loop that no longer blocks unboundedly on the mempool, and a corrected BLS proof of possession.

> [!IMPORTANT]
>
> **Requires respin:** Delete your local state and re-sync from genesis or sideload from the IOG relays, using the `musashi` network config from https://book.play.dev.cardano.org/adv-musashi.html. The respin is expected to happen in 1-2 days.

- **BREAKING** Committee is selected on epoch boundary and BLS keys do expire and need to be rotated (like KES keys) [ledger#6047](https://github.com/IntersectMBO/cardano-ledger/pull/6047), [ledger#6052](https://github.com/IntersectMBO/cardano-ledger/pull/6052), [consensus#2269](https://github.com/IntersectMBO/ouroboros-consensus/pull/2269)
  - A key is honoured for `ceil(maxKESEvolutions × slotsPerKESPeriod / epochLength) + 2` epochs after it was registered, so voting-key rotation rides along with the KES rotation pools already run.
  - A lapsed key does not free the seat: the pool keeps its committee weight, cannot vote with it, and the seat is not reallocated.
  - This will also lower resource usage as the committee was derived for each vote validation in previous prototypes.

- **BREAKING** Committee size, quorum threshold, endorser block limits and the certification gap are read from the protocol parameters [consensus#2269](https://github.com/IntersectMBO/ouroboros-consensus/pull/2269), so governance can change them without a node release.
  - Also fixes a node crash when resolving an endorser block's closure on a chain that contains a pool registration.

- **BREAKING** The BLS proof of possession now uses the domain separation tag [draft-irtf-cfrg-bls-signature-06](https://datatracker.ietf.org/doc/draft-irtf-cfrg-bls-signature/) prescribes, so proofs from earlier releases no longer verify and registration needs the `cardano-cli` from this one. A key that fails to verify is not rejected: the pool stays seated but cannot vote, with no error to say so.

- **BREAKING** Rebased onto a recent cardano-ledger [consensus#2268](https://github.com/IntersectMBO/ouroboros-consensus/pull/2268). This brings several Dijkstra block structure changes independent of Leios.

> [!TIP]
>
> The CDDL of the currently integrated ledger can be found here: [dijsktra.cddl](https://github.com/IntersectMBO/cardano-ledger/blob/1587f21a7d1306dc590c2749a5c66232ef66aad0/eras/dijkstra/impl/cddl/data/dijkstra.cddl)

- The committee and the registered keys are visible from the CLI:
  - **First draft and likely changes again**
  - `query pool-state` reports a pool's BLS key with its registration epoch.
  - `query stake-snapshot` reports `leiosCommittee`: every seat with its pool, weight, registered key and the epoch it was registered in, and whether it is voting. A seat with a key and `"voting": false` has expired.

- Block production no longer slows as the mempool fills [consensus#2217](https://github.com/IntersectMBO/ouroboros-consensus/pull/2217)
  - Mempool snapshot re-computation is time-capped instead of growing with occupancy.
  - Use the `MempoolTimeoutCapacity` as a proxy configuration -> a 10th of that value is the allowed time to re-apply the mempool snapshot.

- Vote telemetry [consensus#2271](https://github.com/IntersectMBO/ouroboros-consensus/pull/2271)
  - `LeiosVoteAcquired` carries the running `tally` and the `threshold`, which shows how close a point came even when it never certifies.
  - The `LeiosPeer.Msg` per-vote peer trace is gone; it rendered every vote's signature bytes and dominated the log on a network with many voters. Use the `SendRecv` traces for individual message debugging.

## prototype-2026w35 - 2026-08-30

Completes the Leios protocol pipeline with faster and more robust EB diffusion, transactions validated before an EB is voted for, and a Leios database that no longer stalls the node. Syncing should also get stuck far less. Plus tooling to see whose load a mempool is holding.

> [!IMPORTANT]
>
> **Requires a state wipe:** the LeiosDb schema changed with no migration, so an existing `leios.db` is not readable by this version. Delete your local state and re-sync from genesis, or sideload from the IOG relays.

> [!NOTE]
>
> No serialization or wire-format change, so this is not a network respin — w34 peers stay interoperable and only the local database has to go.

- A syncing node no longer disconnects every peer that announces an EB it cannot date [consensus#2252](https://github.com/IntersectMBO/ouroboros-consensus/pull/2252), should fix [#998](https://github.com/input-output-hk/ouroboros-leios/issues/998)
  - A node far behind the tip cannot place the current slot on a wall clock, and that counted against the peer, so ChainSync ran out of peers and the chain froze until a restart. Now ignored instead, and dated against the volatile tip so nearly all announcements stay usable.
  - `TraceLeiosAnnouncementPastHorizon` reports the few that do not.

- EB transactions are validated before a vote is cast for it [consensus#2235](https://github.com/IntersectMBO/ouroboros-consensus/pull/2235), closes [#1016](https://github.com/input-output-hk/ouroboros-leios/issues/1016)
  - `TraceLeiosEbValidated` and `TraceLeiosVoteScheduled` report what it costs and how much of the window is left. Worth watching: validation is inline in the voting loop, so it eats into `L_vote`.
  - The `L_hdr` / `L_vote` gates are now wall-clock offsets from the announcing slot rather than slot counts.

- EBs are fetched more aggressively and prioritized by their certification window [consensus#2237](https://github.com/IntersectMBO/ouroboros-consensus/pull/2237), backed by a new in-memory `TxCache` [consensus#2188](https://github.com/IntersectMBO/ouroboros-consensus/pull/2188)
  - For dashboards: new `TraceLeiosFetchDecision` and `TraceLeiosBodyHits`, a `FetchArrivalBytes` classification of what each arrival was worth, and arrival ages on `TraceLeiosBlockAcquired` / `TraceLeiosBlockTxsAcquired`.

- Leios database no longer stalls the node, and its write-ahead log stays bounded [consensus#2245](https://github.com/IntersectMBO/ouroboros-consensus/pull/2245)
  - EB body inserts were taking seconds — a median of 1.6s, up to 18s — for 90ms of actual work, and a node could die outright under lock contention, taking certification down with it for the rest of the run. Both fixed, and the write-ahead log a run writes shrank by more than an order of magnitude.
  - New traces: `TraceLeiosDbBusyRetry`, and `TraceLeiosDbBusyStuck` at Critical severity when the database has made no progress for about half a minute.

- Tools for color-coded transaction generation and mempool monitoring
  [cardano-node#6660](https://github.com/IntersectMBO/cardano-node/pull/6660),
  and [#1022](https://github.com/input-output-hk/ouroboros-leios/issues/1022)
  - Use `tx-firehose --color ff0000`, or `--color auto` to derive one from the signing key, tags every transaction with an RGB colour in metadata label 1022.
  - A new `mempool-monitor` walks one node's mempool over the node-to-client `LocalTxMonitor` protocol and reports which colours it holds — `--own-color` for the local share, `--tsv FILE` to keep the rows.
  - Both ship in the release archive alongside `cardano-node` and `cardano-cli`, on linux and macOS.

- EB announcement CDFs are only populated once the node is in sync [cardano-node#6665](https://github.com/IntersectMBO/cardano-node/pull/6665), so a syncing node no longer poisons the metric with its backlog.

- `cardano-cli node issue-pop-BLS` is removed. A Dijkstra `stake-pool registration-certificate` takes `--bls-signing-key-file` and derives the verification key and proof of possession from it, so the standalone proof file had no consumer.

- The workaround that repaired mishapen Dijkstra blocks on arrival is gone, now that the network has been respun past the blocks that needed it.

> [!TIP]
>
> Stake pool operators: the `tx-firehose` and `mempool-monitor` is what the upcoming mempool-fragmentation experiment runs on — colour your own txs, point the monitor at your own node and see how it mixes (or not). Worth trying before the experiment starts.

## prototype-2026w34 - 2026-08-23

Removed congestion on the mempool and on the voting logic. Plus a few tooling updates on `db-analyser` and `tx-firehose`.

> [!NOTE]
>
> No serialization or wire-format change since w32 — update in place, no respin.

> [!IMPORTANT]
>
> Syncing from genesis still may get stuck sometimes. Workaround in [#998](https://github.com/input-output-hk/ouroboros-leios/issues/998), or sideload from the IOG relays. A caught-up node is unaffected.

- High-throughput mempool: decouple readers and adders from ledger revalidation [consensus#2229](https://github.com/IntersectMBO/ouroboros-consensus/pull/2229) (prototype cut of [consensus#2148](https://github.com/IntersectMBO/ouroboros-consensus/pull/2148))
  - Revalidating against a new tip used to hold the mempool state for the whole pass. The bulk now runs off the lock against a snapshot, leaving only a bounded residual under it — the committed state is byte-identical, and reader stall no longer grows with occupancy.
  - Still linearizable: the sync retries if the tip moved, and a removal generation counter stops a racing `removeTxsEvenIfValid` from being undone.
  - Adds `mempool-state-bench`; the QSM tests gained a `RemoveTxs` action and a removal-during-sync regression test.

- Cast our own vote without waiting on inbound vote verification [consensus#2225](https://github.com/IntersectMBO/ouroboros-consensus/pull/2225)
  - `addVote` ran the BLS pairing inside the STM transaction, so under gossip load every concurrent commit aborted it and each retry re-did the pairing — a producer's own ready vote could sit 5–10s and miss the window. Now: dedup peek → validate in plain IO → short insert.
  - A/B on a live musashi producer: p90 5.91s → 2.14s, max 10.08s → 3.12s, holds over 5s 114 → 0.

- `LeiosNotify`: remove a stale-OCIN timing attack vector [consensus#2179](https://github.com/IntersectMBO/ouroboros-consensus/pull/2179), fixes [#1029](https://github.com/input-output-hk/ouroboros-leios/issues/1029)
  - An announcement whose OCIN our immutable tip has revoked is now accepted and ignored instead of disconnecting the peer — an honest peer may simply be behind. Removes a source of spurious disconnects; a w32 peer still drops the connection.

- `db-analyser` supports Leios chains [consensus#2181](https://github.com/IntersectMBO/ouroboros-consensus/pull/2181), part of [#1023](https://github.com/input-output-hk/ouroboros-leios/issues/1023)
  - Opens the LeiosDb with `--leios-db` (`--stubbed-leios-db` when bodies are not needed), applies EB closures in the ledger-state analyses and verifies certificates on the full-application path.
  - `benchmark-ledger-ops` and `repro-mempool-and-forge` handle cert-RBs; `count-tx-outputs` and `show-block-txs-size` gained EB columns.

- `tx-firehose`: control the shape of generated transactions [cardano-node#6658](https://github.com/IntersectMBO/cardano-node/pull/6658)
  - `--outputs-per-tx N` alone derives the input count to hold the UTxO set size constant, so steady-state txs are `N`-in/`N`-out at constant size — a way past the tx/s ceiling on byte throughput. With `--inputs-per-tx` both are pinned.
  - Inputs are selected largest-first, so the generator stops sharpening dust; inputs the ledger says are gone are dropped rather than retried. `Submit.Success` traces carry `inputs` and `outputs`.

## prototype-2026w32 - 2026-08-09

The registered BLS Leios keys are now **used**: nodes build the voting committee from the on-chain stake distribution, sign votes with the pool operator's BLS key, and verify certificates against that committee. This completes the "registrable but not utilized" path from w30/w31 and drops the insecure key-derivation shortcut.

> [!IMPORTANT]
>
> **Requires respin:** the stake distribution (`PoolDistr`) now carries the per-pool BLS keys, so ledger state and blocks from earlier releases no longer decode. Delete your local state and re-sync from genesis or sideload from the IOG relays, using the `musashi` network config from https://book.play.dev.cardano.org/adv-musashi.html. The respin is expected to happen in 1-2 days.

> [!NOTE]
>
> A pool now votes only if its node is started with `--shelley-bls-key` pointing at the BLS signing key whose verification key is registered on-chain (see the testnet guide). Without it the node runs as a non-voting relay.

- Construct the Leios committee from the BLS keys in the stake distribution [ledger#5974](https://github.com/IntersectMBO/cardano-ledger/issues/5974), tracked in [#1010](https://github.com/input-output-hk/ouroboros-leios/issues/1010)
  - `cardano-ledger` plumbs each pool's `LeiosKey` through to `PoolDistr` (`individualPoolStakeBls`), so the BLS verification keys travel with the stake snapshots.
  - `ouroboros-consensus` adds `selectCommitteeByStake` and a new `mkLeiosCommittee` that assemble the committee from those keys; voting and certificate verification now check signatures against the stake-weighted committee seats, replacing the previous placeholder committee.

- Use a real BLS signing key and drop the insecure key-derivation shortcut [#1009](https://github.com/input-output-hk/ouroboros-leios/issues/1009)
  - `cardano-node` gains a `--shelley-bls-key` option to load the operator's BLS signing key alongside VRF/KES.
  - The signing key is wired into `PraosCanBeLeader`; the hacked key-derivation shortcut flagged in w30/w31 is removed, so votes are signed with the registered key.

> [!TIP]
>
> The insecure key-derivation shortcut is gone, but the committee is still selected purely by stake with a placeholder coverage target; committee sizing/eligibility parameters are not yet governance-configurable. See also the [cardano-blueprint](https://cardano-scaling.github.io/cardano-blueprint/pr-preview/pr-67/consensus/leios-committee.html) for more details about the implemented key registration and committee selection.

## prototype-2026w31a - 2026-08-03

Small hotfix that tones down errors when adopting blocks (e.g. `invalid Leios cert: InvalidSignature`) to not crash the node and only result in `InvalidBlock` traces.

> [!NOTE]
>
> If your node still crashes with these errors after updating, first try deleting the `volatile/` part of your chain only.

## prototype-2026w31 - 2026-07-31

Nodes now generate and diffuse EB announcements over `LeiosNotify`, and the BLS Leios key is available through `cardano-api`.

> [!NOTE]
>
> No block-serialization or wire-format break this release, so no state wipe is required (unlike w30). EB announcement generation is compatible with w30 nodes, which already accept and ignore the messages, but updating relays together is recommended so announcements actually propagate.

- Generate and diffuse EB announcements over `LeiosNotify` [consensus#2132](https://github.com/IntersectMBO/ouroboros-consensus/pull/2132), relates to [#772](https://github.com/input-output-hk/ouroboros-leios/issues/772) - diffused, but not otherwise leveraged yet!
  - Nodes now emit a `MsgLeiosBlockAnnouncement` as an EB is forged and relay it to peers, building on the "accept but ignore" handling from w30 ([consensus#2142](https://github.com/IntersectMBO/ouroboros-consensus/pull/2142)).
  - Incoming announcements are validated (age check, consistency against previously seen messages) before being relayed; new traces expose the flow, and `TraceLeiosAnnouncementAccepted` now records lateness.
  - `LeiosFetch` and `LeiosVoting` do not act on announcements yet - generation and diffusion are the necessary first step before wiring them in.
  - `LeiosNotify` server upgraded from `AntiPipelined` to `Lookahead` pipelining [typed-protocols#93](https://github.com/IntersectMBO/typed-protocols/pull/93).

- Expose the BLS Leios key through `cardano-api` [cardano-api#1272](https://github.com/IntersectMBO/cardano-api/pull/1272)
  - `sppLeiosKey` is integrated into `StakePoolParameters`, so downstream tooling can construct Dijkstra stake-pool registrations carrying a `LeiosKey`; completes the registration path added in w30.
  - `ConwayEraOnwardsConstraints` relaxed to admit `Dijkstra`.
  - As in w30, the key is registrable but not utilized yet, and the insecure key-derivation shortcut is still active.

> [!TIP]
>
> Please try generating a BLS key and registering it via a stake pool registration certificate, following the testnet guide: https://leios.cardano-scaling.org/docs/testnet/register-stake-pool/#bls-keys

## prototype-2026w30 - 2026-07-24

BLS key registration in stake pool certificates, workarounds for a Dijkstra block-encoding issue in the ledger, and graceful handling of proper `MsgLeiosBlockAnnouncement` payloads.

> [!IMPORTANT]
>
> The musashi testnet currently contains a block that was triggering a ledger issue (only Dijkstra era, expected integration pain). Do wipe your local state, and sideload from the IOG relays or sync from genesis with this release.

- Register a BLS key alongside VRF/KES on stake pool registration [ledger#5940](https://github.com/IntersectMBO/cardano-ledger/pull/5940) - possible, but not utilized yet!
  - `StakePoolParams` gains an optional `LeiosKey` (BLS12381 verification key + proof of possession); the Dijkstra `pool_registration_cert` CDDL adds the field as `opt`, so existing pool registrations remain valid.
  - Canonical state CBOR encoding handles `leios_key` as an optional map field, gated by decoder version.
  - `cardano-cli dijkstra stake-pool registration-certificate` now takes a required `--bls-signing-key-file`; the CLI reads the envelope and derives the pool's `LeiosKey` (verification key + PoP).

- Stop mangling some Dijkstra blocks - quick fix workaround for [ledger issue #5937](https://github.com/IntersectMBO/cardano-ledger/issues/5937) [consensus#2140](https://github.com/IntersectMBO/ouroboros-consensus/pull/2140)
  - The musashi testnet does contain a block that was triggering this. Do wipe your local state, and sideload from the IOG relays or sync from genesis.

- Accept but ignore proper `MsgLeiosBlockAnnouncement` messages [consensus#2142](https://github.com/IntersectMBO/ouroboros-consensus/pull/2142)
  - Prepares next steps on announcement pipeline.

- `LeiosFetch` prioritizes the next needed EB while syncing - should improve sync times.
  - Uses `FreshestLast` while the wall clock is beyond the forecast range, so a syncing node's reported tip advances more gradually.
  - Interim measure; a proper Leios syncing design will supersede this.

- Add `tx-firehose`: an N2C push-based tx load generator [cardano-node#6613](https://github.com/IntersectMBO/cardano-node/pull/6613)
  - Complements `tx-generator` and `tx-centrifuge` for throughput experiments.
  - Detects submission errors (only available over N2C) and allows to restart load generation.

> [!NOTE]
>
> No wire-format break in `pool_registration_cert` — the new `leios_key` field is optional. While keys can be registered, the insecure key derivation short cut is still active. See [this cardano-blueprint PR](https://github.com/cardano-scaling/cardano-blueprint/pull/79) for the latest `leios-prototype` CDDL.

## prototype-2026w29 - 2026-07-17

Increasing throughput by increasing certification rate and adds CallTrace instrumentation

- Solves [Protoype: Pre-apply Certified EB to the Mempool (Certify & Announce) #838](https://github.com/input-output-hk/ouroboros-leios/issues/838)
  - It's expected to see a greater throughput due to increased announce-certify rate.
- Solves [Instrument Forge and Mempool using CallTrace #971](https://github.com/input-output-hk/ouroboros-leios/issues/971)
  - It's possible to observe time and space costs in Forge to a great detail
- Fixes the giant state logging (tens of MBs) in the FetchLogic by capping the printout
  - The observability stack (Loki) was breaking due to limit breaches

## prototype-2026w28 - 2026-07-10

Fixes "no such table: ebs" and block re-application and un-certified eb application

- Fix [Some new nodes die with: LeiosDbException "no such table: ebs" #983](https://github.com/input-output-hk/ouroboros-leios/issues/983)
- Fix block re-application so it uses the Leios workflow as block application
- Fix unconditional application of uncertified EBs from the ImmDB on startup

## prototype-2026w27b - 2026-07-08

Fixes permanent stalling when syncing from genesis.

- Fix use of headerContainsLeiosCert for HFC
- Fix pruning logic which was deleting some EBs from an acquired set of EBs
- Fix pipelined LeiosFetch client from incorrect discards
- Fix NTC chainsync server certificate gate on EB inlining

## prototype-2026w27a - 2026-07-08

The partial fix to the previous `prototype-2026w27` release.
Improves the overall stability of the network significantly (no forks)
but still suffering from the stall when syncing from Genesis.

- Fix SQLite segfaults due to use after free in `sqlite3_finalize`.
- Improve SQLite LeiosDB performance that uses `JSON1` queries

## prototype-2026w27 - 2026-07-05

**BREAKING** changes to block serialization as we added proper Leios certificates and also changed how EB announcements are encoded in block headers.

**Requires respin:** Delete your local state and use the new `musashi` network config from https://book.play.dev.cardano.org/adv-musashi.html

- Resolve `LeiosDbConfig` relative to `--database-path` [#959](https://github.com/input-output-hk/ouroboros-leios/issues/959)
  - This will put `leios.db` next to `volatile/` storage by default. Can be overridden using relative or absolute paths in `LeiosDbConfig.Filepath` .

- Replace staging area with out of order processing of EBs in chain selection [consensus#2076](https://github.com/IntersectMBO/ouroboros-consensus/pull/2076)
  - Should result in (slightly) faster catch-up and less/no timeouts of the block fetch protocol.
  - No API changes, but different error calls if things go bad.

- Aggregate and verify proper Leios certificates in block bodies [#790](https://github.com/input-output-hk/ouroboros-leios/issues/790), [ledger#5872](https://github.com/IntersectMBO/cardano-ledger/pull/5872) and [consensus#2102](https://github.com/IntersectMBO/ouroboros-consensus/pull/2102)
  - The last big part of the voting and certification pipeline will require enough votes (75% of stake) before endorsed transactions can get applied and contribute to the throughput.
  - Still basic committee selection of "everyone votes".
  - No equivocation detection or EB tx validation (yet).
  - L_hdr = 1, L_vote = 4, L_diff = 3 (implicitly via min cert age >= 10 slots)

- More changes to the block header encoding of announcements [ledger#5889](https://github.com/IntersectMBO/cardano-ledger/pull/5889).

## prototype-2026w26 - 2026-06-26

Minor fixes to the Dijkstra era cli plumbing. No node updates in this release

- Fix `cardano-cli dijkstra transaction build` commands and improve stake pool instructions with it.
- Build and add macos (arm64) binaries to the release.

## prototype-2026w25 - 2026-06-19

Stabilization release on EB fetching / staging plus the two Dijkstra-era query
fixes in api/cli. No N2N or N2C wire format changes since w24.

- Fixed stalls of block fetch. This improves staying in sync and catching up behavior.
  - First round of fixes to the staging area [#2074](https://github.com/IntersectMBO/ouroboros-consensus/pull/2074)
  - Second round of improvements to the fetching logic [#2083](https://github.com/IntersectMBO/ouroboros-consensus/pull/2083)
  - We are looking into a more holistic change to catching up semantics, ideally with better performance next.

- Fix `db-synthesizer`to honor `ExperimentalHardForksEnabled` [#2077](https://github.com/IntersectMBO/ouroboros-consensus/pull/2077)

- Fix `cardano-cli` queries about stake and governance. This should be fairly usable now on `Dijkstra`.

> [!IMPORTANT]
>
> The network mini-protocols and CDDL wire formats in [CIP-164](https://github.com/cardano-foundation/CIPs/blob/master/CIP-0164/README.md) have evolved and the prototype is not consistent with them (yet). Use the `leios-prototype` branch in [cardano-blueprint](https://cardano-scaling.github.io/cardano-blueprint/pr-preview/pr-67/network/node-to-node/leios-notify/index.html) for network protocol descriptions and CDDLs, as well as the `leios-prototype` branch in [cardano-ledger](https://github.com/IntersectMBO/cardano-ledger/blob/leios-prototype/eras/dijkstra/impl/cddl/data/dijkstra.cddl#L19) for the block format used currently.

## prototype-2026w24 - 2026-06-11

A few hot fixes and some progress on the voting pipeline of the prototype

- Fixed CertRB data not available [#2058](https://github.com/IntersectMBO/ouroboros-consensus/pull/2058)
  - Using a staging area, which traces staging and release of CertRBs that are missing transactions
  - Also fixed CertRB resolution on restart (when loading from immutable db)

- Fixed UNIQUE constraint violations are caught and traced [#2062](https://github.com/IntersectMBO/ouroboros-consensus/pull/2062)
  - Visible through new `LeiosDbInsertCollision` trace with Warning severity
  - Kept the constraint to detect race conditions in production

- Fixed N2C inlining / encoding of certifying ranking blocks.

- Added vote signing and committee selection [#2039](https://github.com/IntersectMBO/ouroboros-consensus/pull/2039)
  - Votes are now signed and validated. A basic (everyone votes) committee is selected and used for vote validation.
  - **BREAKING** N2N wire format change: LeiosNotify.MsgVote signature is now BLS signature, not a placeholder Bool.
  - New trace: `LeiosBlockCertified`

## prototype-2026w23 - 2026-06-09

This version was first deployed to the leios testnet and also used
partially on the node diversity workshop for the very first experiments.

This is includes roughly:

- Based on PV12 / Dijkstra enabled node version 11.0.1
- Forges EBs when mempool full enough
- Diffuses EBs and their closures as they are offered (no dedicated EB announcement)
- Votes on completed EB closures (no "too old" or other validation)
- Assumes all EBs that are older than 10 slots as certified
- Includes certificates in RBs when cert old enough
- Resolves transactions from certificates when adopting a block
- No certificate verification whatsoever
- Inlines transactions for the N2C chain sync server
