---
sidebar_label: November 2026
slug: /development/red-team-november-assessment
format: md
---

# Leios risks and mitigations

This page summarizes the [Leios Red Team’s November 2026 report on risks and mitigations][report].

Leios aims to increase Cardano’s transaction capacity. Stake pools vote on additional transaction batches, called endorser blocks. With sufficient voting stake, a batch earns a certificate that a Praos block can carry. The Red Team examined whether the chain keeps producing blocks when voting falters, how nodes reject invalid data and limit the work caused by duplicate submissions, and whether transactions reach the nodes that need them when peers withhold data, delayed batches arrive together, or a region loses connectivity. [Protocol design][certdesign] · [Threat model][model]

## Principal findings

- **Block production and capacity.** Praos keeps producing blocks when Leios certification pauses. Under heavy load, transaction capacity can fall until enough voting stake returns. Regional isolation can delay transactions. In conflict-free simulations, the backlog cleared after reconnection. [Voting results][t10] · [Regional isolation][partition]
- **Invalid and duplicate data.** Nodes verify the voting stake claimed by a certificate and rejected every invalid certificate delivered in testing. Duplicate peer announcements required only one download and validation in the tested cases. Earlier node failures prompted fixes, some of which still need retesting. [Certificate checks][cert] · [Duplicate submissions][t24] · [Outstanding retest][t13]
- **Recovery from withholding.** A node can obtain missing transactions from another peer if its first supplier fails to deliver. How much throughput the network retains during withholding with voting enabled remains open. [Fetch-policy test][pilot] · [Withholding investigation][t20final]
- **Certified-data deadline.** A batch can earn enough votes for certification while other nodes are still waiting for its transactions. Whether those nodes receive and validate all the data in time under selective delays remains an open safety question. [T22 assessment][t22assessment] · [Joint investigation][i1175]

The November Red Team report identifies no finding as a blocker to the Dijkstra hard fork. [Red Team executive summary][redsummary]

## Scope and methods

The November Red Team report records the status of entries T1–T34 in the Leios threat model. Twelve fell outside its assessment, including independent review of Praos and operational key custody. Voting incentives and targeted transaction censorship remain open questions within the Leios review. [Threat model][model] · [Assessment scope][inventory] · [Remaining analysis][remaining]

A Leios transaction batch can earn a certificate from sufficient voting stake while other nodes still lack its transactions. Those nodes continue fetching after voting closes because they need the data to validate the chain. This makes late delivery (T22) a priority safety question. The team also selected voting loss, withholding, bursts and regional isolation for their effects on transaction capacity and delay. [T22 rationale][priority22] · [Protocol design][multipeer] · [MusashiNet campaign][earth]

The Red Team ran Rust test nodes alongside Haskell nodes on MusashiNet. Controlled networks allowed it to repeat earlier failures on newer releases. SMOL-world complemented node tests by modeling how batches spread when peers compete for upload bandwidth. [Test environments][envs] · [SMOL-world overview][smol]

## Findings by threat

| Threat and conclusion | Validation evidence | Red Team assessment |
| --- | --- | --- |
| **T10 · Missing votes**. Praos keeps producing blocks during a certification pause. Capacity can fall under heavy load until quorum returns. | On MusashiNet, some pools continued voting while participating stake was below quorum. For two hours, certification stopped and Praos kept producing blocks. Certification resumed when voting stake recovered. | “Base-chain operation continued despite lost certification; in case of moderate loads operation continues without visible performance deterioration; in case of heavier loads performance of the network drops, and resumes back when the attack is over.” [T10][t10] |
| **T11–T13 · Invalid batches, votes and transactions**. Nodes now apply stricter checks to malformed batches and votes for unknown blocks. Vote-retention limits and the transaction-decoding fix still need verification. | In 13 w43 runs, no delivered invalid batch received an endorsement and the w34 oversized-batch crash did not recur. After w34 nodes retained votes for unknown blocks, w47 introduced filtering before verification or relay. The separate transaction-decoding fix merged in September. Stricter message validation addressed three Anastasia Labs findings. [Batch retest][t11] · [Vote filter][votefilter] · [Decoder fix][fix13] · [Audit remediation][auditfix] | “the w34 crash did not reproduce.” [T11][t11] · “Fixes for the target release have not been validated here.” [T12][t12] · “regression tests confirming rejection, process survival, and recovery remain outstanding.” [T13][t13] |
| **T14 and T15 · Invalid certificates**. Nodes check that certificate signatures support the claimed voting stake. | On w38, Haskell nodes rejected all 27 invalid certificate-bearing blocks delivered for validation. Seven claimed full committee support with one signer. Consensus engineers subsequently ported immediate certificate validation into chain selection. [Implementation][certcheck] | “Tested gates rejected all delivered variants” [T14][cert] · “The tested one-key/full-committee forgery was rejected.” [T15][t15] |
| **T20 · Withheld data**. Nodes can recover missing data from another peer. Throughput under withholding with voting enabled remains open. | A Haskell fetch-component test recovered missing transactions from alternative peers over simulated transport. In a separate 64-node bandwidth-limited trial with quorum set to zero, median delivery to the last receiver across ten batches fell from 5.61 to 4.13 seconds with the experimental fetch policy. [Fetch logic][fetchpolicy] · [Node integration][fetchwire] · [Component test][pilot] · [64-node trial][ignite] | “Preliminary. Retry behavior is a supported mitigation in the modeled environment; real-node validation and throughput bounds remain open.” [T20][result20] |
| **T21 · Data withheld from voters**. When too little voting stake receives the data before voting closes, the batch can miss certification. | The Red Team identified alternate delivery paths as a proposed mitigation. The joint investigation tracks whether those paths restore delivery before voting closes. [Withholding investigation][i1175] | “The proposed defenses have not been validated against selective delivery to voting committee members.” [T21][t21] |
| **T22 · Late certified data**. Even after certification, timely receipt and validation by other honest nodes under selective delays remain unverified. | A verified certificate identifies the batch. Peers advertising it are potential suppliers. The Haskell node reuses transactions already held and fetches missing data. [Batch selection][certchoice] · [Peer selection][certpeer] · [Transaction reuse][txreuse] | “In progress. Neither the timing violation nor the effectiveness of the proposed mitigation has been established.” [T22][t22assessment] |
| **T23 · Burst of delayed batches**. Fresh batches can still earn certificates when delayed batches arrive together. The effect of repeated bursts on congested links remains open. | All 20 certificates in the inspected node’s log were for fresh batches on an uncapped devnet. The w44 experimental scheduler shares upload capacity across peer tiers, with local peers taking turns. [w44 release][w44] · [Scheduler][scheduler] | “Preliminary. No harm was measured at this scale, and no released EB was certified in the inspected log. Protection under sustained congestion remains unverified.” [T23][result23] |
| **T24 · Duplicate transactions**. Nodes can avoid repeated downloads and validation for duplicate peer announcements. Local resubmissions still incur a validation check. | On w43, repeated peer announcements cost one fetch and validation in total. Each local resubmission cost one validation. The w44 prototype also rejects duplicates within a single peer reply. An upstream change under review splits cleanup on busy relays into small batches. [w44 release][w44] · [Network follow-up][boundedcleanup] | “Final for the tested proto-devnet scope. Node-to-node duplicate handling is mitigated; local resubmission causes bounded, non-amplifying validation waste.” [T24][t24] |
| **T27 · Regional isolation**. Regional isolation can interrupt certification and delay transactions. Backlogs cleared after reconnection in conflict-free simulations. | In matched, conflict-free simulations of 2,685 nodes at 120 kB/s, regional isolation raised whole-run mean transaction inclusion time from 84.1 to 214.6 seconds. | “Complete regional isolation temporarily stalled certification and caused substantial transaction delay, with backlog drain after reconnection in the tested conflict-free runs” [T27][partition] |

## Deployment parameters and residual risk

The tested starting configuration supported high certification rates on both the cluster and MusashiNet. With limits of 40 kB of references and 260 kB of transaction data per batch, the cluster certified 99% of eligible batches and MusashiNet certified 97%. At 100 kB / 1 MB, a later cluster run certified 99.2% of eligible batches. [Feasibility report][feasibility] · [1 MB benchmark][votebench]

**T22 mitigation.** Making fetch decisions more frequently helped producers obtain complete batches sooner. In a 12-node prototype, shortening the interval between fetch decisions from 500 to 20 milliseconds reduced the 99th-percentile age at which producers held all batch data from 1.68 to 0.36 seconds. The protocol design also calls for concurrent requests to several peers. Under the prototype voting rule, a formal model excludes T22 if honest nodes receive and validate the data within the post-voting diffusion allowance plus the Praos delay bound. [Prototype measurements][fetchinterval] · [Multi-peer design][multipeer] · [Formal assumptions][formal]

**Basis for the starting limit.** The late-delivery model supports retaining the 260 kB starting limit during field validation. With 50% adversarial stake, a late-delivery study estimated 12.02 seconds from the start of diffusion for all reachable honest nodes to receive and validate a 260 kB batch at the 99th percentile, inside its 14-second window. At 1 MB both models exceeded that window. The estimates assume uncontended uploads and exclude nodes without an honest route. [Timing study, §3.3][laterelease] · [Field validation][t22field]

## Follow-up

**MusashiNet Wind phase.** The team’s objective for Wind is to revisit the full threat model and exercise applicable scenarios on the newer node release. Earlier campaigns supply the baseline for checking fixes from development, Red Team testing and audit review. [Phase roadmap][phases] · [Earlier campaigns][report] · [Audit remediation][auditfix]

The Red Team is investigating what happens when some nodes receive a batch promptly and others have to wait. Before certification, can voters obtain the missing data from another peer in time to vote (T21)? Once a batch is certified, can nodes that did not vote receive and validate its transactions in time to follow the chain (T22)? [Red Team investigation into selective data withholding][i1175]

The team also plans to measure transaction throughput when peers withhold data while voting is enabled (T20), and how quickly fresh batches arrive when repeated bursts of delayed batches compete for limited bandwidth (T23). [Withholding follow-up][t20final] · [Burst tests][result23]

[model]: https://github.com/input-output-hk/ouroboros-leios/blob/78c44ddd4518203b72e451aa004d1ee1eacd2dd3/docs/threat-model.md
[t10]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t10-decline-to-vote
[priority22]: https://github.com/input-output-hk/ouroboros-leios/issues/1147
[earth]: https://leios.cardano-scaling.org/blog/musashinet-earth-phase/
[result23]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t23-withhold-then-release-large-number-of-ebs
[partition]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t27-mempool-partitioning-via-network-control
[envs]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#scope-and-evidence
[t11]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t11-create-invalid-eb
[pilot]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2497
[ignite]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2513
[result20]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t20-withhold-announced-eb-or-endorsed-transactions
[certchoice]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2506
[certpeer]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2507
[t22assessment]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t22-selectively-withhold-data-from-most-honest-nodes
[cert]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t14-include-invalid-certificate-in-rb
[t15]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t15-forge-certificate-without-quorum
[feasibility]: https://github.com/input-output-hk/ouroboros-leios/blob/5b2d102ce1f935ef4fd9e53cf5eeb70c5485e88d/docs/feasibility-report/README.md
[votebench]: https://leios.cardano-scaling.org/benchmarks/leios-100k1m-374B-2026-11-09.html
[laterelease]: https://github.com/input-output-hk/ouroboros-leios/blob/d5bb6be996fa28600a145b3bdde0f5adb1d061e9/docs/conditional-certification-diffusion.md#33-late-release-safety-worst-case
[t22field]: https://github.com/input-output-hk/ouroboros-leios/issues/1122#issuecomment-6444443833
[smol]: https://updates.cardano.intersectmbo.org/2026-11-16-network/
[report]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md
[i1175]: https://github.com/input-output-hk/ouroboros-leios/issues/1175
[t20final]: https://github.com/input-output-hk/ouroboros-leios/issues/1148
[fetchinterval]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2531
[txreuse]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2508
[multipeer]: https://github.com/input-output-hk/ouroboros-leios/blob/2df9704184b9bbdbfe4c0a45702704d343f4d53d/docs/leios-design/README.md#the-crucial-attack-vector
[formal]: https://github.com/input-output-hk/ouroboros-leios/blob/7181e1b90fbbdf5a89b2e01b1a6ce96a55c4e4b0/analysis/t22/README.md#model-and-assumptions
[inventory]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#threat-status
[remaining]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#mitigation-validation-and-remaining-analysis
[t12]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t12-create-invalid-vote
[t13]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t13-reference-invalid-transactions-in-eb
[t24]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t24-submit-duplicate-transactions
[fix13]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2272
[phases]: https://leios.cardano-scaling.org/join/
[auditfix]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2358
[w44]: https://github.com/input-output-hk/ouroboros-leios/releases/tag/rc-2026w44
[votefilter]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2534
[certcheck]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2439
[fetchpolicy]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2491
[fetchwire]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2493
[scheduler]: https://github.com/IntersectMBO/ouroboros-network/pull/5473
[boundedcleanup]: https://github.com/IntersectMBO/ouroboros-network/pull/5458
[certdesign]: https://github.com/input-output-hk/ouroboros-leios/blob/57c5a591cd0da294b5fff2944383cc392b143845/docs/leios-design/README.md#certificate-verification
[redsummary]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#executive-summary
[t21]: https://github.com/input-output-hk/ouroboros-leios/blob/cbe402999430f207336cadf5af8aeb0062ecd15b/docs/threat-model-summary.md#t21-selectively-withhold-data-from-voting-committee
