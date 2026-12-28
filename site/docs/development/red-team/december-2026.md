---
sidebar_label: December 2026 update
format: md
---

# Leios risks and mitigations: December 2026 update

This page summarizes version 0.3 of the [Leios Red Team’s report on risks and mitigations][report], updated 14 December 2026 and published with its per-threat reports in a [public release][release]. It follows the [November 2026 summary](./november-2026.md) and assesses version 0.6 of the [Leios threat model][model].

Leios aims to increase Cardano’s transaction capacity. Stake pools vote on additional transaction batches, called endorser blocks. With sufficient voting stake, a batch earns a certificate that a Praos block can carry. The Red Team examines what happens to that pipeline, and to the Praos chain underneath it, when participants misbehave. [Protocol design][certdesign]

## What is new since November

- **Every threat with a final assessment has a rating.** Impact is the worst harm observed or estimated: High means financial, trust or security loss, Medium means severely reduced liveness or throughput, and Low means reduced but stable performance. Effort describes the attacker it takes: an individual, a company or a state. [Rating scales][ratings]
- **Every final assessment records a mitigation status.** Verified means a retest showed the attack no longer causes harm. Retest needed means a fix has shipped and the attack still has to be rerun against it. Partial means the fix limits the harm. Open means no release carries a mitigation yet. [Rating scales][ratings]
- **New campaigns on recent release candidates and MusashiNet.** Between 29 November and 3 December the Red Team tested replayed, double and invalid votes on [rc-2026w46][w46] and [rc-2026w47][w47], flooded MusashiNet with repeated re-registrations of a stake pool’s voting key, and submitted conflicting transactions. [Threat status][status]
- **Final assessments for 21 threats.** This version also adds a full record of an earlier MusashiNet finding of an unauthorized spend inside an endorser block, and an analysis of inherited cryptography. [Methodology][method]

## Principal findings

- **Committees now check every transaction before they vote.** On a late-August prototype, the MusashiNet voting committee certified a batch containing a transaction without valid authorization for the funds it spent, and 1,000 test ada moved from a pool’s address. Engineering made committee members validate a batch’s transactions before voting, shipped in [prototype-2026w35][w35]. In a controlled retest, the committee declined to vote and none of 129 unauthorized spends settled. [Invalid batches][t11] · [Validation before voting][pr2235]
- **Vote handling was hardened and verified.** On 20 November, with no attacker present, MusashiNet nodes re-accepted and re-relayed old votes, certification stalled and Praos kept producing blocks. rc-2026w47 checks each vote against the newest eight blocks of the node’s own chain. In devnet retests it counted no replayed old vote and no tested invalid vote, and no longer counted a double voter’s vote for a block off the node’s chain. [Replayed votes][t6] · [Double votes][t7] · [Invalid votes][t12]
- **When Leios falters, Praos continues.** When one pool holding 9.52% of stake stopped voting on MusashiNet, 2 of 223 batches earned a certificate and accepted transactions per slot fell to about a third, while Praos blocks continued. Repeated re-registrations of a pool’s voting key more than halved accepted transactions per slot. Both attacks cut into the extra capacity Leios adds, and partial mitigations are in place. [Missing votes][t10] · [Duplicate transactions][t24]
- **Late certified data remains the open safety question.** A node cannot validate a Praos block carrying a certificate until it holds the certified batch and all its transactions. In a fully controlled emulation where nodes skipped some incoming batches, forks appeared 10 to 20 blocks later. The Red Team knows of no way to impose that filtering on a real network, and no withholding attack has demonstrated Praos disruption on [rc-2026w44][w44]. Its mitigation shipped in that release and awaits retest. [Late certified data][t22]

## Scope and methods

Of the entries in threat model v0.6, 21 have final assessments. Ten fall outside the assessment, including grinding of the eligibility lottery, key compromise and long-term storage demand. [Threat status][status]

From analysis alone, the Red Team rated a practical break of the cryptography Leios shares with Praos High impact and High effort. Whether recently disclosed weaknesses in some deployed cryptography apply to Cardano is unknown, and Cardano’s post-quantum migration is the subject of [CPS-0030][cps30]. [Inherited threats][t1] · [Joint statement][labs]

The Red Team works at four levels of fidelity. Simulation models the protocol in Rust at scales a live network cannot reach, and emulation runs Rust test nodes over real networking with a simplified ledger. A mixed devnet places an adversarial Rust node, typically holding 20% of stake, against three Haskell pools holding the rest. On MusashiNet, up to ten adversarial nodes attack live Haskell nodes. [Test environments][envs]

The findings hold for the releases and conditions tested. Closing an implementation finding requires an identified fix and a retest confirming, as applicable, that the attack was delivered and rejected and that the node survived and recovered. [Methodology][method]

## Findings by threat

The table covers the experimental findings with final assessments.

| Threat and rating | Tested and observed | Mitigation and status |
| --- | --- | --- |
| **T11 · Invalid batch**. High impact · Medium effort | One unauthorized spend settled on a late-August MusashiNet prototype; 0 of 129 on a later devnet. On [rc-2026w43][w43], 13 runs over five invalid batch variants endorsed no invalid batch and crashed no node. | Validation before voting, prototype-2026w35. **Verified.** Confirmation on MusashiNet and a current release candidate is still to come. [T11][t11] |
| **T22 · Late certified data**. High · High | Emulated filtering caused forks. The report estimates that if the excluded nodes held 22% of stake, an attacker would need 39% to take over Praos, down from the majority Praos normally requires. The Red Team knows of no way to impose this filtering on a real network. | Egress scheduling across peers, experimental in rc-2026w44. **Retest needed.** [T22][t22] |
| **T13 · Invalid transactions in a batch**. Medium · Medium | On an early-September devnet, a certified batch with malformed transactions crashed two of three committee nodes. MusashiNet operators confirmed crashes on the same path. | A node abstains when it cannot read a batch’s transactions ([#2272][pr2272]), and stricter decoding ([#2358][pr2358]). **Retest needed.** [T13][t13] |
| **T6 · Replayed votes**. Medium · Low | In 14 devnet runs, rc-2026w46 counted every replayed old vote again and rc-2026w47 counted none, with negligible change in CPU use. | Eight-block vote window ([#2534][pr2534]) and cheaper handling of votes already held ([#2536][pr2536]), rc-2026w47. **Verified.** [T6][t6] |
| **T7 · Double voting**. Low · Medium | No election was certified twice at 20% double-voting stake. Haskell nodes kept voting on a slot after detecting two blocks for it, which [CIP-0164][cip] forbids. | rc-2026w47. **Verified.** The voting rule still needs checking on the current branch. [T7][t7] |
| **T12 · Invalid votes**. Medium · Low | On an early-September prototype, votes for unknown blocks grew memory by about 1.2 kB each. rc-2026w47 counted no tested invalid vote. | Vote retention limit, [prototype-2026w40a][w40a], and the vote window. **Verified.** [T12][t12] |
| **T10 · Missing votes**. Medium · Medium | Voting stake averaged about 77% in normal runs, close to the 75% quorum, so 9.52% abstaining nearly stopped certification. | Smaller batches when votes fall short ("adaptive endorsements"), rc-2026w44. **Partial.** [T10][t10] |
| **T24 · Duplicate transactions**. Medium · Low | Duplicate announcements cost one download and validation. On MusashiNet, repeated voting-key re-registrations more than halved accepted transactions per slot while the network stayed stable. | Submission controls, rc-2026w44; a planned change to signature processing. **Partial.** [T24][t24] |
| **T20, T21 · Withheld data**. Low · Medium; Medium · High | In emulation, withholding alone cost less than the attacker’s stake share, and repeated fetching reduced the effect of withholding combined with a flood. | Fetch changes from prototype-2026w35. **Retest needed** on Haskell nodes. [T20][t20] · [T21][t21] |
| **T27 · Partition and floods**. Medium · High | Simulated regional isolation stalled certification and raised mean inclusion time from 84.1 to 214.6 seconds, with recovery after reconnection. Floods on MusashiNet lowered the share of certified batches. | First mitigations, prototype-2026w35: fetch priority and a transaction cache. **Retest needed.** [T27][t27] |
| **T19 · Certificate omission**. Low · Low | A producer omitted an available certificate and placed its own transaction ahead of a user’s. | Proposed in the threat model. **Open.** [T19][t19] |
| **T23 · Burst of delayed batches**. Low · Medium | Fresh certification continued during bursts of 20 and 100 stale batches on links without a bandwidth cap. | Serving Praos and fresh traffic first. **Open.** [T23][t23] |
| **T14, T15, T18, T26**. Low · Low | Nodes rejected all 27 delivered invalid certificates. Protection against a producer inserting its own transaction belongs to applications. A flood of conflicting transactions settled exactly one per output. | **Not needed.** [T14][t14] · [T15][t15] · [T18][t18] · [T26][t26] |

## What it means for the network

Most findings cut into the extra capacity Leios adds while the Praos chain keeps producing blocks. Missing votes, duplicate transactions, transaction floods and withheld data all reduced certification or throughput, and none disrupted Praos block production in the reported tests. [Late certified data][t22]

The unauthorized spend and late certified data concern safety, and engineering has responded to both. The unauthorized spend is fixed and verified. For late certified data, the mitigation has shipped and awaits retest.

A separate [security analysis][secanalysis] by an IOG researcher supports this picture. It shows that, under assumptions about the timely delivery of certified batches, Linear Leios inherits three core properties of Praos: settled transactions stay settled, new transactions get in, and the chain recovers after a temporary rise in adversarial power.

It also shows that Leios tolerates late delivery to a small share of honest stake from time to time, by counting that stake as adversarial while it catches up. This is consistent with the Red Team’s estimate for late certified data: the more honest stake an attacker cuts off, the less stake it needs of its own.

The residual risks are the findings whose fixes await retest, the two with partial protection, and the open questions of transaction ordering and stale traffic. The Red Team states: "we expect the final release to address every threat in scope with a verified mitigation or a documented assessment showing why no change is needed." [Executive summary][execsummary]

## Follow-up

The Red Team’s immediate priorities on the next release candidate include verifying the malformed-transaction fix, measuring how quickly certified data reaches nodes that did not vote, and checking that Praos blocks and fresh batches keep priority under congestion. [Remaining analysis][remaining]

The report also calls for repeated abstention runs to measure how much throughput the partial mitigation preserves, a retest of the planned signature-processing change against key re-registrations, and a test with transactions whose order carries value to measure the cost of certificate omission. [Residual risks][execsummary]

[report]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md
[release]: https://github.com/input-output-hk/leios-tools/releases/tag/threat-reports-test-20261216211424
[model]: https://github.com/input-output-hk/ouroboros-leios/blob/70939284d2fec98cd489a41a83072e0cd148b205/docs/threat-model.md
[certdesign]: https://github.com/input-output-hk/ouroboros-leios/blob/57c5a591cd0da294b5fff2944383cc392b143845/docs/leios-design/README.md#certificate-verification
[ratings]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#risk-assessments
[envs]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#scope-and-evidence
[execsummary]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#executive-summary
[status]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#threat-status
[remaining]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#mitigation-validation-and-remaining-analysis
[method]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#assessment-methodology-and-evidence-limitations
[t1]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t1-any-threat-to-praos
[t6]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t6-vote-equivocation
[t7]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t7-double-voting
[t10]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t10-decline-to-vote
[t11]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t11-create-invalid-eb
[t12]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t12-create-invalid-vote
[t13]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t13-reference-invalid-transactions-in-eb
[t14]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t14-include-invalid-certificate-in-rb
[t15]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t15-forge-certificate-without-quorum
[t18]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t18-insert-or-replace-transactions-in-eb
[t19]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t19-omit-available-eb-certificate-and-fill-rb-with-own-transactions
[t20]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t20-withhold-announced-eb-or-endorsed-transactions
[t21]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t21-selectively-withhold-data-from-voting-committee
[t22]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t22-selectively-withhold-data-from-most-honest-nodes
[t23]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t23-withhold-then-release-large-number-of-ebs
[t24]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t24-submit-duplicate-transactions
[t26]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t26-submit-conflicting-transactions
[t27]: https://github.com/input-output-hk/leios-tools/blob/threat-reports-test-20261216211424/threats/red-team-threat-model-summary.md#t27-mempool-partitioning-via-network-control
[secanalysis]: https://github.com/input-output-hk/ouroboros-leios/blob/3a89fb0be1af2918bec6fe202b087f0f93394fe1/docs/security-analysis.pdf
[labs]: https://openai.com/index/joint-statement-recent-advances-cryptography/
[cps30]: https://cips.cardano.org/cps/CPS-0030
[cip]: https://github.com/cardano-foundation/CIPs/blob/69fa4808e71479ba034caa2a29c6444ab558d221/CIP-0164/README.md
[w35]: https://github.com/input-output-hk/ouroboros-leios/releases/tag/prototype-2026w35
[w40a]: https://github.com/input-output-hk/ouroboros-leios/releases/tag/prototype-2026w40a
[w43]: https://github.com/input-output-hk/ouroboros-leios/releases/tag/rc-2026w43
[w44]: https://github.com/input-output-hk/ouroboros-leios/releases/tag/rc-2026w44
[w46]: https://github.com/input-output-hk/ouroboros-leios/releases/tag/rc-2026w46
[w47]: https://github.com/input-output-hk/ouroboros-leios/releases/tag/rc-2026w47
[pr2235]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2235
[pr2272]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2272
[pr2358]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2358
[pr2534]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2534
[pr2536]: https://github.com/IntersectMBO/ouroboros-consensus/pull/2536
