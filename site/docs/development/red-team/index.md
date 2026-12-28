---
sidebar_label: Red Team assessments
format: md
---

# Red Team assessments

The Leios Red Team attacks the protocol and its implementation to find what breaks before mainnet does. It runs adversarial Rust nodes against the Haskell nodes stake pool operators use, on MusashiNet and on controlled devnets, and uses simulation where a real network cannot isolate the effect. Each report assesses the entries of the [Leios threat model](https://github.com/input-output-hk/ouroboros-leios/blob/main/docs/threat-model.md): what was tested, what was observed, and which mitigations still need validation.

These pages summarize each report for a general audience and link to the full text.

| Summary | Report version | Threat model |
| --- | --- | --- |
| [December 2026 update](./december-2026.md) | 0.3, 14 December 2026 | 0.6 |
| [November 2026](./november-2026.md) | 0.1, 24 November 2026 | 0.5 |

Each summary describes the findings for the node releases that were tested. A later release can behave differently, so a finding is closed only by a retest on that release.
