# Structural Mathematics

This repository contains the original research handoff and a machine-checked Lean 4 workbench. Its 95 named theorems map to 27 of the 85 written records. The checked principal statements cover switching uncertainty on a fixed parent word (RS.01) and the two marked-word return-module identities (FI.01). Every record has its exact written source and outstanding obligations in the [contract index](../docs/CONTRACTS.md).

| To find | Open |
|---|---|
| Setup, verification commands and results | [Workbench](../WORKBENCH.md) |
| Definitions, hypotheses and quantifiers | [Definitions](../docs/DEFINITIONS.md) |
| Proofs, implications and counterexamples | [Proof history](../docs/PROOF_HISTORY.md) |
| Every audited declaration and actual Lean type | [Proof ledger](../docs/workbench_ledger.json) |
| Source-specific remaining work | [Contract index](../docs/CONTRACTS.md) and [roadmap](../ROADMAP.md) |
| Original files and their provenance | [Handoff edition](https://github.com/AcidicSwords/structural-mathematics/tree/handoff-2026-11-30) |
| Cross-platform verification | [GitHub Actions](https://github.com/AcidicSwords/structural-mathematics/actions/workflows/check.yml) |

The active Lean package is in `formal/`. With its Python requirements installed and Git and elan on the path, run the complete active check from the repository root.

```sh
python tools/check_workbench.py --regressions --log-dir check-logs
```

The original edition's build status is preserved in its README. Current status, including the isolated historical runs, is maintained in the workbench and its proof ledger.
