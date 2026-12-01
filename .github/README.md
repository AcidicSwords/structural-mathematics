# Structural Mathematics

This repository contains the preserved research handoff and a machine-checked Lean 4 workbench with **197 named theorems**: 193 library theorems and four finite certificate proofs. The latest extension adds **52 theorems** giving a conditional research calculus: sound rules, conservative macros, exact remaining-condition boundaries, finite saturation, contextual reuse, and explicit transfer conditions.

**Start with [Conditional research and exact boundaries](../math/RESEARCH_CALCULUS.md).** RC.01–RC.05 connect the research process to the earlier [observation and operator structure](../math/OBSERVATION.md), CO.01–CO.05. Together they extend the 85 original records to a 95-record catalog. Exact source coverage, principal statements and remaining obligations are recorded in the [contract index](../docs/CONTRACTS.md). A finite symbolic planner is tested separately; actual corpus admission and a Lean-linked executable checker remain explicit work.

**For autonomous development, start with [GOAL.md](../GOAL.md).** It contains the ready-to-paste Codex Goal: complete the research calculus's real-corpus and generation bridges, then use them on the verified operator and observation compiler. The [research protocol](../AUTONOMY.md), [dependency queue](../autonomy/tasks.json), and [continuation checkpoint](../autonomy/STATE.md) let an agent select useful work, preserve failed approaches, validate results, and continue. The abstract foundation does not complete that engineering campaign.

| To find | Open |
|---|---|
| Setup, verification commands and results | [Workbench](../WORKBENCH.md) |
| Autonomous research objective and operating instructions | [Goal](../GOAL.md), [active instructions](../AGENTS.override.md), and [protocol](../AUTONOMY.md) |
| Next task, dependencies and resume state | [Task queue](../autonomy/tasks.json) and [checkpoint](../autonomy/STATE.md) |
| Current theorem development and its scope | [Research calculus](../math/RESEARCH_CALCULUS.md), [observation note](../math/OBSERVATION.md), and [successor registry](../docs/successor_registry.json) |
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

The checker builds the proofs, audits their axioms, replays the finite Lean certificate, and compares the independently recomputed observation example with its retained output. With `--regressions`, it also runs the reference suites and deliberate certificate rejection tests. The GitHub workflow runs this same command on Ubuntu.

The original edition's README, instructions and formalization ledger are preserved historical artifacts, including their original uncompiled status. Current proof status is maintained in this front page, the workbench and its generated proof ledger. The original source manifest remains unchanged.
