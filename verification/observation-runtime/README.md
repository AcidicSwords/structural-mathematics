# Observation runtime verification

The full runtime gate passed with the pinned Lean 4.19.0 toolchain and locked Mathlib dependencies. It checked the preserved release and historical proof index, audited all seven new theorem types and allowed axioms, replayed 664 imported project declarations in a fresh kernel environment, and ran the exact runtime and session suites.

`summary.json` records phase costs, actual reviewed source hashes, elaborated theorem types, source/table digests, model-opening costs, ground-query checks, and the four corrupted-table refusals. `sessions.json` contains the public-session results. The other logs are the corresponding unedited gate transcripts. The integrated-gate note in the extension ledger was completed after this successful run; its executable source bindings and theorem contracts were unchanged.

Reproduce from the repository root:

```sh
python tools/check_observation_runtime.py --require-ledger --log-dir check-logs/observation-runtime
```

Environment installation and downloading the pinned build cache preceded the measured per-model opening. Timing observations are host-specific. The independent retained-execution benchmark is in `evidence/observation_runtime_benchmark.json`; it does not include kernel opening.
