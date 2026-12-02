# Observation runtime verification

The full runtime gate passed with the pinned Lean 4.19.0 toolchain and locked Mathlib dependencies. It checked the preserved release and historical proof index, audited all seven new theorem types and allowed axioms, replayed 664 imported project declarations in a fresh kernel environment, and ran the exact runtime and session suites.

The [gate report](summary.json) binds the reviewed ledger and source files to their actual SHA-256 digests. It includes the elaborated theorem types, allowed axioms and phase timings. The [session results](sessions.json) record the source and table digests, ground-query checks and four corrupted-table refusals. The [workflow](../../.github/workflows/observation-runtime.yml) publishes the full gate transcripts for each checked commit.

## Reproduce the check

```sh
python tools/check_observation_runtime.py --require-ledger --log-dir check-logs/observation-runtime
```

The initial model-opening measurements used installed dependencies and a populated build cache. The retained-query benchmark measures repeated execution after opening the model. [Original opening measurements](https://github.com/AcidicSwords/structural-mathematics/blob/5b5e9182a2b6f11f77b03e402647d00e5201ec77/verification/observation-runtime/summary.json) · [Retained-query benchmark](../../evidence/observation_runtime_benchmark.json)
