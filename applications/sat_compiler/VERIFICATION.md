# Verification of the current SAT continuation

## Executed result

- The complete `formal/SATFormal.lean` compiled with Lean 4.36.0 and warnings
  treated as errors. Its SHA-256 is
  `1becb61a4af8dd76ff659a4e6e85cd072d631dba2ead722067f5b6d298dc1774`.
- All **3,210 named theorem endpoints** passed the exact endpoint/axiom audit.
  The union is `propext`, `Classical.choice`, and `Quot.sound`. The source scan
  rejects admissions, custom axioms and `native_decide` in project proof code.
- The **157 new endpoints in 13 modules** also have fresh individual-module
  receipts and a retained exact-signature audit.
- All **45 semantic false controls** were freshly rejected against the complete
  current compiled module for the intended false-proposition reason.
- All **12 executable suites** passed from a temporary copy of the repository
  staging tree. Their exact code hashes and outputs are in the Python receipt.
- The repository's immutable release, catalog bindings and exact certificate
  preflight passed. Its historical Lean 4.19 project was not rebuilt by this
  isolated Lean 4.36 continuation.

## Evidence

| Evidence | Contents |
|---|---|
| `evidence/current/consolidation_receipt.json` | Current complete source/compiled hashes, all endpoint axioms and scope |
| `evidence/current/signatures.log` | Exact types of all new named endpoints |
| `evidence/current/semantic_replay.json` | Fresh rejection output and source hash for every one of the 45 controls |
| `evidence/current/python_replay.json` | Fresh results from all 12 executable suites and binding of their Python sources |
| `evidence/current/lean/hall_receipt.json` | 75 Hall/learning/completed-profile endpoints and seven false controls |
| `evidence/current/boundary/dominance_receipt.json` | 63 repair, twin, pure-substitution and sequence endpoints; nine controls |
| `evidence/current/boundary/prefix_receipt.json` | 19 prefix-transition/simulation endpoints; four controls |
| `evidence/current/theory/frontier_review_checks.json` | Raw frontier counterexample, actual occurrence-core coordinates and lawful preprocessing |
| `MANIFEST.json` | Exact current source/evidence inventory used by the portable verifier |

During consolidation, an implicit bounded-list decision-procedure search failed
in the combined environment although its standalone module compiled. It was
replaced by explicit composition of the same constructive finite decisions.
No proposition, receiver condition or theorem hypothesis changed. The original
failure and its successful integration regression are retained separately.
The current audit prioritizes the current compiled directory, preventing an
older module with the same name from satisfying an import.

The complete proof body was freshly compiled before the final local-path audit.
Its receipt leaves the build-duration field unset because that audit reused the
just-completed compiled object after correcting the import path; this is not a
claim of an unexecuted build. The source and compiled-object hashes are bound.

The formal layer establishes the mathematical semantic laws. The Python
producers/readers and their complete bit costs have separate finite tests and
written arguments. No universal polynomial acquisition bound or P versus NP
resolution is certified by these receipts.
