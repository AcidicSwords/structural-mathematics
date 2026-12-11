# Verification of the current SAT continuation

## Executed formal result

- The complete formal/SATFormal.lean compiled freshly with Lean 4.36.0, one
  worker, and warnings treated as errors. Source SHA-256:
  **9a01af4d84b5d098f1b45bea3e2416086088dd99c963c0b015537d4f7d165834**.
- All **3,424 named theorem endpoints** passed the exact endpoint/axiom audit.
  The union is propext, Classical.choice and Quot.sound. Project proof sources
  contain no admissions, custom axioms or native proof oracles.
- The **214 new endpoints in nine modules** compiled independently and in the
  complete source, with exact signatures retained.
- All **62 semantic false controls** rejected against the freshly compiled
  module for the intended false-proposition reason. Missing setup, unknown
  names or missing decision instances do not count as semantic rejections.
- The immutable release and repository preflight are checked separately. The
  historical Lean 4.19 project is not rebuilt by this isolated Lean 4.36
  continuation; its previous evidence retains its own scope.

## Executable scope

All twelve inherited suites passed unchanged from complete temporary copies.
The current manifest adds the resource frontier, binary source, bounded
experiments, independent review and source-encoding regression, for **seventeen
executable suite entry points**. The final replay runs them in an isolated
complete application copy.

The suites include exhaustive finite source/frame/prefix checks, direct suffix
semantics, binary positive/negative/empty/unit/duplicate/tautological sources,
and original-CNF comparisons covering both source dispatches. Mutations test
binding, candidate completeness, direct pruning, full negative coverage and
unrequested goals. The 20,001-bit variable-label regression checks exact
source binding without changing the interpreter-wide decimal limit.

Raw frontier acquisition in the regular adverse-family experiment stops at
m=2. The earlier m=3 diagnostic remains separate and is not silently rerun or
relabeled as a current-version runtime measurement.

## Evidence

| Evidence | Scope |
|---|---|
| evidence/current/consolidation_receipt.json | Complete source/compiled hashes and every endpoint axiom set |
| evidence/current/build.log | Actual full-source build output; clean success is empty |
| evidence/current/signatures.log | Exact types of all 214 new endpoints |
| evidence/current/semantic_replay.json | Intended rejection of all 62 controls |
| evidence/current/module logs and scoped receipts | Standalone proof checks |
| evidence/current/python_replay.json | Final seventeen-suite replay from a temporary copy |
| evidence/current/python_input_manifest.json | Exact manifest used for that replay, before recording its outputs |
| resource_push/evidence/*checks.json | New executable cases, source bindings and mutations |
| resource_push/evidence/inherited_python_replay.json | Earlier twelve-suite snapshot with its actual source hashes |
| resource_push/evidence/resource_experiments.json | Private-family collapse and occurrence-adversary coordinates |
| resource_push/evidence/equality_chain_m3_diagnostic.json | Earlier single larger diagnostic, separately scoped |
| resource_push/INDEPENDENT_REVIEW.md | Source, direct-pruning and actual-machine ledger review |
| resource_push/COST_REVIEW.md | Bit-cost review including worst-case hash collisions |
| evidence/hall_checkpoint/ | Preceding 3,210-endpoint checkpoint |
| MANIFEST.json | Current source/evidence digests and portable replay inventory |

## Trust and complexity boundary

The materialized Warshall construction and its exact source theorem are
kernel-checked. Its m²+m³ table-cell schedule is proved; that schedule is not
identified with Python or Turing-machine time. The Python BFS producer and
independent Warshall reader are separately tested programs, not claimed to
be extracted from Lean.

The actual-machine ledger theorem requires real execution segments and one
polynomial bound on initial potential plus all credits, for every encoded
source word. It is an exact P-versus-NP reformulation with an uninstantiated
global budget. Event counters cannot discharge those hypotheses.

The current code's conservative worst-case bound includes layer-local hash
collisions: O(N^6 (1 + sum_i C_i^4 + T)). Quadratic pair-acquisition counts
are not reported as unconditional quadratic dictionary runtime. No universal
polynomial frontier bound or P-versus-NP resolution has been established.

Dependency sources are pinned in PROVENANCE.json and formal/lakefile.toml.
This complete build reuses that pinned compiled closure; it does not claim a
fresh network rebuild of every upstream library. The fresh current audit
directory is first on its import path.
