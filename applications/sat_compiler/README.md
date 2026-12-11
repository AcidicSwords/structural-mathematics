# Source-acquired SAT compiler

This is the current continuation of the repository's SI.27 SAT work. Start with
[the current mathematical report](CURRENT_RESEARCH.md), then
[the theorem and hypothesis index](THEOREM_INDEX.json). The earlier
[matching and exact-boundary checkpoint](CHECKPOINT_MATCHING_BOUNDARY.md) is
retained with its own source-bound evidence.

## Current result

The compiler now supports source-checked Hall clause learning, explicit parameter
DPLL and refutation reading, exchange/pure parameter elimination, exact weighted
pin-profile acquisition, and an existence-preserving profile frontier whose
simulation is closed under future pin choices. The universal CNF route acquires
its structure from the actual translated source, composes independent full
incidence components, and reconstructs a witness to the original CNF.

The complete Lean 4.36 source has **3,210 audited theorem endpoints**; this
continuation adds 157 across 13 modules. Exact executed status, hashes, standard
axioms and signatures are in [the current receipt](evidence/current/consolidation_receipt.json).
The app includes 45 semantic false controls: 25 from the recovered checkpoint
and 20 new controls. The immutable repository release and its Lean 4.19 project
retain their separate evidence.

There is no claimed uniform polynomial total SAT bound. The documented complete
cost includes the acquired frontier size, candidate comparisons, all parameter
search work, certificate readout, bit storage and reconstruction. The report
contains both a polynomial width-two family and a counterexample to a universal
width bound for the raw dominance order.

## Entry points

| Purpose | File |
|---|---|
| Complete valid-CNF route with reconstruction | [compiler_frontier.py](hall_push/compiler_frontier.py) |
| Existence frontier and independent reader | [profile_frontier.py](hall_push/profile_frontier.py) |
| Exact weighted profile acquisition | [profile_dp.py](hall_push/profile_dp.py) |
| Hall clauses, explicit DPLL, and refutation reader | [hall_learning.py](hall_push/theory/hall_learning.py) |
| Completed-profile transport and conditional equality | [pin_profiles.py](hall_push/theory/pin_profiles.py) |
| Pure, dominance, and twin source elimination | [parameter_elimination.py](hall_push/boundary/parameter_elimination.py) |
| Preceding symbolic matching acquisition | [symbolic_matching.py](matching_extension/theory/symbolic_matching.py) |
| Preceding exact boundary elimination | [acquired_boundary.py](matching_extension/compiler/acquired_boundary.py) |
| Complete formal source | [SATFormal.lean](formal/SATFormal.lean) |
| New exact signatures | [signatures.log](evidence/current/signatures.log) |
| Source and dependency provenance | [PROVENANCE.json](PROVENANCE.json) |

The `hall_push/lean`, `hall_push/boundary`, and `formal/checkpoint_sources`
Lean files retain the modular proof sources for navigation and provenance.
The build target is `formal/SATFormal.lean`, which assembles their declarations
with the complete preceding foundation and preserves the stated namespaces.
The standard-library Hall theorem is the sole separately redistributed
upstream module; its Apache 2.0 license and authorship header are retained.
PvsNP and Mathlib are referenced by pinned upstream revisions.

## Run a source example

From this application directory:

```bash
python3 - <<'PY'
import sys
sys.path.insert(0, 'hall_push')
from compiler_frontier import solve_cnf, verify_result

formula = ((1, 2), (-1, 2), (1, -2))
result = solve_cnf(formula)
assert verify_result(formula, result)
print(result.status, result.values)
print(result.operations)
PY
```

Input literals are nonzero signed integers. A returned SAT witness is checked
against the original source. An UNSAT result is accepted only through the
source-bound pure trace, component partition, profile coverage and terminal
matching rejection certificates. Work counters name selected events; the report
states the additional polynomial source/bit overhead.

## Replay

Verify every recorded source/evidence digest without regenerating evidence:

```bash
python3 applications/sat_compiler/verify.py
```

Freshly replay all executable suites in an isolated temporary copy:

```bash
python3 applications/sat_compiler/verify.py --python --output /tmp/sat-python-replay.json
```

For a fresh whole-source kernel check using an existing pinned dependency
closure, supply Lean 4.36.0 and each compiled dependency directory:

```bash
python3 applications/sat_compiler/verify.py \
  --lean /path/to/lean-4.36.0/bin/lean \
  --dependency-path /path/to/pvsnp/build/lib/lean \
  --dependency-path /path/to/mathlib/build/lib/lean \
  --dependency-path /path/to/batteries/build/lib/lean \
  --output /tmp/sat-kernel-replay.json
```

Additional Mathlib dependencies may require further `--dependency-path` entries.
The replay builds HallFinite and the complete source in a fresh directory,
audits exactly the manifest's endpoint set and reruns all semantic false controls.
Only import directives in controls are redirected to the consolidated module;
their false propositions and attempted proofs are retained verbatim. Supplied
compiled dependencies are not described as freshly rebuilt by this command.

For a clean dependency acquisition, the separate `formal/lean-toolchain` and
`formal/lakefile.toml` pin Lean and the PvsNP dependency. Run the normal Lake
dependency setup and build inside that directory. The fresh whole-source replay
recorded here uses the existing pinned compiled closure; it does not claim a
fresh network bootstrap of every upstream dependency.

The Python code is independently checked against finite exact semantics. It is
not claimed to be extracted from Lean or to carry a kernel proof of its entire
interpreter and runtime. The formal and executable scopes are listed separately
in the current report and theorem index.
