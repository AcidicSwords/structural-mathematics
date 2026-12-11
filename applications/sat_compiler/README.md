# Source-acquired SAT compiler

This is the current continuation of the repository's SI.27 SAT work. Start with
[the current mathematical report](CURRENT_RESEARCH.md), then
[the theorem and hypothesis index](THEOREM_INDEX.json). The earlier
[matching and exact-boundary checkpoint](CHECKPOINT_MATCHING_BOUNDARY.md) is
retained with its own source-bound evidence.

## Current result

The default compiler acquires exact minimal guards from every actual source
candidate and checks resource remapping with reservations for lost coverage.
Every discarded candidate has a direct certificate to a retained state. A
complete binary-CNF source receiver runs before occurrence translation. Its
finite implication table is constructed and proved correct in Lean.

The complete Lean 4.36 source has **3,424 audited named theorem endpoints**,
including **214 new endpoints in nine modules**, and **62 semantic false
controls**. Exact status, hashes and axioms are in
[the current receipt](evidence/current/consolidation_receipt.json).
The preceding [Hall/profile checkpoint](CHECKPOINT_HALL_PROFILE.md) and
matching/boundary checkpoint are retained. The immutable release and its
Lean 4.19 project retain their own evidence.

The new remapping collapses the previous private-witness raw frontier to width
one. A different no-pure occurrence family still requires exponentially many
same-suffix representatives; the binary source receiver solves that family
before constructing its frontier. These are separately documented results.

[AcquisitionBudget.lean](resource_push/lean/AcquisitionBudget.lean) proves an
exact P-versus-NP equivalence using one actual machine and polynomial global
potential/credit bounds. It does not supply that budget for arbitrary CNF.
The current Python cost is polynomial in the input and acquired trace; its
conservative worst-case bound includes hash-collision overhead. Existence,
counts, exterior goals, event counters and bit-machine time remain distinct.

## Entry points

| Purpose | File |
|---|---|
| Exact source guards, remapping, direct pruning and reader | [guard_frontier.py](resource_push/guard_frontier.py) |
| Binary-CNF source receiver and independent reader | [binary_source.py](resource_push/binary_source.py) |
| Constructed exact source implication table | [BinaryAcquisition.lean](resource_push/lean/BinaryAcquisition.lean) |
| Implementation and full bit-cost review | [RESOURCE_IMPLEMENTATION.md](resource_push/RESOURCE_IMPLEMENTATION.md), [COST_REVIEW.md](resource_push/COST_REVIEW.md) |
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

The `resource_push/lean`, `hall_push/lean`, `hall_push/boundary`, and `formal/checkpoint_sources`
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
against the original source. An UNSAT result requires the source-binary
contradiction receipt or the source-bound pure trace, component partition,
complete frontier coverage and terminal matching rejections. Work counters name selected events; the report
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
