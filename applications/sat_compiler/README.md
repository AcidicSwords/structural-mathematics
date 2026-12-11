# Source-acquired SAT compiler

This is the current continuation of the repository's SI.27 SAT work. Start with
[the current mathematical report](CURRENT_RESEARCH.md), then
[the theorem and hypothesis index](THEOREM_INDEX.json). The earlier
[matching and exact-boundary checkpoint](CHECKPOINT_MATCHING_BOUNDARY.md) is
retained with its own source-bound evidence.

## Current result

The current continuation audits the **full binary Cook-machine P-versus-NP
statement** and adds three precise ingredients:

- A requested source-fiber witness transport exists exactly when the original
  CNF is satisfiable, even though every positive finite-domain instance has a
  constant output-word representation. Its actual binary source expansion has
  a proved linear length bound.
- Balanced exact composition has a polynomial total charged-work bound under
  fixed-factor additive representation growth, polynomial local work, and a
  separately exact polynomial existence readout.
- Every finite CNF has a linear-size balanced schedule with True padding. The
  theorem retains all representation and runtime hypotheses on that schedule.

**No proof of P = NP or P ≠ NP is asserted.** The construction of uniform,
physically realized operations satisfying the global hypotheses remains open.
Ordinary CNF syntax already has compact exact conjunction; its existential
readout is SAT. The new theorem does not supply that missing efficient readout.

The complete Lean 4.36 source has **3,478 audited named theorem endpoints**,
including **54 new endpoints in four modules**, and **66 semantic false
controls**. Every complete-source proof body was freshly compiled and every
listed endpoint's transitive axioms audited. See
[the current receipt](evidence/current/consolidation_receipt.json),
[the independent statement review](resolution_push/REPRESENTATION_FIDELITY_REVIEW.md),
and [the full report](CURRENT_RESEARCH.md).

The prior source-acquired compiler is unchanged. It acquires minimal guards
from actual source candidates, checks resource remapping with reservations for
lost coverage, keeps direct discard certificates, and runs a complete binary-CNF
source receiver before occurrence translation. Its
[resource/guard checkpoint](CHECKPOINT_RESOURCE_GUARDS.md),
[Hall/profile checkpoint](CHECKPOINT_HALL_PROFILE.md), and
[matching/boundary checkpoint](CHECKPOINT_MATCHING_BOUNDARY.md) retain their
own proof and executable evidence. Existence, counting, exterior goals,
abstract charges and physical machine time remain separate.

## Entry points

| Purpose | File |
|---|---|
| Exact checking-relation target and machine quantifiers | [MachineQuantifiers.lean](resolution_push/lean/MachineQuantifiers.lean) |
| Requested witness transport and binary source lengths | [WitnessTransportAcquisition.lean](resolution_push/lean/WitnessTransportAcquisition.lean) |
| Global representation growth and charged composition | [BalancedClosureGrowth.lean](resolution_push/lean/BalancedClosureGrowth.lean) |
| Every-CNF coverage and conditional polynomial bound | [BalancedCNFComposition.lean](resolution_push/lean/BalancedCNFComposition.lean) |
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

The `resolution_push/lean`, `resource_push/lean`, `hall_push/lean`, `hall_push/boundary`, and `formal/checkpoint_sources`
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
recorded here rebuilt the relevant PvsNP import targets from their pinned
source using pinned cached Mathlib dependencies. It does not claim a fresh
compilation of every Mathlib dependency.

The Python code is independently checked against finite exact semantics. It is
not claimed to be extracted from Lean or to carry a kernel proof of its entire
interpreter and runtime. The formal and executable scopes are listed separately
in the current report and theorem index.
