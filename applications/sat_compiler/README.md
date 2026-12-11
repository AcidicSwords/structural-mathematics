# Source-acquired SAT compiler

Start with [the current mathematical report](CURRENT_RESEARCH.md) and
[the theorem and hypothesis index](THEOREM_INDEX.json). Historical checkpoints
retain their original source-bound evidence.

## Current result

The signed matching continuation proves a concrete representation for **every
binary CNFSAT input word**:

\[
\operatorname{wordNetwork}(w)\ne0\iff w\in\mathrm{PvsNP.CNFSAT},
\]

with structural budgets `31|w|+1` local matching cells and `122|w|+2` local
gadget vertices.
Malformed words receive zero. The tensor contraction includes all physical port
states; inconsistent states are eliminated by proved copy and transport laws.
For finite CNF it preserves the exact number of models.

The construction follows a checked distinction:

- Ordinary matching existence cannot realize exactly two antipodal boundary
  states on more than two ports. The exchange law is derived from matchings and
  connected to Mathlib's actual graph definition.
- An explicit six-vertex signed rational matching sum realizes exact EQ4.
  Equality, negation and clause gadgets then assemble into the complete tensor
  construction. A signed sum can be zero while ordinary matchings exist.
- Exact graph gluing is proved through arbitrary cyclic, port-disjoint
  interfaces. The proof retains the graph partition, cross-edge and wire
  hypotheses. Its subset expansion is not an efficient evaluator.
- No common invertible rational 2-by-2 basis makes both the dual EQ4 and the
  actual full OR3 signature satisfy the required matchgate conditions.
- A compact supplied machine-history generator can still carry the original
  unsatisfiability question in its global transition-validity obligation.

**No proof of P = NP or P ≠ NP is asserted.** A uniform polynomial nonzero
readout for the translated family remains unproved. The formal tensor counts
are structural description bounds, not physical runtime bounds. Generic graph
gluing and complete tensor semantics are proved layers; a single kernel theorem
identifying the concrete Python vertex allocator with that tensor construction
has not been supplied.

The complete Lean 4.36 source has **3,639 audited named endpoints**,
including **161 new endpoints in 13 modules**, and
**70 semantic false controls**. Every complete-source proof body was
freshly compiled; every listed endpoint's transitive axioms were audited. See
[the executed receipt](evidence/current/consolidation_receipt.json),
[the independent fidelity review](forcing_push/FINAL_FIDELITY_REVIEW.md),
[the source compiler review](forcing_push/SIGNED_COMPILER_REVIEW.md), and
[the current report](CURRENT_RESEARCH.md).

## Entry points

| Purpose | File |
|---|---|
| Exact binary source semantics and linear description bounds | [SignedSourceAdapter.lean](forcing_push/lean/SignedSourceAdapter.lean) |
| Full physical-port network for every finite CNF | [SignedCNFTensorNetwork.lean](forcing_push/lean/SignedCNFTensorNetwork.lean) |
| Copy, transport and finite clause programs | [SignedTensorAssembly.lean](forcing_push/lean/SignedTensorAssembly.lean), [SignedFactorNetwork.lean](forcing_push/lean/SignedFactorNetwork.lean) |
| Actual graph composition, including cycles | [SignedGraphGluing.lean](forcing_push/lean/SignedGraphGluing.lean) |
| Constructive signed equality and clause tables | [SignedMatchingEscape.lean](forcing_push/lean/SignedMatchingEscape.lean), [SignedClauseGadgets.lean](forcing_push/lean/SignedClauseGadgets.lean) |
| Actual matching exchange and Mathlib adapter | [MatchingFanout.lean](forcing_push/lean/MatchingFanout.lean), [MatchingFanoutGraph.lean](forcing_push/lean/MatchingFanoutGraph.lean) |
| Nonnegative support faithfulness and signed cancellation | [SignedMatchingSoundness.lean](forcing_push/lean/SignedMatchingSoundness.lean) |
| Common-basis and Pfaffian discriminators | [PinnedBasisObstruction.lean](forcing_push/lean/PinnedBasisObstruction.lean), [SignedReadoutDiscriminator.lean](forcing_push/lean/SignedReadoutDiscriminator.lean) |
| Succinct histories and exact physical transition validity | [SuccinctTraceValidity.lean](forcing_push/lean/SuccinctTraceValidity.lean) |
| Concrete signed graph compiler and exact small-instance reference | [signed_graph.py](forcing_push/signed_graph.py), [test_signed_graph.py](forcing_push/test_signed_graph.py) |
| Actual machine target and uniform quantifiers | [MachineQuantifiers.lean](resolution_push/lean/MachineQuantifiers.lean) |
| Complete formal source and new signatures | [SATFormal.lean](formal/SATFormal.lean), [signatures.log](evidence/current/signatures.log) |
| Dependency and source provenance | [PROVENANCE.json](PROVENANCE.json) |

## Construct and inspect a signed graph

From this application directory:

```bash
python3 - <<'PY_EXAMPLE'
import sys
sys.path.insert(0, 'forcing_push')
from signed_graph import Literal, compile_formula, exact_reference_partition

# Same signed-integer literal convention as the preceding compiler.
source = ((1, 2), (-1, 2), (1, -2))
compiled, original_names = compile_formula(
    [[Literal(abs(x), x < 0) for x in clause] for clause in source])
value, visited_states = exact_reference_partition(compiled.graph)
print('variables:', original_names)
print('vertices:', compiled.graph.vertex_count, 'edges:', len(compiled.graph.edges))
print('exact weighted partition:', value, 'reference states:', visited_states)
PY_EXAMPLE
```

The reference evaluator performs exact rational arithmetic and has no polynomial
runtime bound. Its state cap raises an exception and returns no answer. The
emitted compiler object retains base blocks, ports and wires so that its concrete
composition hypotheses can be inspected and checked. Finite verification and
the written Python correctness/size proof are separate from the Lean theorems.

## Retained compiler and checkpoints

The existing source-acquired solver and its 17 executable suites are unchanged.
The successor adds a separate signed graph compiler and its own suite. The
[uniform-composition checkpoint](CHECKPOINT_UNIFORM_COMPOSITION.md),
[resource/guard checkpoint](CHECKPOINT_RESOURCE_GUARDS.md),
[Hall/profile checkpoint](CHECKPOINT_HALL_PROFILE.md), and
[matching/boundary checkpoint](CHECKPOINT_MATCHING_BOUNDARY.md) retain the earlier
claims and evidence. Their respective source and runtime scopes remain explicit.

Modular Lean sources are retained for navigation and provenance. The build
target is `formal/SATFormal.lean`, which assembles their declarations with the
preceding foundation and preserves namespaces. The separately redistributed
Hall source retains its license; PvsNP and Mathlib are pinned upstream references.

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
dependency setup and build inside that directory. The preceding checkpoint rebuilt the relevant PvsNP import targets from
pinned source using pinned cached Mathlib dependencies. The current replay
freshly compiles every application proof body using that dependency closure;
it does not relabel those upstream dependencies as freshly rebuilt.

The Python code is independently checked against finite exact semantics. It is
not claimed to be extracted from Lean or to carry a kernel proof of its entire
interpreter and runtime. The formal and executable scopes are listed separately
in the current report and theorem index.
