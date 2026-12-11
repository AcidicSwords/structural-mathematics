# Source-acquired SAT compiler

Start with [the current mathematical report](CURRENT_RESEARCH.md) and
[the theorem and hypothesis index](THEOREM_INDEX.json). Historical checkpoints
retain their original source-bound evidence.

## Current result

**No proof of P = NP or P ≠ NP is asserted.** The new continuation proves
exact decision interfaces and actual finite graph allocation, while retaining
the unresolved uniform polynomial readout.

- An original finite-alphabet machine construction preserves every physical
tick. For each finite alphabet with at least two symbols, it proves the exact
uniform signed-zero clock criterion equivalent to the pinned binary P=NP
target, and its unrestricted machine/clock negation.
- Typed finite programs built from the signed matching dictionary compile to
actual graphs. Their graph partitions equal their full Boolean wire
contractions. Open boundary signatures and legal closing of two free ports
are proved, including cycles and pre-existing edges.
- Nonnegative continuation preserves zero exactly through support. Arbitrary
signed continuation instead determines a projective signature. Compact
matching selectors and source-derived counterexamples verify the distinction.
- The source-dependent modulus `12*2^(N+1)+1` has at most `N+5` bits and
preserves source zero exactly. Integer denominator clearing gives a lawful
finite-ring matching evaluation bridge; no fast evaluator is assumed.
The resolving target needs only the zero/nonzero answer, not the full residue
that would also reveal the model count.
- A constructive CNF padding multiplies every source count by a chosen
positive modulus while preserving SAT. The added literal count is at most
quadratic in that modulus's bit length. Fixed residue-only readouts therefore fail.

The previous all-input theorem remains:

\[
\operatorname{wordNetwork}(w)\ne0\iff w\in\mathrm{PvsNP.CNFSAT},
\]

with structural budgets `31|w|+1` cells and `122|w|+2` local vertices.
Malformed words receive zero. Exact finite model counts include the declared
unused variables; all physical port assignments are included.

The complete source now has **3,819 audited named endpoints**, including
**180 new endpoints in 15 modules**, with **76 semantic false controls**.
Every complete-source proof body was freshly compiled using the pinned
Lean 4.36.0 dependency closure. See [the receipt](evidence/current/consolidation_receipt.json),
[the independent review](decision_push/INDEPENDENT_FIDELITY_REVIEW.md), and
[the full report](CURRENT_RESEARCH.md).

The remaining source representation obligation is a source-CNF-to-typed-program
constructor and its incidence/summation correspondence to `wordNetwork`,
followed by a physical construction cost proof. The universal polynomial zero
evaluator or unrestricted all-machine separation is also unproved. No graph,
linear-interface, counting, or arithmetic-circuit restriction is substituted
for that target.

## Entry points

| Purpose | File |
|---|---|
| Exact finite-alphabet physical machine target | [AlphabetProjection.lean](decision_push/lean/AlphabetProjection.lean) |
| Actual typed graph allocation and data bounds | [AllocatedGraphNetwork.lean](decision_push/lean/AllocatedGraphNetwork.lean) |
| Open signatures and exact free-port closing | [OpenGraphNetwork.lean](decision_push/lean/OpenGraphNetwork.lean) |
| Exact support and projective continuation quotients | [ContextualZero.lean](decision_push/lean/ContextualZero.lean) |
| Compact matching discriminators and source profiles | [SparseContinuation.lean](decision_push/lean/SparseContinuation.lean), [SourceProfileDistinction.lean](decision_push/lean/SourceProfileDistinction.lean) |
| Explicit modular precision and count-spectrum padding | [ModularReadout.lean](decision_push/lean/ModularReadout.lean), [ExactCountSpectrum.lean](decision_push/lean/ExactCountSpectrum.lean), [ModularPadding.lean](decision_push/lean/ModularPadding.lean) |
| Integer clearing and actual allocated-program residue semantics | [MatchingModularArithmetic.lean](decision_push/lean/MatchingModularArithmetic.lean), [AllocatedModularReadout.lean](decision_push/lean/AllocatedModularReadout.lean) |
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

The preceding compiler and its 18 executable suites are unchanged. The new
continuation adds a separate selector-graph replay. The
[signed-representation checkpoint](CHECKPOINT_SIGNED_REPRESENTATION.md),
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
