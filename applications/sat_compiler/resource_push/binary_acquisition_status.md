# Constructed finite binary implication closure

`lean/BinaryAcquisition.lean` imports `BinaryImplication` and constructs the
source closure table. It compiles under the pinned Lean executable with
`-DwarningAsError=true`. No previously frozen guard module was modified.

## Materialized acquisition

`Table m` is `Vector (Vector Bool m) m`. Initialization materializes the diagonal
and actual input edges. Each `update middle table` uses two `Vector.ofFn`
constructions to materialize a fresh Boolean m-by-m table. The readback theorem
proves the exact recurrence

`new[a,b] = old[a,b] || (old[a,middle] && old[middle,b])`.

The forward accumulator `run` carries this concrete table through
`List.finRange m`. The representation therefore does not encode each successive
relation as an unevaluated nested lambda referring to the previous recurrence.

## Correctness invariant

`ClosedAt table v` states that the current relation composes through middle
vertex v. An update establishes this property for its own middle vertex and
preserves it for every earlier middle. Thus the final table is transitive after
all m vertices have been processed. Initialization and update preserve
reflexivity and source-edge inclusion. An independent induction maps every true
table entry to actual reflexive-transitive source reachability.

`acquired_exact` proves the resulting finite table is exactly
`Relation.ReflTransGen edge`. This argument does not assume an external closure
table, a topological order, a satisfying assignment, or proposed paths.

## Closed source receiver

`sourceTable F` acquires the closure of the actual `BinaryImplication.Edge F`.
`sourceCertificate F` constructs all four fields of `ClosureCertificate`.

`acquired_source_sat_iff` instantiates the existing binary source theorem:

`Satisfiable F ↔ [] ∉ F ∧ NoContradiction (Reach (sourceTable F)) literalOpposite`.

Its remaining source hypothesis is `Binary F`; the empty-clause and
opposite-reachability tests are conclusions on the right side. There is no
externally supplied closure-certificate premise. `acquiredAssignment F`
constructs the canonical assignment, and `acquired_assignment_satisfies`
proves it satisfies the source whenever these acquired tests pass.

## Exact schedule count and scope

The explicit row/column schedule has m² cells. The update schedule traverses
that cell list once for each vertex in `List.finRange m`, so its length is
exactly m³. Including initial table cells gives m² + m³.

These are schedule cardinalities for the materialized finite algorithm.
Source-edge lookup, vector access/allocation, arithmetic, compiler execution,
and bit-machine simulation require their own cost models. No equality with
Python counters or with the actual-machine `SourceTrace` clock is asserted.
The construction closes the source reachability premise of the binary
receiver; it supplies no new universal frontier bound.

Compilation and axiom evidence are retained in `evidence/BinaryAcquisition.log`,
`evidence/BinaryAcquisitionAudit.log`, and `evidence/binary_acquisition_receipt.json`.
