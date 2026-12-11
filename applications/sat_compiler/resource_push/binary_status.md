# Binary source implication proof status

This file records the `BinaryImplication` certificate/reader layer. The later
[binary_acquisition_status.md](binary_acquisition_status.md) records the
additional constructed Warshall table, which removes the external closure
premise in `BinaryAcquisition.acquired_source_sat_iff`. The host Python
implementation remains separately tested rather than kernel-extracted.

## Main result

`lean/BinaryImplication.lean` proves an actual-source binary-CNF criterion with
an explicit canonical valuation. For a source formula `F`, a certified exact
implication table `R`, and source clause lengths at most two:

`Satisfiable F ↔ [] ∉ F ∧ NoContradiction R literalOpposite`.

The right-hand consistency test forbids a literal and its complement being
mutually reachable. The theorem handles unit clauses and empty clauses
explicitly. Source duplicate literals and tautologies are permitted. It does
not assume satisfiability, a target assignment, or an externally supplied
topological order.

## Acquired rank and explicit witness

There are `m = 2*n` literal indices. Positive variable `i` has index `i`;
negative variable `i` has index `n+i`. Decoding and complementation are proved
inverse/involutive.

For each literal index `a`, the finite closure table determines:

- `predecessors R a = {u | R u a}`;
- `component R a = {u | R u a ∧ R a u}`;
- `representative R reflexive a`, the minimum literal index in that component;
- `rank R reflexive a = m * |predecessors R a| + representative(a)`.

The code writes the multiplication in the equivalent order
`|predecessors R a| * m`. A literal is chosen true precisely when its
complement has strictly smaller rank. The source valuation is the chosen truth
of each positive literal.

The ranking is proved monotone on reachability. If `R a b` and the predecessor
cardinalities agree, the predecessor sets agree, so `R b a` and both component
representatives agree. If the cardinalities differ, the primary key dominates
the secondary index. Equality of ranks implies equal representatives via
reduction modulo `m`, hence mutual reachability. Therefore consistency makes
complementary ranks unequal. Contrapositive reversal of implication paths then
proves that the chosen truth set is implication-closed and has exactly one of
each complementary pair.

Every rank is strictly less than `m*(m+1)`. This is an explicit numeric bound;
it avoids exponentially large binary subset encodings. Rank acquisition scans
finite predecessor/component rows. The formal module does not equate these
mathematical scans with an unproved host-machine clock.

## Actual source acquisition and reader

`clauseEdges` emits the source implications:

- a unit `[l]` emits `¬l → l`;
- a binary clause `[l,k]` emits both `¬l → k` and `¬k → l`;
- other clause lengths emit no edges and are treated by the separate
  `binaryCheck` and empty-clause gates.

`Edge F` means membership in this actual source-derived edge list. The module
proves that every source edge preserves truth under every source model and
that edge/path reversal under complementation is valid.

`ClosureCertificate F R` has four explicit obligations:

1. `R` is reflexive.
2. `R` is transitive.
3. Every actual source implication occurs in `R`.
4. Every edge asserted by `R` has an actual source implication path.

The first three obligations prove reachability completeness, while the fourth
proves soundness. `ClosureCertificate.exact` establishes that `R` is exactly
the reflexive-transitive closure of the actual source relation. Contrapositive
closure is derived from those obligations, not assumed independently.

The finite Boolean `tableCheck` additionally consumes explicit path lists. A
path list gives the successive vertices after its start. The empty list is
valid exactly when the start equals the finish. `pathCheck_spec` and
`pathValid_reach` prove this reader's source-path semantics.

`tableCheck` tests reflexivity, transitivity, source-edge inclusion, actual
path validity for every true table entry, and a length limit of `2*n` on every
supplied path. `tableCheck_sound` yields a `ClosureCertificate` and the checked
length limit. `checked_source_sat_iff` and `checked_canonical_model` connect
successful finite checks to the source criterion and the explicit source model.

The table proposer is separate from this reader. The Python implementation
acquires closure with BFS and independently replays closure with Warshall.
The Lean module does not claim a kernel proof of either host implementation or
the Warshall recurrence. Its exact guarantee is the source-edge/path table
certificate above. This distinction must remain visible in the assembled
end-to-end claim.

## Theorem inventory

| Declarations | Proved content |
| --- | --- |
| `component_nonempty`, `representative_mem` | Every reflexive component contains its literal, so the minimum is defined and belongs to it. |
| `component_eq_of_mutual`, `representative_eq_of_mutual`, `mutual_of_representative_eq` | Exact component representative behavior under mutual reachability. |
| `predecessors_subset`, `reverse_of_predecessor_card_eq` | Reachability makes predecessor sets monotone; equality of finite cardinalities forces reverse reachability. |
| `rank_mono`, `rank_mod`, `mutual_of_rank_eq`, `rank_bound` | Acquired ranking correctness and polynomial numeric range. |
| `chosen_closed`, `chosen_opposite` | The chosen truth predicate is implication-closed and complementary. |
| `canonicalTruth_opposite`, `canonicalTruth_closed`, `noContradiction_iff_truth` | Computed Boolean truth and the exact finite implication criterion. |
| `decode_literalCode`, `literalCode_decode`, `literalOpposite_involution` | Exact source-literal indexing. |
| `truth_literal_iff` | The literal truth table yields a consistent source-variable valuation. |
| `binaryCheck_spec`, `unit_edge`, `binary_edge_left`, `binary_edge_right` | Source syntax and actual implication extraction. |
| `edge_reverse`, `edge_truth`, `path_reverse`, `path_truth` | Source-derived implication and path semantics. |
| `ClosureCertificate.complete`, `.exact`, `.reverse` | Certified tables are exactly the source closure. |
| `satisfies_of_closedTruth`, `canonicalAssignment_satisfies` | Closed complementary truth satisfies every acquired source binary clause. |
| `source_model_noContradiction`, `source_sat_iff` | Converse and full source SAT equivalence. |
| `pathCheck_spec`, `pathValid_reach`, `tableCheck_sound` | Sound finite reader for actual source paths and table properties. |
| `checked_source_sat_iff`, `checked_canonical_model` | Source results from successful finite reader checks. |
| `totalPathVertices_bound`, `checked_paths_size` | Accepted path data contain at most `m³` materialized vertex entries. |
| `inspectionWork_bound` | Polynomial bound for the declared finite inspection schedule, conditional on its checked path-size gate. |

## Cost scope

With `m` literal indices and `e` materialized source implication edges, the
declared schedule `inspectionWork` is

`m³ + m² + (m² + pathVertices) * (e + 1)`.

It charges transitivity triples, endpoint pairs, and a linear source-edge scan
for each endpoint-pair inclusion test and each path step. The checked bound
`pathVertices ≤ m³` gives the explicit polynomial expression in
`inspectionWork_bound`. This is a finite inspection schedule and certificate
size theorem. It is not asserted to be the exact clock of Lean `decide`, Python
BFS/Warshall, or the repository's machine model. Any such runtime bridge must
separately connect its actual operations to the schedule or provide its own
counted program proof.

The module does not prove that every arbitrary supplied path collection is
small. It checks the length bound, rejecting larger data. It also does not
prove the proposer always produces accepted paths; that is the separate
acquisition algorithm obligation. No universal bound on general SAT search or
on the number of retained resource states is inferred from this binary result.

## Positive and negative controls

`lean/BinaryControls.lean` proves source controls for a forced positive unit,
opposite units (UNSAT), an empty clause (UNSAT), a tautology, and a coupled
two-variable binary formula. The coupled example has nontrivial components and
multi-edge source paths; the canonical assignment is explicitly proved to set
both variables true.

Five deliberately false files in `controls/binary_*.lean` test omission of a
unit implication, invented reachability, reversed rank comparison, ignoring
an empty clause, and ignoring an opposite-literal cycle. The runner accepts
only failures where Lean `decide` reports that the finite proposition is false.

`lean/BinaryAxiomAudit.lean` prints the axioms of the major source, reader, rank,
size, and positive-control declarations. Positive modules contain no `sorry`,
`admit`, `native_decide`, or custom axioms. The log is
`evidence/BinaryAxiomAudit.log`; standalone compilation logs and
`evidence/binary_negative_controls.json` accompany the sources.
