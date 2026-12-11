> Research-stage review. This records independent inspection of the modular sources. The integrated complete-source replay and current scope are recorded in [the report](../CURRENT_RESEARCH.md) and [the receipt](../evidence/current/consolidation_receipt.json).

# Independent fidelity review: matching, bases, and signed escape

Reviewed by the lower-bound subtask. The reviewed sources are `matching/MatchingFanout.lean`, `matching/MatchingFanoutGraph.lean`, `lean/PinnedBasisObstruction.lean`, and `lean/SignedMatchingEscape.lean`. No edits to those sources were made in this review.

## Matching semantics and exchange

`Matchable E S` has the correct finite matching-existence semantics. Its constructors partition the *entire* finite vertex set `S` into disjoint two-element pairs, require distinct endpoints, and require each selected edge to satisfy `E`. Vertices outside `S` do not participate. The symmetry assumption appears explicitly in the exchange theorems; it is not silently supplied by the relation type.

The full symmetric-exchange conclusion updates both feasible supports by the same two-vertex toggle. The recursive proof follows alternating matching edges and removes vertices to obtain strict termination. I found no extra hypothesis asserting exchange and no surrogate circuit/matching assumption in the proof.

The added graph adapter makes the interpretation explicit in Mathlib: `Matchable G.Adj S` is equivalent to a `G.Subgraph` whose vertex set is exactly `S` and which satisfies `Subgraph.IsMatching`. This is a matching covering every retained vertex. It need not be a perfect matching of the ambient graph, because deleted boundary vertices and vertices outside `S` are intentionally excluded. That distinction is correct.

The boundary predicate means terminal *deletion*. All undeleted vertices, including every internal vertex, remain required. `no_equality_boundary_of_two_lt_card` rules out a direct gadget with precisely the empty and full terminal deletions feasible. The stronger `no_antipodal_boundary_of_two_lt_card` also permits independent Boolean complements of boundary wires, by ruling out the two antipodal deletion patterns `P` and `T \ P`. These are strong, unrestricted-in-gadget-size results for this representation convention.

They are not lower bounds on arbitrary SAT algorithms or on every possible global SAT-to-matching transformation. Nor do they automatically constrain the nonzero support of signed weighted sums. A matching can exist while its signed contributions cancel.

## Common basis and dual gluing

The basis algebra in `PinnedBasisObstruction` is correct.

For

\[
B=\begin{pmatrix}a&b\\c&d\end{pmatrix},
\qquad
C=\operatorname{adj}(B)^T
=\begin{pmatrix}d&-c\\-b&a\end{pmatrix},
\]

the proved contraction law is

\[
\langle Cx,By\rangle=\det(B)\langle x,y\rangle.
\]

Thus the equality side uses the dual basis, up to the explicitly nonzero scalar determinant. Applying `B` to both sides generally would not preserve contraction. The four-port formula `dualEq4` correctly evaluates the sum of the two transformed equality-support tensors at an output of Hamming weight `k`.

The two unary pin images are precisely the two columns `(a,c)` and `(b,d)`. Their parity-purity assumptions, together with a nonzero determinant, force `B` to be diagonal or antidiagonal. Each remaining diagonal/antidiagonal entry is separately proved nonzero. In that common basis, transformed equality retains exactly its two extreme support points.

The theorem uses **one common basis** and requires **both pin images** to be parity-pure under it. Its statement does not cover a context-dependent choice of a different basis for each occurrence, where only the pin actually present at that occurrence must be preserved. If every wire separately admits both pins under its own basis, the same local monomial argument applies per wire and produces two antipodal support points. The new arbitrary-antipodal matching obstruction then supplies the relevant graph-side obstruction. The algebraic per-wire composition theorem itself is not in the reviewed basis file; it should not be silently credited to the common-basis theorem.

The Hadamard examples are valuable controls. Over the rationals, Hadamard is invertible and creates nonzero weight-two EQ4 entries, but sends both unary pins to mixed parity. This identifies which common-basis hypothesis the candidate escape violates. It does not establish that every broader holographic or context-dependent construction fails.

## Signed pairing enumeration

`SignedMatchingEscape.partition` is the standard head-partner recurrence:

\[
Z([])=1,
\qquad
Z(a::R)=\sum_{b\in R}w(a,b)Z(R\setminus\{b\}).
\]

For a list without duplicates, this has the ordinary weighted perfect-matching-sum interpretation. The combinatorial justification is a direct bijection: each perfect matching has a unique partner `b` of its first vertex `a`; removing that pair leaves a unique perfect matching of the residual list. Conversely, adding `(a,b)` to a residual perfect matching gives a matching of the original list. Distinct partner choices cannot describe the same matching, and the same reasoning applies recursively. Symmetric weights make the orientation chosen for the pair immaterial.

`remaining_nodup` is necessary here: without distinct vertices, a list-based recurrence can repeat choices. It is checked for all sixteen boundary lists. The signature and normalized-signature theorems then reduce every one of the sixteen finite recurrences in Lean. The current signed file does not separately formalize a generic bijection to a finset of Mathlib matching subgraphs or prove a general no-duplicate matching enumerator. Its exact kernel-checked object is the explicitly defined pairing recurrence. The argument in the preceding paragraph supplies the mathematical interpretation; do not describe a nonexistent generic enumeration equivalence theorem as already present.

To strengthen the semantic interface, this review adds `lower/SignedMatchingSoundness.lean`. It proves:

- For any rational weights and any duplicate-free vertex list, a nonzero pairing sum implies an actual `MatchingFanout.Matchable` witness using nonzero-weight edges.
- For nonnegative weights, every pairing sum is nonnegative.
- With symmetric, nonnegative rational weights, a matching of nonzero-weight edges has strictly positive pairing sum. Together these give exact support faithfulness.
- The signed gadget's cancellation boundary has an actual matching witness even though its pairing sum is zero.

This bridge is a support theorem, not a complete multiplicity/counting bijection. It explicitly identifies the missing cancellation-free hypothesis rather than assuming it. The Mathlib graph adapter can then turn its `Matchable` witnesses into ordinary graph matchings whenever the nonzero edge relation is presented as a simple graph.

## Positive construction: exact signed EQ4

The signed six-vertex graph is a constructive escape from the ordinary existence obstruction. Boundary-boundary edges have weight `-2`; edges involving internal vertices have weight `1`. Its boundary table has values `-12` at no deletion, `1` at full deletion, and zero elsewhere.

Multiplying every edge incident to boundary vertex zero by `-1/12` makes the signature **exactly EQ4**, with value `1` at both extreme states and `0` everywhere else. Each matching retaining vertex zero uses exactly one incident edge, so the scaling changes its contribution by exactly one factor. The agent's normalized theorem checks all sixteen values directly over the rationals.

This has a useful positive computational consequence at the representation level: four-way copy can be implemented by a constant-size rational signed matching-sum gadget. There is no residual multiplicative discrepancy between its two allowed assignments, so substituting the gadget into an otherwise correct tensor contraction preserves EQ4 exactly. The rational edge weights have constant description length.

The remaining cost is evaluation of the resulting weighted sum and preservation of any tractable graph class under gluing. The gadget is a complete graph on six vertices, so it does not itself preserve planarity. An ordinary perfect-matching-existence algorithm does not compute signed sums, and existence testing loses the cancellation information. These points limit the claimed computational consequence without discarding the real exact-gadget construction.

## Assessment

I found no scope error in the reviewed matching or common-basis theorem statements. The main risk is explanatory overreach when moving among three different objects: ordinary feasibility, nonzero weighted sum, and exact weighted value. The explicit signed counterexample and the added nonnegative support-faithfulness bridge make those distinctions concrete.

For a next constructive step, require an exact composition theorem for the normalized signed gadget in the repository's contraction semantics, tracking total graph size, coefficient bit length, and the evaluator's actual running time. Its local EQ4 truth table is already exact. Proving that all translated SAT instances stay in an efficiently evaluable signed family would be a substantive positive result; the current local construction does not supply that global invariant or evaluator.
