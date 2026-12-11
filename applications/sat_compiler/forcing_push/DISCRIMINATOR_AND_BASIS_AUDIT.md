> Research-stage review. This records independent inspection of the modular sources. The integrated complete-source replay and current scope are recorded in [the report](../CURRENT_RESEARCH.md) and [the receipt](../evidence/current/consolidation_receipt.json).

# Exact discriminators, matching bases, and a signed escape

**Subsequent completed milestone:** `SIGNED_TENSOR_ASSEMBLY.md` records the
now-proved full-port assembly for arbitrary CNF and the adapter to every
binary word of the actual CNFSAT language. Statements below about local
gadgets awaiting a tensor-composition proof describe the earlier stage;
that tensor gap is now closed. Concrete global graph allocation and
polynomial evaluation remain separate obligations.

Date: 2026-12-11. Base repository commit: `cdb2f48db7b469bddf8395da69b83b1a780d8151`.

This audit separates three operations that can have very different costs:
reading a SAT source, discriminating its semantic witness set, and evaluating
a compiled representation. It includes three small Lean modules with new exact
mathematical results. None proves either P = NP or P ≠ NP.

## 1. The adaptive-query issue already has a precise formal boundary

The current application already proves `Boundary.Oracle.boundary_query_lower_bound`:
an adaptive decision tree that learns an arbitrary Boolean relation only by
asking about individual boundary assignments must inspect all `2^b` assignments
on the all-false path. The recovered upstream module
`PvsNP/SAT/AssignmentQueryLowerBound.lean` strengthens this to a source-size-matched
SAT family. Its `DecidesOnProfile` permits a different tree for each encoded
input length and ordered variable profile, and
`no_polynomial_bound_for_adaptive_assignment_queries` still rules out a
polynomial bound on the number of complete-assignment satisfaction queries.

The family compares an impossible formula with formulas having one specified
satisfying assignment. The formulas have matching length and variable profiles,
but a query tree cannot inspect their clause signs. A source-reading algorithm
can inspect those signs; indeed this particular family consists of unit or
binary constraints. The theorem therefore does not lower-bound arbitrary
deterministic Turing machines. It is already the right theorem for this
restricted acquisition interface and should not be duplicated as a stronger
claim.

An exact semantic-equivalence query is a different operation. Asking whether
the source formula has the same model relation as `False` asks whether it is
unsatisfiable. A counterexample is a satisfying assignment. More generally,
the application's `SATContext.context_iff_semantic` and
`SATContext.unit_contexts_suffice` prove that exact equivalence under all
continuation contexts is exactly pointwise semantic equivalence, and unit-pin
contexts suffice to distinguish unequal model relations.

This makes four acquisition questions distinct:

| Query or certificate | What is cheap | What still requires a bound |
|---|---|---|
| Read an indexed source bit | Its answer is directly stored in the input. Reading every bit takes a linear number of queries. | Computing SAT from the recovered bits. |
| Test one complete assignment | The source's deterministic checking relation can be evaluated. | The number and uniform choice of assignments. |
| Ask for an exact semantic counterexample to `False` | The returned satisfying assignment can be checked. | Finding the counterexample, or certifying that none exists. |
| Refine a receiver using verified exclusions | A proposed exclusion may have a short proof. | Acquiring each proof and bounding the total number and size of refinements. |

A polynomial decision-tree depth does not account for a semantic oracle's
answering cost. Conversely, the existence of a finite refinement sequence does
not give a polynomial total cost. The application already has finite Hall
learning progress statements; strict elimination of candidate assignments
alone allows exponentially many eliminations.

Angluin's exact-learning model is a useful comparison, not a transfer of an
algorithm to SAT. Its learning guarantees count queries to an explicitly
provided teacher, including equivalence queries that return counterexamples.
Providing such a teacher for semantic SAT equivalence is a separate
computational obligation. Primary references are Angluin's
[1987 paper](https://www.sciencedirect.com/science/article/pii/0890540187900526)
and [1988 query-model paper](https://homepages.math.uic.edu/~lreyzin/papers/angluin88.pdf).

## 2. A common matching basis must preserve the whole interface

`lean/PinnedBasisObstruction.lean` contains a field-generic calculation. Write

\[
B=\begin{pmatrix}a&b\\c&d\end{pmatrix},\qquad
\Delta=ad-bc\ne0,\qquad
C=\operatorname{adj}(B)^T=
\begin{pmatrix}d&-c\\-b&a\end{pmatrix}.
\]

The gluing theorem is exact:

\[
(Cx)^T(By)=\Delta\,x^Ty.
\]

Thus the two sides of an edge use dual changes of basis. Applying `B` to both
sides is not generally the same operation. Dividing `C` by the nonzero scalar
`Delta` gives the ordinary inverse-transpose convention. The version above
keeps the scalar explicit and avoids hiding normalization.

For an ordinary perfect-matching signature, a unary boundary has support on
only one parity: an even total vertex count and an odd total vertex count
cannot both have perfect matchings. If both source pins are to remain unary
matching signatures after applying `B`, both columns must therefore be
parity-pure:

\[
(a=0\lor c=0)\quad\text{and}\quad(b=0\lor d=0).
\]

`pins_force_monomial` proves, using `Delta != 0`, that `B` must be diagonal
with both diagonal entries nonzero, or antidiagonal with both antidiagonal
entries nonzero. This is not an assertion that every basis change is
forbidden; it depends on retaining both unary pins in this representation.

Apply the same dual matrix `C` on all four ports of four-way equality. At
Hamming weight `k` its transformed value is

\[
g_k=d^{4-k}(-b)^k+(-c)^{4-k}a^k.
\]

`pins_preserve_dual_eq4_support` proves

\[
g_0\ne0,\quad g_1=g_2=g_3=0,\quad g_4\ne0.
\]

The zero weight-two entries matter: an even-parity condition by itself does
not rule out four-way equality. Under support-faithful ordinary matching
semantics, the matching-exchange theorem being developed in
`matching/MatchingFanout.lean` rules out precisely this boundary support.

The common-basis hypothesis is explicit. Different monomial transformations
at different ports can turn the two support points into any antipodal pair.
The full symmetric-exchange theorem can handle that extension, but it is not
silently included in this common-basis calculation.

There is also an exact escape when pin preservation is dropped. Over the
rationals, the Hadamard matrix

\[
H=\begin{pmatrix}1&1\\1&-1\end{pmatrix}
\]

is invertible and transforms equality to the even-weight signature
`[2,0,2,0,2]`. The same matrix sends the two unary pins to `(1,1)` and
`(1,-1)`, both of which have mixed parity. The module proves all of these
values. Examining equality alone would miss the transformed pin obligation.

For context on planar weighted matchgate signatures, Cai and Gorenstein's
[Matchgates Revisited](https://theoryofcomputing.org/articles/v010a007/)
proves the matchgate identities and their parity consequence. That planar
signature theorem is separate from an ordinary matching-existence exchange
theorem. Neither should be substituted for the other without checking its
hypotheses.

## 3. Signed sums really do escape the ordinary matching obstruction

The support-faithfulness qualification is necessary, not rhetorical.
`lean/SignedMatchingEscape.lean` gives an explicit six-vertex counterexample.

Let the boundary be `0,1,2,3` and the internal vertices be `4,5`. Join every
distinct pair. Give boundary-boundary edges weight `-2` and every other edge
weight `1`. A deletion bit `true` removes the corresponding boundary vertex.
The file defines a terminating weighted perfect-pairing sum by pairing the
first remaining vertex with each other vertex, removing that pair, and
recursing. All sixteen remaining-vertex lists are proved to have no repeated
vertices.

The kernel-checked boundary table is:

| Deleted boundary vertices | Weighted perfect-matching sum | Ordinary matching existence |
|---|---:|---|
| None | `-12` | Yes |
| One | `0` | No: an odd number of vertices remains |
| Any two | `0` | Yes |
| Any three | `0` | No: an odd number of vertices remains |
| All four | `1` | Yes |

At a two-deletion state the three perfect matchings have weights `-2`, `1`,
and `1`; their sum vanishes. At the no-deletion state, three matchings use
the internal edge and contribute `3*(-2)^2`; twelve matchings connect both
internal vertices to boundary vertices and contribute `12*(-2)`. The total
is `-12`. In particular, the nonzero signed support is exactly the support
that ordinary matching existence cannot realize.

There is even an exact normalized equality gadget. Multiply every edge
incident with boundary vertex `0` by `-1/12`. Every perfect matching that
contains this vertex uses exactly one such edge. The no-deletion value
becomes `1`; the all-deletion value remains `1`; every zero remains zero.
`normalized_signature_is_eq4` checks the resulting sixteen entries:

\[
Z(d_0,d_1,d_2,d_3)=
\begin{cases}
1,&d_0=d_1=d_2=d_3,\\
0,&\text{otherwise}.
\end{cases}
\]

This is a constructive representation result. It also identifies the cost
that has moved: ordinary matching existence no longer evaluates the gadget's
semantic answer, because feasible matchings can cancel. A composition using
these gadgets must preserve their signed sums and supply a polynomial exact
readout algorithm for the resulting global graphs, including arithmetic bit
cost. No such universal readout algorithm has been constructed here.

The underlying graph is `K6`. Planar matchgate identities would obstruct this
exact equality signature under their own boundary and embedding hypotheses;
the six-vertex construction does not satisfy those hypotheses. Moving to
signed nonplanar counting is therefore a real change of representation class,
not a contradiction of either matching theorem.

## 4. Verification and the precise remaining obligation

### Local clauses and wires are also constructible

`lean/SignedClauseGadgets.lean` adds exact signed clause signatures without
changing the preceding signed pairing-sum module. Each logical literal is
represented by a pair of boundary vertices: false retains both vertices and
true deletes both. This is a paired-copy encoding, not a promise that arbitrary
six-bit boundary states satisfy the OR table.

For OR3, join three internal pair edges of weight one into a six-cycle using
three alternating cross edges with weights `1,1,-1`. The all-false boundary
has exactly the two alternating matchings; their weights cancel. Every
nonempty paired deletion has value one. `or3_exact` verifies all eight valid
inputs. A four-cycle gives OR2, and two isolated boundary vertices give OR1;
their complete valid-input tables are verified by `or2_exact` and `or1_exact`.

Two further tables establish the basic wires. A single edge of weight one
has signature EQ2. A length-two path, with its middle vertex internal, has
signature NEQ2: exactly one of its two boundary vertices must be deleted.
Thus positive and negated literal connections have explicit local gadgets.

These constructions sharpen the remaining composition question. A connected
tree of `d-1` four-port equality tensors has `2d` external ports, enough for
the two copies of each of `d` occurrences. Its internal edge bits must all
agree when each equality factor is nonzero. Degree-one variables can use
EQ2, and a negated occurrence uses NEQ2 on both of its copies. These are
mathematical assembly observations; the present modules do not yet formalize
the graph assembly, its matching-partition gluing bijection, or its cost.

To turn this local dictionary into a universal representation theorem, the
compiler must prove that every global graph matching corresponds to the
intended local matching terms, that summing these terms gives the exact SAT
tensor contraction, and that the graph size and rational arithmetic encoding
have polynomial total cost. To obtain P = NP would additionally require a
uniform polynomial exact readout for the resulting signed sums. The local
dictionary establishes neither of those global conclusions by itself.

### Lean checks

All three new modules compile under Lean `4.36.0` against the recovered pinned
mathlib environment. Their printed axiom dependencies are limited to Lean's
standard `propext`, `Classical.choice`, and `Quot.sound`. They use neither
`sorry` nor `native_decide`, and introduce no unproved axiom. Logs are in
`evidence/pinned_basis_lean.log`, `evidence/signed_matching_lean.log`, and
`evidence/signed_clause_lean.log`.

The finite weighted partition evaluation is fully formal. The standard
combinatorial interpretation of its head-pair recursion is spelled out above.
An independent companion, `lower/SignedMatchingSoundness.lean`, proves that
a nonzero partition sum on a list without repetitions implies an actual
`MatchingFanout.Matchable` witness. For symmetric nonnegative weights it also
proves the converse with a positive sum, giving exact support faithfulness
under those hypotheses. It verifies an actual ordinary matching at the signed
example's zero boundary. A generic multiplicity-preserving bijection with a
separate graph-matching enumerator is not part of these modules.

The discriminating question for the compiler is now sharper: can its actual
source-derived global signed representations be evaluated exactly, uniformly,
and in polynomial total bit cost? Obtaining local exact equality tensors is
possible. Obtaining every local tensor, preserving global gluing and support,
and evaluating the entire translated SAT family remain distinct proof
obligations. These results do not establish the universal polynomial cost
claim and do not establish an unrestricted machine lower bound.
