> Research-stage review. This records independent inspection of the modular sources. The integrated complete-source replay and current scope are recorded in [the report](../CURRENT_RESEARCH.md) and [the receipt](../evidence/current/consolidation_receipt.json).

# Independent review of the concrete signed graph compiler

Reviewed source: `signed_graph.py`.

Reviewed SHA-256:
`e8da114a11dfed8d2de186ff8ef25ec19f1f84217faaeebe1f071179c2a79df7`.

## Outcome

No source-to-graph correctness error was found in the reviewed implementation.
The anchor closure, paired literal transport, empty-domain behavior, signed
clause cells, and parsimonious wide-clause lowering agree with the intended
weighted matching semantics. The stated bounds

\[
|V|\le 2n+100L+m,\qquad |E|\le 2n+184L
\]

follow from the construction, with `n` the explicitly declared finite domain,
`L` the source literal-occurrence count, and `m` the source clause count.

This is an independent code and mathematical review of a **Python
implementation**. It is not a Lean proof of the Python interpreter, this
generator, or its serialized output. The new generic Lean graph-gluing theorem
and the primitive signature theorems establish the relevant mathematical
identities; a checked end-to-end compilation theorem identifying this Python
output with those formal objects has not been supplied.

No source changes were made during the review.

## 1. Source semantics and wide clauses

`validate_source` requires a nonnegative integer domain, actual `Literal`
objects, variable indices inside the domain, and actual Boolean signs. Its
strict integer checks reject Boolean values used as variable indices. Repeated
literals, opposite polarities, and repeated clauses are retained, which is
appropriate for exact occurrence-level compilation.

For a clause of width `r > 3`, the lowerer introduces `r-1` fresh variables. Each
step imposes

\[
z=x\lor y
\]

using the three clauses

\[
(x\lor y\lor\neg z),\quad(\neg x\lor z),\quad(\neg y\lor z).
\]

The last carry is required to be true. For every fixed assignment of the source
variables, every carry is forced to its corresponding prefix OR. There is
therefore exactly one auxiliary extension if the source clause is true and
none if it is false. This remains true when the original literals repeat or
have opposite signs. Fresh indices are allocated after the declared source
domain, and the counter is shared across clauses, so auxiliary domains cannot
overlap.

Writing `n′, L′` for the lowered variable and occurrence counts gives

\[
n'=n+\sum_{r>3}(r-1)\le n+L,
\]

\[
L'=\sum_{r\le3}r+\sum_{r>3}(7r-6)\le7L.
\]

No empty clause is created or removed by this lowering. Its number `m₀` remains
the source empty-clause count, with `m₀ ≤ m`.

## 2. Primitive graph cells

The emitted EQ4 weights match the normalized six-vertex gadget in
`SignedMatchingEscape.lean`: boundary-boundary weights begin at `-2`, other
weights at `1`, and edges incident with boundary vertex zero are multiplied by
`-1/12`. The resulting boundary signature is exactly one on the two equal
four-bit states and zero elsewhere.

The EQ2 cell is a single edge, with signature one exactly when its two boundary
bits agree. The negation cell is a length-two path with a required internal
middle vertex. Its signature is one exactly when the two boundary bits differ.
The Python cells agree with `eq2_exact` and `neq2_exact` in
`SignedClauseGadgets.lean`.

The width-two and width-three clause cells use the signed four-cycle and
six-cycle from the same Lean file. A width-one clause has two isolated boundary
vertices. A width-zero clause has one isolated internal vertex and no ports,
so its scalar partition is zero.

The clause truth tables hold on **paired input rails**: both boundary vertices
for one literal are deleted together or retained together. They are not a
claim that the complete unrestricted two-, four-, or six-port signature is a
Boolean OR relation. The surrounding copy and transport network is responsible
for enforcing paired inputs before the OR table is applied.

## 3. Copy chains, negation, and closing a source variable

Every lowered variable receives an EQ2 anchor. Each occurrence appends an EQ4
cell. One EQ4 port is wired to the previous open anchor/copy port; one becomes
the new open port; the remaining two ports feed the literal's two rails.

The EQ4 table forces the old carry, new carry, and both occurrence rails to be
the same bit. Thus the full chain admits exactly one internal wire assignment
for each choice of the source variable, and all its occurrence rails agree.

A positive literal uses direct unit-weight graph wires. Exact graph gluing
contracts equal deletion bits at their two endpoints, so these wires implement
the identity transport without requiring an additional EQ2 cell.

A negative literal uses one negation path on each rail. The paths complement
the two equal source rails independently, leaving the two destination rails
equal to the negated source value. Unpaired clause inputs have zero contribution
because the copy cells eliminate them; they are not silently omitted from the
graph's wire-state sum.

Finally, the remaining open copy port is wired to the unused anchor port. This
closes the source variable and sums its two possible Boolean values. It can
create a cycle, which is why a forest-only graph-gluing theorem would have been
insufficient. `partition_assembled_blocks` supports this closure without an
acyclicity hypothesis.

For an unused variable, closing the anchor adds a unit edge to an existing unit
edge on the same two vertices. The resulting weight is **two**, and the component
partition is two. This is correct: the unused variable has two assignments.
Overwriting the edge instead of adding its weight would have been wrong;
`_accumulate` performs the required addition. The generic Lean insertion law
explicitly permits an already nonzero edge weight.

## 4. Zero and empty cases

For zero declared variables and no clauses, the emitted graph is empty and its
partition is one, matching the single empty assignment.

For `n` unused declared variables and no clauses, there are `n` closed anchors,
each of partition two, hence total partition `2^n`.

Any empty clause contributes an isolated internal vertex. Its local scalar is
zero, and the assembled product/sum is zero even if other components or unused
variables are present. Multiple empty clauses are also handled correctly; an
even total number of isolated vertices does not make them matchable.

## 5. Exact size derivation

Let `N′` be the number of negated lowered literal occurrences, `C₁` the number
of lowered unit clauses, and `U` the number of unused lowered variables.

The vertex counts are:

| Contribution | Vertices |
|---|---:|
| EQ2 anchors | `2n′` |
| One EQ4 cell per lowered occurrence | `6L′` |
| Two three-vertex negation cells per negative occurrence | `6N′` |
| Paired nonempty clause ports | `2L′` |
| Empty-clause internal vertices | `m₀` |

Therefore the exact vertex count is

\[
|V|=2n'+8L'+6N'+m_0.
\]

The base graph has

\[
n'+17L'+4N'-2C_1
\]

edges, and the wire list has

\[
n'+3L'+2N'
\]

entries. Only the unused-anchor closure coincides with a base edge. Consequently
the emitted number of distinct nonzero edges is

\[
|E|=2n'+20L'+6N'-2C_1-U,
\]

and in particular `|E| ≤ 2n′ + 20L′ + 6N′`.

Using `N′ ≤ L′`, `n′ ≤ n+L`, `L′ ≤ 7L`, and `m₀ ≤ m` yields the advertised
`2n+100L+m` and `2n+184L` bounds. The six possible emitted weights are
`-2`, `-1`, `-1/12`, `1/6`, `1`, and `2`; their bit sizes are constant.

The bounds measure the **explicit declared domain cardinality**. If a caller
supplies a huge domain count in binary while almost all variables are unused,
`compile_cnf` still constructs its anchors. This should not be described as
polynomial in the bit length of that compact domain-count input.
`compile_formula` avoids this issue for ordinary formula inputs by densely
renaming only occurring nonnegative variable names. The returned `names` tuple
preserves the correspondence, and its count is over those occurring variables.

## 6. Interface checker versus the Lean graph theorem

`check_interface` checks the concrete combinatorial hypotheses of
`partition_assembled_blocks`:

- The flattened block lists contain every actual vertex exactly once.
- Each declared boundary lies within its block.
- All wire endpoints are distinct, and the endpoint multiset is exactly the
  declared boundary multiset.
- Every nonzero base edge is canonical, occurs once, and stays inside one block.
- Wire endpoints are in range and distinct.
- Assembled edge weights equal base edge weights plus the wire contributions,
  including additive parallel-edge behavior and zero cancellation.

Canonical undirected edge storage supplies the symmetric weight interpretation.
Absence of cross-block nonzero edges supplies the theorem's zero-cross-weight
hypothesis. The checker is thus a meaningful finite check of the emitted graph
interface. It does not independently prove the primitive signatures, source
correspondence, or its own Python execution. The emitted weights are `Fraction`
objects because the builder constructs them that way; this checker is not a
general validator for arbitrary hostile Python objects in the dataclasses.

## 7. Evaluation and counting

The reference evaluator performs exact `Fraction` arithmetic. Choosing a
minimum-degree remaining vertex is compatible with the usual unique-partner
decomposition of perfect matchings. Empty, odd-cardinality, and isolated-vertex
cases are handled correctly for the canonical graphs emitted by this compiler.
The state cap raises an exception and returns no answer; it is not interpreted
as satisfiability or unsatisfiability.

The count preserved here is the **signed weighted matching partition**. It is
not the number of underlying unweighted perfect matchings, and it is not merely
matching existence. In particular, cancellation can produce partition zero
while the graph has perfect matchings, and an unused anchor has one ordinary
perfect matching of weight two.

The reported 266-vertex wide-clause graph that exceeded its reference state cap
has not acquired a graph-evaluation result from this review. Its source lowering
and structural/interface bounds were checked; no large partition evaluation
was repeated. Exact semantics and polynomial construction size do not supply a
polynomial bound for evaluating the signed partition.

## 8. Additional independent checks

`compiler_review_checks.json` records passing checks for eight emitted objects,
including empty domains, unused variables, multiple empty clauses, repeated
literals, mixed-sign wide clauses, and a longer OR chain. The checks verified
the exact vertex and edge formulas above and the interface conditions.

Twelve additional source-assignment cases verified unique extension for
four-literal clauses with repeated positive literals, repeated negative literals,
and a repeated tautological pair. Five deliberately malformed interface objects
were rejected: duplicate wire endpoints, missing block vertices, an incorrect
assembled weight, a cross-block base edge, and a duplicated declared port.

These finite checks supplement the source audit. They are not substituted for
the generic Lean composition theorems or represented as a formal verification
of the Python generator.
