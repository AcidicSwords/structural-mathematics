> Research-stage review. This records independent inspection of the modular sources. The integrated complete-source replay and current scope are recorded in [the report](../CURRENT_RESEARCH.md) and [the receipt](../evidence/current/consolidation_receipt.json).

# Final independent statement-fidelity review

## Verdict

The delivered statements support a substantial exact representation result: **every actual binary CNFSAT input word has signed tensor semantics whose nonzero value is equivalent to membership in the existing CNFSAT language, with proved linear structural cell and local-vertex budgets in the word length.** Arbitrary clause widths, malformed words, empty clauses, unused finite-domain variables, and unpaired physical states are handled in the final tensor/source modules.

Separately, the graph-gluing module proves an exact, general graph-to-local-tensor expansion for arbitrary finite port-disjoint wiring, including cycles and signed cancellation.

**These two results have not yet been instantiated together by a concrete source-to-one-graph construction.** There is no delivered function allocating and renaming all gadget vertices for a source word into one `(blocks, w, W)` object, and no theorem identifying that particular graph's partition with `wordNetwork`. There is also no physical polynomial-time constructor or zero-test theorem. The final report must preserve these distinctions.

The reviewed source adapter was delivered after the first review pass. It closes the earlier upstream-syntax and actual-bit-length gaps; those should no longer be listed as missing. The concrete graph allocation/renaming and runtime gaps remain.

## Exact layer ledger

| Layer | What is proved | What must not be inferred |
|---|---|---|
| Local dictionary | Exact rational weighted-pairing tables for EQ4, EQ2, NEQ2, and paired-input OR1/OR2/OR3 | Generic efficient signed-sum evaluation |
| `SignedTensorAssembly` | Fanout equality, exact functional OR elimination, arbitrary-clause logical contraction, exact finite model count | A single raw graph or a physical-time algorithm |
| `SignedFactorNetwork` | Full sums over both bits of every occurrence/transport pair; invalid states vanish before paired OR tables are used | A hidden restriction of the summation domain to paired states |
| `SignedCNFTensorNetwork` | Full-port arbitrary-width CNF network equals finite model count; every internal output pair is summed over all four states | An already allocated globally labeled graph |
| `SignedSourceAdapter` | Actual upstream finite syntax preservation, bounded Nat-source satisfiability, all-word CNFSAT nonzero equivalence, source-length structural budgets | Counting all Nat-indexed assignments or a compiled graph word |
| `SignedGraphGluing` | Actual pairing partition equals a sum of products of local deletion signatures for explicit independent blocks and port-disjoint wires | An automatic instantiation for the source tensor network |

## Graph-gluing fidelity

`partition_addEdge` is derived from the actual recurrence, not a factorization assumption. It permits an already present edge: increasing its weight by `c` contributes exactly `c` times the two-endpoint-deleted partition. This matters for closed wires and for a zero-occurrence variable whose EQ2 end cell may be closed by an edge between its existing endpoints.

The multiwire theorem requires:

- a duplicate-free concatenated vertex list;
- a symmetric weight function;
- zero base weights between different blocks;
- distinct endpoints across the entire wire family, not just within each wire;
- every wire endpoint present in the concatenated graph.

Those are explicit hypotheses. Cycles between blocks and insertions within a connected component are allowed. The theorem does not assume planarity, positivity, or an acyclic network. Its sublist expansion is an exact powerset sum, not a polynomial evaluation procedure.

`partition_assembled_blocks` is a genuine graph-to-tensor interface theorem: the right side uses the actual partition of each locally deleted block. The symmetry assumption supplies the undirected interpretation; the list order remains explicit throughout the proof. There is no omitted orientation sign in this ordinary signed matching sum.

The theorem's endpoint-distinctness condition does not by itself prove that every designated port of an intended closed source network is wired exactly once. The concrete source instantiation still needs that coverage fact, as well as the absence of endpoint collisions.

## Tensor and clause coverage

The final full-port construction does not assume a paired-input promise.

`copyLayer_exact` ranges over arbitrary functions from occurrences to independent Boolean pairs and proves that every state except `copiedState` has zero weight. `wireLayer_exact` similarly selects the unique transported pair, applying negation consistently to both components. The receiver is unrestricted on invalid pairs. Therefore `network_exact` legitimately eliminates those states before invoking the paired OR identities.

The new arbitrary-clause construction also handles this issue internally. `rawOrGate` is an open network of the actual dictionary; it vanishes on unpaired output states. `rawOrGate_eliminate` sums over **all four** output-pair values, eliminates the two invalid values, and leaves precisely one legal paired value. Recursing over this identity yields `rawClause_paired`. Hence `fullCNFNetwork_eq_modelCount` is not limited to width-three CNFs and does not silently sum only valid carries.

The functional OR program has the correct signs:

\[
(x\lor y\lor\neg z)\land(\neg x\lor z)\land(\neg y\lor z),
\]

so the eliminated variable `z` has one possible value, `x OR y`. This avoids the extra model multiplicity introduced by a merely existential clause replacement.

Source occurrences use distinct clause/slot indices even when the same literal repeats. Their owner map groups copies by variable without collapsing occurrence multiplicity. The `List.ofFn` reconstruction in the final source receiver preserves literal order. The physical pair ordering in the clause signatures agrees with the slots used by the OR dictionary.

Unused finite-domain variables remain summed over both Boolean values. The empty clause contributes zero; an empty conjunction contributes one per assignment. These are the correct finite model-count conventions. The exact-count theorem and the explicit `fullCNFNetwork_nonzero_iff` endpoint keep decision and counting separate.

## The encoded-source adapter closes the bit-length scope

`SignedSourceAdapter` maps positive/negative upstream literals to the new literal type and proves assignment-level equivalence on `Fin n`. It therefore preserves the exact model count for an already specified finite universe.

For Nat-indexed source formulas it uses the existing `boundedFormula` of arity `N+1`, where `N` is the actual binary CNF code length. Its reported exact count is explicitly

\[
\#\{a:\operatorname{Fin}(N+1)\to\mathrm{Bool}:a\models\operatorname{boundedFormula}(F)\}.
\]

This is not a count of all Nat-indexed assignments, nor necessarily the usual count over only variables occurring in `F`. Extra unused variables in the finite bound can multiply that count. Satisfiability and nonzeroness are preserved exactly, which is the decision property required here.

At the total language boundary, `wordNetwork` decodes the actual upstream format, maps malformed words to zero, and proves

\[
\operatorname{wordNetwork}(w)\ne0\iff w\in\operatorname{PvsNP.CNFSAT}.
\]

The word-level bounds are

\[
\operatorname{wordCells}(w)\le31|w|+1,
\qquad
\operatorname{wordLocalVertices}(w)\le122|w|+2.
\]

Thus an arbitrary externally declared variable universe is no longer an unbounded hidden parameter in the final source statement. Malformed words receive a one-cell/one-local-vertex budget for the zero scalar.

## What the size bounds mean

The full finite-CNF bounds are

\[
\operatorname{fullCells}(F)\le30L+n+m,
\qquad
\operatorname{fullLocalVertices}(F)\le120L+2n+2m,
\]

with `L` literal occurrences, `n` the specified finite variable universe, and `m` clauses. The source adapter then establishes the word-length bounds above.

These are structural accounting functions for the recursively described dictionary network. `localVertices` is a generous local-gadget budget; for example `orProgram_vertices = 108` is an equality for that budget, not a theorem that a constructed Nat-labeled graph has exactly 108 vertices. The empty scalar zero is budgeted for a possible isolated-vertex implementation.

No encoded network-word data type, global graph vertex list, or physical constructor is returned by `wordNetwork`; it is a semantic rational value defined through finite contractions. Noncomputable finite sums and `Finset.toList` choices do not establish a machine-time bound. The source currently proves neither total coefficient-bit/label-word cost nor total physical running time.

An exact count evaluator would suffice for SAT, but only a correct zero test on the translated image is necessary. The absence of a full counting algorithm is not itself a negative result about that zero test.

## Exact remaining graph-instantiation bridges

To obtain a single concrete signed graph representation for every source word, the following data and theorems still need to be supplied:

1. A vertex allocator that produces disjoint copies of every local gadget, including the closed copy chains, literal transports, arbitrary-clause open OR networks, and scalar-zero cases.
2. A base weight function whose restrictions to each allocated block reproduce the appropriate stable gadget weights and vanish across blocks. Renaming must preserve each local deletion partition; a fixed order-preserving allocation can avoid needing an unrestricted permutation-invariance theorem.
3. A concrete wire list with unit contraction coefficients, endpoint presence, global endpoint distinctness, and exact coverage of every intended contracted physical port. Closing wires and already present edges must use the proved additive-edge semantics.
4. An explicit correspondence between selected wire sublists in `partition_assembled_blocks` and the independently summed tensor indices in the nested `fullCNFNetwork` construction. This must preserve both local deletion bits and multiplicities.
5. The resulting instantiation theorem, such as `partition assembledWeight assembledVertices = wordNetwork w`, with concrete structural bounds for those returned data.

These are representation/composition obligations. Even completing them would leave the separate uniform physical constructor cost, arithmetic/encoding cost, and polynomial zero-test obligation. Generic gluing plus an exact small tensor network is not already a proved polynomial SAT algorithm.

## Basis/readout scope

The final readout statement is correctly limited to **one common invertible rational two-by-two physical-wire basis**, with the dual on EQ4 and the primal on the complete six-port OR3 signature. It does not inspect only the valid paired OR states. It proves that the necessary parity/quadric conditions cannot hold simultaneously, even without pins.

The paired-pin refinement also applies to the actual two-port encoding under a common basis. The older unary-pin theorem alone should not be presented as if unary pins were automatically present in every concrete source dictionary.

Neither result excludes complex bases, larger paired-symbol bases, independently selected bases at different occurrences, nonlocal rewrites, or all algorithms. The local orientation witness does not imply that every assembled graph has a particular conformal subgraph without proving the outside-matching premise. The six-vertex Pfaffian-minor obstruction and the common rational-basis obstruction are exact and useful within these stated scopes.

## Required draft updates before publication

The inspected `CURRENT_RESEARCH_DRAFT.md` is cautious about P versus NP and correctly separates existence, signed values, and counting. Its pending composition/verification sections should be filled using the final delivered endpoints rather than earlier module scope.

- Section 4's statement that an "eventual" full contraction must eliminate unpaired states is now outdated. The full tensor construction does eliminate them; the unresolved step is concrete raw-graph instantiation.
- Section 5 should add the paired-pin refinement and the stronger pin-free common-rational EQ4/OR3 result. Preserve the word **rational** and the common physical-wire basis limitation.
- Section 6 should state both the all-word CNFSAT tensor theorem and the general graph-gluing theorem, then explicitly state that their concrete source-graph instantiation remains unproved.
- Call the linear measures structural cell/local-vertex budgets. Do not say a serialized graph output or a uniform polynomial-time translation has already been produced.
- For encoded Nat-variable sources, specify that the exact count is over the bounded finite universe. Do not equate it silently with a count over only occurring variables or with all Nat assignments.
- Preserve the existing distinction between a polynomial image-specific zero test and a polynomial exact counting evaluator.

No statement-fidelity defect was found in the final theorem statements themselves. The remaining risk is combining independently proved layers into a stronger claim than their current explicit interfaces establish.
