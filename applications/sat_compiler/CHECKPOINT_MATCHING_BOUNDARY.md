# Source-acquired matching and exact boundary elimination

## Result and scope

The source-acquired SAT compiler has been extended with an exact matching representation, checked source recognition, matching/Hall-certificate readout, protected-goal preservation, exact block-boundary elimination, and composition with the retained occurrence translation. Both previously unsupported fixed points are now decided correctly.

There is a complete construction for every translated SAT instance. Its explicit conditioning cost is

\[
\operatorname{poly}(N)+\sum_{j\in J}2^{k_j}\operatorname{poly}(N_j),
\]

where the components are acquired from the full clause-incidence structure and each \(k_j\) is an acquired deletion-set size. The polynomial corollary retains its local-budget hypotheses. A fixed polynomial total decision cost covering every translated SAT instance has **not** been established.

A further universal representation shares all conditional matching branches in one polynomial-size symbolic interface. It avoids constructing an exponential list of residual formulas. Evaluation at a specified parameter assignment and source-witness reconstruction are polynomial. Finding an accepting parameter assignment, or certifying that none exists, remains the unbounded operation. Compact representation does not discharge that final operation.

The recovery used the actual prior working directory, including matching and boundary files that had not reached the saved checkpoint. Unfinished source-reader and arithmetic-program proofs were repaired and freshly checked. The earlier research is retained in the complete archive.

## 1. Matching from the actual source

### Source grammar and lawful hypotheses

Let \(V\) be a finite variable set, \(B_i\subseteq V\) the positive choice blocks, and \(E\) an undirected exclusion relation represented by negative binary clauses. The source formula is

\[
F(B,E)=
\bigwedge_{i\in I}\left(\bigvee_{v\in B_i}x_v\right)
\land
\bigwedge_{\{u,v\}\in E}(\neg x_u\lor\neg x_v).
\]

The matching translation checks three conditions:

1. Each variable belongs to at most one positive block. Repeated occurrences inside a block do not create additional owners.
2. Exclusions are loopless.
3. Every connected component of the exclusion graph is a clique.

Variables outside all positive blocks may be set false; a partition of the entire ambient carrier by the positive blocks is unnecessary. Empty blocks correctly force UNSAT. Empty sources are correctly satisfiable.

The actual recognizer parses the CNF, acquires component representatives from source edges, and checks ownership and clique completeness. The new recognition-completeness theorem proves that it succeeds whenever such a valid component labeling exists. It does not require the executable to receive that labeling as an oracle.

### Exact representation theorem

Write \(C\) for the acquired clique components. Construct a bipartite graph with a left vertex for every block and a right vertex for every component, with incidence

\[
i\sim C\quad\Longleftrightarrow\quad B_i\cap C\ne\varnothing.
\]

Then

\[
\boxed{F(B,E)\text{ is satisfiable}
\iff\text{the incidence graph has a matching covering every block}.}
\]

For the forward implication, take a true variable from each block. Disjoint ownership makes the chosen variables distinct. If two choices occupied the same exclusion component, clique completeness would make them adjacent, contradicting satisfaction. Thus their components are distinct.

For the reverse implication, choose one source variable witnessing each matched incidence and set exactly those variables true. Each positive block is hit. Different chosen variables lie in different components, so no exclusion is violated. Set every unused variable false.

Hall's theorem gives the exact negative alternative:

\[
F(B,E)\text{ is unsatisfiable}
\iff
\exists A\subseteq I:\ |N(A)|<|A|.
\]

The certificate reader checks actual picked variables or an actual deficient block set. The accompanying Python implementation produces the certificate by augmenting paths, with independent readout. Its operation counters are separate from the Lean theorem asserting certificate existence.

### Compiler integration

`ExtensionCompiler.solveWithCertificates` invokes the retained source-acquired compiler first and uses the new source reader on an unsupported result. Literal goals are included in the protected source. Previously supported answers are preserved, every returned witness satisfies the source and its goals, and an UNSAT result excludes such a witness.

`EncodedExtension.solveWord` connects this reader to the actual encoded CNFSAT interface. Its verified statements concern correct returned answers, including malformed-word handling. Certificate production remains an explicit operation rather than an implicitly free oracle.

The two old fixed points now have different supported outcomes: the satisfiable two-block source returns a source witness; the four-block/three-resource source returns a checked Hall deficiency.

Selected Lean endpoints:

- `CompatibilityPush.ClusterMatching.satisfiable_iff_selection`
- `CompatibilityPush.ClusterMatching.acquire_iff_certificate_exists`
- `CompatibilityPush.ClusterMatching.selection_iff_hall`
- `CompatibilityPush.ClusterMatching.acquired_certificate_complete`
- `CompatibilityPush.ClusterMatching.readRawCertificate_sound`
- `CompatibilityPush.ExtensionCompiler.solve_witness_sound`
- `CompatibilityPush.ExtensionCompiler.solve_unsat_sound`
- `CompatibilityPush.ExtensionCompiler.former_sat_fixed_point_now_decided`
- `CompatibilityPush.ExtensionCompiler.former_unsat_fixed_point_now_decided`

## 2. Existence, selectors, and raw counting

The matching theorem preserves existence. Choosing a single true variable per block can discard other satisfying assignments, so its proof is not a general raw-model-count bijection.

The checked two-block example has **12 raw Boolean models and 6 exact-one selector models**. The missing-ownership and missing-clique-completeness controls also have concrete satisfiable counterexamples; dropping either hypothesis can produce a false matching rejection.

There is a separate balanced counting theorem. For a Boolean allowed-incidence matrix \(A\in\{0,1\}^{n\times n}\), use one positive block per row, exclusions within each column, and negative units for forbidden entries. Every model selects exactly one allowed entry per row and per column: at least \(n\) selections are required by the rows, while the columns permit at most \(n\). Consequently

\[
\#\operatorname{Models}(F_A)
=\sum_{\pi\in S_n}\prod_i A_{i,\pi(i)}
=\operatorname{per}(A).
\]

Its Boolean consequence is positivity of that count. This theorem does not identify an efficient matching decision procedure with efficient exact permanent evaluation. The pinned negative units are part of this separate source construction; the basic raw matching parser recognizes positive clauses and negative binary exclusions and is not claimed to accept every such pinned source directly.

Relevant endpoints are `ClusterMatching.Controls.k2_counting_receivers_differ`, `BalancedMatchingCount.exact_count_is_permanent`, and `BalancedMatchingCount.boolean_receiver_is_positivity`.

## 3. Exact source-acquired block-boundary elimination

Let \(B\) be an inside block, let \(y\) denote the exterior variables, and let the source decompose exactly as

\[
F(x,y)=F_{\rm out}(y)
\land\left(\bigvee_{a\in B}x_a\right)
\land\bigwedge_{(a,v)\in E}(\neg x_a\lor\neg y_v).
\]

There must be no other unaccounted occurrence of an inside variable. The exterior formula may be arbitrary. For a fixed exterior assignment, define

\[
A_B(y)=\{a\in B:\ \forall v\in N(a),\ y_v=0\},
\qquad r_B(y)=|A_B(y)|.
\]

The exact projection is

\[
\exists x\,F(x,y)
\iff
F_{\rm out}(y)\land r_B(y)>0.
\]

The valid inside assignments for the block fragment are precisely the nonempty subsets of \(A_B(y)\). Therefore their raw count is \(2^{r_B(y)}-1\), while their singleton-selector count is \(r_B(y)\). These are also the full-source lift counts when \(F_{\rm out}(y)\) holds; otherwise both full-source counts are zero.

The acquired arithmetic expression is

\[
\boxed{M_B(y)=
\prod_{a\in B}\left(1+\prod_{v\in N(a)}(1-y_v)\right)-1.}
\]

Each inner product is an exact Boolean availability indicator. No exterior truth table is constructed. For \(n=|B|\), the Lean compiler proves the following exact implementation counts. Here \(|E|\) means the incidence-list length, including repeated entries; repeated factors preserve the Boolean semantics but still require nodes and visits.

| Quantity | Exact bound in the specified implementation |
|---|---:|
| Arithmetic expression tree nodes | \(2|E|+4n+2\) |
| Neighborhood acquisition incidence visits | \(n|E|\) |
| Stored neighborhood entries | \(|E|\) |
| Counted evaluation node visits | \(2|E|+4n+2\) |
| Output count | Less than \(2^n\) |

The last bound keeps the output to at most \(n\) significant binary bits for \(n>0\); the intermediate product can equal \(2^n\) and needs at most \(n+1\) bits. Node visits are not silently identified with bit operations; ordinary finite-precision arithmetic gives a further polynomial overhead for this local expression.

`BoundaryReader.acquire` verifies a typed proposed decomposition against the actual formula by equality of clause sets. `acquired_boundary.py` adds discovery directly from integer CNF: it finds candidate positive blocks, checks every hidden occurrence, regenerates the normalized source independently, builds the expression, and reconstructs a source witness from an available inside variable. It rejects a simple-block proposal when a protected goal mentions an eliminated coordinate.

The Python reader normalizes literal order and duplicate literals/clauses. That normalization/discovery implementation is executable-tested. The Lean reader checks the exact typed clause-set decomposition. The report does not identify those as one fully verified parser implementation.

Selected endpoints:

- `CompatibilityPush.BlockResidual.eliminate_block`
- `CompatibilityPush.BlockResidual.lift_count_exact`
- `CompatibilityPush.BlockResidual.compileResidual_eval`
- `CompatibilityPush.BlockResidual.compileResidual_nodes`
- `CompatibilityPush.BoundaryComposition.compiled_evaluation_exact`
- `CompatibilityPush.BoundaryComposition.selector_count_exact`
- `CompatibilityPush.BoundaryReader.acquired_boundary_exact`
- `CompatibilityPush.BoundaryReader.acquired_node_bound`

## 4. Composition preserves joint conditions and reconstruction

For a nonnegative integer relation \(w(x,y)\), define exact elimination by

\[
(E_Xw)(y)=\sum_x w(x,y).
\]

Nonnegativity supplies the support identity

\[
(E_Xw)(y)>0\iff\exists x:\ w(x,y)>0.
\]

Repeated elimination obeys

\[
E_Y(E_Xw)=E_{X\times Y}w.
\]

These are identities of the complete joint relation. They do not multiply separately possible conditions that might require incompatible witnesses. If a goal depends on an eliminated coordinate, it is included inside the joint weight before elimination. Only genuinely exterior factors may be pulled outside the sum.

`BoundarySequence` proves arbitrary finite repeated elimination equals the full sum and implements a recursive witness decoder with soundness, completeness, and goal preservation. Its finite sums are real operations; a small expression for the operation is not a polynomial evaluator for arbitrary inputs.

The main endpoints are `BoundaryComposition.marginal_compose`, `BoundaryComposition.project_compose_with_goal`, `BoundarySequence.eliminateAll_eq_sum`, `BoundarySequence.reconstruct_sound`, `BoundarySequence.reconstruct_complete`, and `BoundarySequence.reconstruct_with_goal`.

### Why the arithmetic boundary must be retained

For each of \(k\) inside choices, attach exclusions to two exterior variables \(p_i,q_i\). The exact boundary is

\[
R_k(y)=\bigvee_{i<k}(\neg p_i\land\neg q_i).
\]

The formal construction has \(7k+1\) source symbols and an acquired expression with \(8k+2\) nodes. In contrast, **every equivalent CNF on the same exterior variables has at least \(2^k\) clauses**.

To see the lower bound, consider the \(2^k\) assignments with exactly one true variable in every pair. Each falsifies \(R_k\). A valid clause falsified by one such assignment must contain the negation of each selected true bit: turning just that bit off makes its pair all false and makes \(R_k\) true. Consequently one valid clause cannot reject two different one-hot assignments. Selecting a falsified clause for each assignment injects these \(2^k\) assignments into the clauses of any exact CNF.

This proof is in `BoundaryCNFLowerBound.same_variable_cnf_clause_lower_bound`, with actual-source and acquired-expression bounds in the same module. It permits arbitrary clauses, positive literals, repetitions, and tautologies. It concerns an exact boundary representation without auxiliaries. The family is itself easy to satisfy; it is not a SAT decision lower bound and does not exclude auxiliary-variable or factored representations.

## 5. Universal elimination within the retained SAT translation

The retained occurrence constructor first duplicates literal occurrences and attaches private padding. The current reduction checks the actual constructor layout before removing these factors.

Each occurrence copy \(a\) has a private gadget

\[
(b\lor c)\land(d\lor e)\land
(\neg a\lor\neg b)\land(\neg b\lor\neg d)\land(\neg c\lor\neg e).
\]

Its support is true for either value of \(a\). The assignment \(b=e=0,\ c=d=1\) is always a valid reconstruction. Its exact conditional fiber counts are

\[
w(a=0)=2,\qquad w(a=1)=1.
\]

The proof removes all private gadgets simultaneously while retaining an arbitrary exterior core predicate. On the nontrivial occurrence-and-padding branch, \(L\) original literal occurrences produce \(8L\) private atoms and \(4L\) private blocks, eliminated in a linear number of local steps. Empty formulas and formulas with an empty clause use the separately retained constant two-block/four-block targets.

The two copies of each occurrence then collapse through

\[
u_o=a_{o,0}\lor a_{o,1}.
\]

Every doubled positive-block incidence and all four cross-copy exclusions factor exactly through this OR. This is not an assertion that the twins are equal in every model.

Including the private padding, the exact twin fibers are

\[
\#\operatorname{fiber}(u_o=0)=4,
\qquad
\#\operatorname{fiber}(u_o=1)=5.
\]

For a fixed surviving core model \(u\), target lifts therefore number \(\prod_o(4\text{ if }u_o=0\text{ else }5)\). These are target-model multiplicities, not counts of assignments of the original SAT formula. A translated unit clause has five target models although the original unit has one assignment on its occurring variable.

The formal semantic endpoints are `MatchingExtension.UniversalPadding.padded_source_equivalence` and `MatchingExtension.TwinFactorization.padded_twin_core_equivalence`. The executable composition uses the actual retained constructor, checks its layout, projects by OR, lifts by fixed private assignments, and finally applies the existing source-witness reconstruction.

## 6. Complete conditioned matching representation

Let \(D\subseteq V\) be a deletion set such that the exclusion graph on \(V\setminus D\) is a disjoint union of cliques. A branch is the subset \(T\subseteq D\) pinned true; all of \(D\setminus T\) is pinned false.

The branch is locally inconsistent if \(T\) contains an exclusion edge. Otherwise construct its residual source as follows:

1. Remove positive blocks already hit by \(T\).
2. In the remaining demanded blocks, remove pinned variables and every neighbor of a selected pin.
3. Keep only surviving vertices in demanded blocks, with their induced exclusions.

The exact theorem is

\[
\exists x\,[F(x)\land\operatorname{Pins}_{D,T}(x)]
\iff
\operatorname{SafePins}(T)\land\operatorname{SAT}(F_{D,T}).
\]

A residual witness lifts by restoring true pins, retaining active residual choices, and setting other variables false. Original disjoint ownership descends to residual ownership. A certified clique partition outside \(D\) supplies a valid residual partition, with inactive vertices treated as isolated labels. Recognition completeness then proves that **every residual is accepted by the actual matching recognizer**.

Thus

\[
\boxed{\operatorname{SAT}(F)
\iff
\exists T\subseteq D:\
\operatorname{SafePins}(T)\land
\operatorname{MatchingCovers}(F_{D,T}).}
\]

The number of parameter cases is exactly \(2^{|D|}\). Taking \(D=V\) gives a kernel-checked universal finite matching cover, without any unproved per-branch acquisition premise. Its universal branch count is \(2^{|V|}\), not a polynomial.

The executable acquires \(D\) by greedily packing vertex-disjoint induced three-vertex paths and deleting their union. Once no induced three-vertex path remains, every connected component is a clique. Any valid deletion set must hit each packed path, so the acquired size is at most three times the optimum deletion size. This is a polynomial acquisition algorithm with an explicit parameter-dependent readout cost.

For independent factors, the decomposition uses **every clause's incidence**, including cooccurrence in positive blocks. Exclusion components alone do not justify splitting. Independent factors can be solved separately and their witnesses combined, so their branch costs add. The implemented bound is \(\sum_j2^{k_j}\), rather than \(2^{\sum_j k_j}\).

With a requested deletion-size budget, an oversized factor returns `unsupported`. Without that budget the finite algorithm is complete. UNSAT readout verifies coverage of every branch and verifies each conflict or Hall deficiency; missing a branch is rejected.

Selected endpoints:

- `CompatibilityPush.ConditionedMatching.conditioned_source_exact`
- `CompatibilityPush.ConditionedMatching.finite_conditioning_cover`
- `CompatibilityPush.ConditionedMatching.conditioning_case_count`
- `CompatibilityPush.ConditionedMatching.conditioned_acquisition_succeeds`
- `CompatibilityPush.ConditionedMatching.modulator_matching_cover`
- `CompatibilityPush.ConditionedMatching.universal_finite_matching_cover`
- `CompatibilityPush.ConditionedMatching.universal_conditioning_case_count`
- `MatchingExtension.IndependentComposition.existence_product`
- `MatchingExtension.IndependentComposition.independent_fiber_product`

## 7. A shared polynomial-size conditional matching interface

The \(2^{|D|}\) residual formulas need not be materialized in order to represent the complete family. Keep the fixed clique components \(C_j\) outside \(D\), and use Boolean parameter bits \(\alpha_s\) for \(s\in D\). Define

\[
d_i(\alpha)=\bigwedge_{s\in B_i\cap D}\neg\alpha_s,
\]

\[
a_v(\alpha)=\bigwedge_{s\in N(v)\cap D}\neg\alpha_s,
\qquad v\notin D,
\]

\[
A_{ij}(\alpha)=\bigvee_{v\in B_i\cap C_j}a_v(\alpha),
\]

and

\[
I(\alpha)=\bigwedge_{\{s,t\}\in E,\ s,t\in D}
(\neg\alpha_s\lor\neg\alpha_t).
\]

Here \(d_i\) means that block \(i\) still requires a choice, \(a_v\) means that a residual vertex is not forbidden by a true pin, and \(A_{ij}\) is its symbolic block-to-component incidence.

For a fixed \(\alpha\), make a unit-capacity matching network whose demanded blocks are those with \(d_i(\alpha)=1\) and whose usable incidences satisfy \(A_{ij}(\alpha)=1\). Then

\[
F\text{ is SAT}
\iff
\exists\alpha:\ I(\alpha)\land
\operatorname{MaxFlow}(A(\alpha),d(\alpha))
=\sum_i d_i(\alpha).
\]

The source supplies the complete symbolic interface in polynomial size. Each owned exterior variable appears in one block/resource cell; each crossing exclusion contributes to one availability condition; demand lists contain owned pinned variables; and internal exclusions contribute directly to \(I\). Empty cells are implicit. Sharing these predicates prevents a \(2^{|D|}\)-fold representation expansion.

The actual implementation `symbolic_matching.py` stores this predicate DAG by shared incidence lists. For \(n\) occurring atoms, \(b\) blocks, and \(e\) unique exclusion edges, it has at most \(3+2n+b+e\) predicate nodes and \(2n+3e\) input references under its documented counting convention. Source data, component labels, and acquisition certificates are stored separately with polynomial size. An independent reader rebuilds the predicates from the source. Each pointwise result includes its parameter assignment, so rejection of one assignment is not reported as global UNSAT.

The implementation was checked on every acquired parameter assignment of all 1,006 graph/partition sources through four vertices, for 6,256 pointwise cases, and on ten additional edge cases. A connected 114-atom example has 51 parameters but only 314 predicate nodes and 313 predicate references. Its acquisition materializes no parameter assignments; the example evaluates one supplied assignment from a space of size \(2^{51}\).

The expression is exact and useful: it separates **acquiring the family** from **finding its accepting parameter**. Each fixed-parameter evaluation and witness lift is polynomial. The outer existential quantifier remains a genuine decision operation.

`CompatibilityPush.SymbolicMatching.source_iff_conditional_network` proves the exact covering-matching equivalence for a certified exterior clique partition. The displayed max-flow equation is its standard unit-capacity network formulation; no separate max-flow implementation is claimed as Lean-verified. `universal_conditional_representation` instantiates a valid partition for every disjoint-block, loopless source by allowing all variables as parameters. The `compile` function constructs shared demand, blocker, cell, and conflict lists directly from the source; its cached evaluator has exact indicator semantics.

The dense finite Lean representation has the proved storage bound

\[
\operatorname{storageUnits}(\operatorname{compile})
\le (n+1)L+n^2+|E|+3n+2b+bn,
\]

where \(L=\sum_i|B_i|\). This is `compiled_storage_polynomial` and counts the explicitly declared identifiers, headers, and list entries. The sparse Python DAG bound above uses a different representation and is checked separately; it is not substituted for the formal dense-storage theorem. No claim of a polynomial algorithm for the existential parameter readout is made.

## 8. The exact cost theorem and the remaining obligation

Let \(N\) measure the original encoded source, and suppose the acquired independent factors satisfy

\[
|J|\le N,\qquad 2^{k_j}\le N^c,
\qquad \operatorname{localWork}_j\le N^d
\]

for fixed constants \(c,d\). The formally proved conditioning-budget bound is

\[
\sum_{j\in J}2^{k_j}\operatorname{localWork}_j
\le N^{c+d+1}.
\]

For this total-cost interpretation, local work includes residual construction, recognition, predicate substitution, matching/certificate production, certificate readout, reconstruction, and the corresponding bit costs. Original-source translation and constructor-layout revalidation are charged to the outer polynomial term. Adding that polynomial source acquisition gives polynomial total work on the acquired class. A sufficient condition is a logarithmic maximum local deletion size, with constants independent of the source. The theorem is `IndependentComposition.polynomial_budget_of_local_bounds`; its local bounds remain hypotheses, and the implementation's bit-cost analysis is a written argument rather than a newly formalized machine clock.

### The current parameter is not universally logarithmic

This failure persists after eliminating all translation padding and collapsing the occurrence twins. Consider

\[
F_m=\bigwedge_{i=1}^m
[(x_i\lor y)\land(x_i\lor y\lor z_i)\land(\neg x_i\lor y)]
\land(\neg y\lor z).
\]

The reduced occurrence source has \(7m+2\) atoms and \(25m+3\) source symbols, with one full clause-incidence component. Its exclusion graph consists of \(m\) disjoint \(K_{2,1}\) stars for the \(x_i\), one \(K_{1,3m}\) star for \(y\), and isolated pure-positive occurrences. Exactly one deletion per nontrivial star suffices and at least one is required. Hence its optimum deletion size is \(m+1\), while the implemented greedy packing acquires \(3(m+1)\) vertices.

The original source is satisfied by \(y=z=1\). This is a counterexample to a proposed logarithmic bound on the current reduced-source parameter, not a runtime lower bound for the program or for arbitrary SAT algorithms. Other lawful preprocessing, including the earlier Horn normalization, can simplify this easy family. The actual constructor, reduction, and decomposition were checked for \(m=1,2,4,8\), without enumerating the exponential branch family.

### The exact missing operation

For the compact conditional matching interface, the remaining task is to acquire an accepting parameter assignment and covering matching, or to acquire a sound complete rejection of all parameter assignments, within one fixed polynomial budget. Explicit conditioning supplies such a rejection with a potentially exponential list. A compact all-parameter rejection would need its own proved representation, acquisition, and evaluation costs.

The universal polynomial-size representation and the parameterized complete evaluator do not supply this uniform existential readout. This report establishes neither a universal polynomial SAT algorithm nor a resolution of P versus NP.

## 9. Receiver requirements can force excessive representation

The recovered representative-row theorem is retained, with its acquisition and rank premises visible. A new exact example shows why those premises cannot simply be assigned polynomial bounds.

Take a matching source with \(2k\) blocks and \(2k\) clique resources and cut after \(k\) blocks. Prefix choices can use any \(k\)-subset \(S\) of the resources. A suffix using a \(k\)-subset \(T\) is compatible exactly when

\[
S\cap T=\varnothing\iff T=[2k]\setminus S.
\]

The matrix indexed by canonical prefix and suffix choices for these \(k\)-subsets is a permutation matrix with \(\binom{2k}{k}\) rows and columns. Its rank over every field is exactly \(\binom{2k}{k}\). If a representative family must retain actual prefix rows and preserve every fixed complementary suffix, every such subset state is necessary. Ordered choices that use the same resource subset can have duplicate rows; the theorem does not require retaining all of those equivalent orderings.

`ContinuationSeparation` proves the actual choice enumerations, compatibility identity, exact representative count, row independence, and matrix rank. The source has polynomial size and is decidable by ordinary matching. Thus this is a lower bound on an unnecessarily demanding interface, not on SAT decision. A receiver that asks only for existence can avoid preserving all those distinctions, provided its different acquisition and readout procedure is actually supplied.

## 10. Validation and reproducibility

The final verification inventory is generated from source hashes, fresh build receipts, and public theorem axiom reports. Each deliberately false control must fail because the Lean kernel proves its proposition false; setup failures, missing imports, and unknown names do not count as successful controls.

The extension uses Lean 4.36.0 and the same pinned PvsNP/Mathlib dependency environment as the prior checkpoint. `HallFinite.lean` is an unchanged copy of the pinned Mathlib finite Hall theorem, retained with its original copyright header. It is an upstream dependency, not counted as a new authored proof module.

All new standalone modules were rebuilt with warnings treated as errors. The complete consolidated source is checked separately, and every recorded public endpoint is audited. Only the standard dependencies `propext`, `Classical.choice`, and `Quot.sound` are permitted. There are no `sorry`, `admit`, added axioms, or `native_decide` proofs in the extension.

Executable checks include exhaustive small graph/partition sources, direct source-CNF composition, corrupted certificates, boundary counting and reconstruction, malformed boundary proposals, and a larger acquired matching instance. Their exact counts and implementation hashes are in the final inventory and JSON receipts. Exhaustive finite tests support the implementation checks; they are not presented as proofs for all input sizes.

The archive provides the separate source modules, consolidated Lean source, Python programs, replay scripts, false controls, source hashes, test receipts, and retained historical work. `replay_extension.py` accepts explicit toolchain/dependency paths and performs a fresh extension and complete-source replay. The earlier `horizon/replay_complete.py` remains available for rebuilding the prior standalone dependency closure.

### Formalization boundary

The kernel verifies the mathematical source relations, acquisition/reader correctness, matching alternatives, boundary programs and counted traversals, finite composition, and displayed conditional budgets. The Python augmenting-path producer, graph-discovery implementation, normalization, and full all-CNF composition have executable tests and written correctness arguments. They are not asserted to be a fully kernel-verified Python interpreter, a verified bit-machine compiler, or a proof of a universal polynomial machine clock.

## 11. Relation to primary literature

The design follows established exact elimination and parameterized-algorithm principles while making the source interfaces, hypotheses, and cost obligations explicit.

- Rina Dechter, *Bucket elimination: A unifying framework for reasoning* (1999), presents elimination and conditioning together and identifies induced-width dependence. This supports keeping symbolic factor representation separate from the cost of eliminating all remaining variables. [Primary paper](https://ics.uci.edu/~dechter/publications/r76A.pdf).
- Anudhyan Boral, Marek Cygan, Tomasz Kociumaka, and Marcin Pilipczuk, *Fast branching algorithm for Cluster Vertex Deletion* (2013), studies deletion to disjoint unions of cliques with explicit parameterized cost. The present elementary path-packing acquisition is used for its short source certificate; the stronger literature algorithm is not silently substituted into the implementation. [Primary paper](https://arxiv.org/abs/1306.3877).
- Hans L. Bodlaender, Marek Cygan, Stefan Kratsch, and Jesper Nederlof, *Solving weighted and counting variants of connectivity problems parameterized by treewidth deterministically in single exponential time*, develops rank-based representative partial solutions with width-dependent bounds. [Primary paper](https://arxiv.org/abs/1211.1505).
- Fedor V. Fomin, Daniel Lokshtanov, Fahad Panolan, and Saket Saurabh, *Efficient Computation of Representative Families with Applications in Parameterized and Exact Algorithms*, gives representative-family bounds of \(\binom{p+q}{p}\) and construction time polynomial in that size, the input-family size, and field-operation cost. Those are explicit parameter costs, not an automatic polynomial bound in an arbitrary compact source. [Primary paper](https://sites.cs.ucsb.edu/~daniello/papers/efficientRepSetJ.pdf).

No external theorem was added as an unproved Lean axiom. No mathematical priority claim is made for these constructions.
