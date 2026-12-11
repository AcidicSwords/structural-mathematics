# Source-checked Hall learning and exact pin profiles

## What advances beyond the conditional representation

The earlier compiler constructs one compact conditional matching interface. This continuation extracts a source-valid parameter constraint from a failed matching and uses those constraints in an explicit, proof-producing parameter search. A failed point no longer needs to reject only itself: one checked Hall cube can exclude many parameter assignments. Learned unit clauses eliminate a parameter value while preserving every original source model.

Separately, an exact pin-profile law transports models between parameter assignments. Equal profiles yield a genuine conditional-fiber bijection, including exterior goals and counts. This is stronger than a satisfiability-only matching reduction. It does not make the acquisition of all distinct profiles or their multiplicities free.

The code is `hall_learning.py` and `pin_profiles.py`. Their dependencies are the retained source-acquired symbolic/matching modules. All local dependency paths derive from `__file__`; no former host directory is embedded. `test_hall_learning.py` writes the source-hash-bound `hall_learning_checks.json` receipt.

These are source-bound instances of established Hall explanations, lazy clause generation, and logical decomposition ideas. No novelty claim is made for those general methods; the literature baseline is recorded below.

## 1. A Hall deficit gives an exact rejected region

Use the preceding lawful source grammar: disjoint positive blocks B_i, actual loopless exclusion edges, an acquired deletion set D, and a certified fixed clique partition C_j of the exterior graph. A complete pin assignment is its true set T contained in D. The earlier matching theorem requires internal pin safety as well as a matching covering the demanded blocks.

Let U be original block indices and R fixed exterior resource labels, with |R|<|U|. Write

\[
P_U=\bigcup_{i\in U}(B_i\cap D),
\qquad
C_{U,\overline R}=\{v\notin D: v\in B_i\text{ for some }i\in U,
\ \operatorname{label}(v)\notin R\}.
\]

The following parameter region has no source model:

\[
H_{U,R}(T)=
(T\cap P_U=\varnothing)
\ \land\
\bigwedge_{v\in C_{U,\overline R}}
\bigl(T\cap N_D(v)\ne\varnothing\bigr).
\]

Indeed, every block of U is still demanded. Every candidate outside R is blocked by a true pin. A source model would therefore give |U| distinct resources within R, contrary to |R|<|U|. This argument rejects the whole region, including pin sets not examined during discovery. Internal pin safety is still required when recognizing feasible parameters; it is not needed to make this particular rejection sound.

Conversely, a failed conditional matching supplies such a region by Hall's theorem: retain its demanded block set U and its actual fixed-label neighborhood R. The implementation maps the matching backend's residual row indices back to the original block indices and recomputes fixed resource labels from actual cell witnesses.

The corresponding formal layer is `../lean/SymbolicHall.lean`: it characterizes matching failure by a Hall separator and matching success by the complete finite family of cut conditions. That complete reference family may be exponential; the lazy algorithm does not construct it.

## 2. From a rejected region to an ordinary learned clause

Choose B contained in D such that every v in C_(U,not R) has a neighbor in B. The source-valid ordinary clause is

\[
L_{U,R,B}(\alpha)=
\bigvee_{s\in P_U}\alpha_s
\ \lor\
\bigvee_{t\in B}\neg\alpha_t.
\]

If this clause is false, all demand pins in P_U are false and all blockers in B are true, so the entire Hall region holds. Therefore every original source model satisfies the learned clause. Adding it preserves arbitrary protected predicates on that same model; this preservation does not alter any source variable.

At a failed parameter T, the choice B=T always covers every candidate outside R. Thus a source-checked clause that rejects the current parameter always exists. The producer obtains a smaller B by checked greedy deletion; it never invokes a minimum-hitting-set oracle. Since T avoids P_U, the learned clause has no opposite-polarity duplicate variables and has at most |D| literals. The cube it rejects has exactly 2^(|D|−|P_U|−|B|) complete Boolean parameter assignments. Some may also violate internal safety; the cube count is a parameter-space measure, not a count of source models.

`verify_cube` rereads **every actual source candidate** outside R. It checks the parameter domain, strict deficiency, the positive demand-pin set, and the blocker coverage. It does not inspect only the chosen representative in a cell. It also checks a private candidate witness for every retained blocker, certifying inclusion-minimality of the produced hitting set. Inclusion-minimality is not a claim of minimum cardinality and is unnecessary for logical soundness.

### Checked greedy shrinking

Initially count how many currently selected pins block each candidate. For each candidate, also list those selected blockers. A blocker can be deleted when all candidates it touches still have another blocker. When a blocker must be retained, a candidate with exactly one remaining blocker is its private witness. Counts only decrease, so that witness remains private throughout later deletions.

After source-list setup and canonical ordering, the number of inspected incidence references is linear in the relevant candidate/blocker incidence. Sorting costs O(k log k), and source verification and construction are charged separately. The `hitting_incidence_visits` counter records this declared subset of operations, not a whole machine clock.

The main formal counterparts in `../lean/HallCubes.lean` include `source_model_satisfies_checked_clause`, `nonmatching_has_violated_cube`, `rechecked_blockers_give_sound_clause`, `falsified_clause_width_bound`, and `cube_clause_preserves_goal_models`. Minimality is not assumed by the source theorem: any source-rechecked covering blocker set is lawful.

### Essential negative controls

Take blocks (4,5) and (1,2,3,6), with exclusion edges 12,23,14,35,45. The actual greedy deletion set is D={1,2,3}. At T={1,3}, both candidates 4 and 5 are blocked. The valid learned clause is not alpha1 or not alpha3. Keeping only candidate4 would incorrectly learn not alpha1: T={1} has the genuine source model with atoms1 and5 true.

Positive demand pins are equally essential. The Hall-unit family below has a valid source model with alpha1=true. Its correct learned unit is alpha1. Omitting that positive literal would produce an invalid empty clause. By contrast, an actual empty positive block has a valid empty Hall clause, and the reader accepts that degenerate case.

## 3. Explicit lazy search and complete rejection certificates

`solve_lazy` starts with the actual negative clauses for conflicts inside D. It then repeats:

1. Run the implemented parameter DPLL engine on those clauses and the checked learned clauses.
2. If the engine produces a parameter assignment, evaluate its actual conditional matching interface.
3. Return an original source model on success. Otherwise learn and verify a Hall-cube clause false at the current parameter.
4. If parameter DPLL proves its clause set unsatisfiable, return its complete refutation tree together with all source-checked Hall certificates.

The DPLL engine is present in this file; it is not an external SAT oracle. Search and refutation reading use explicit stacks, so a long chain of unit steps does not depend on the Python recursion limit. Both satisfiable and contradictory 1,101-parameter unit chains are checked. A refutation leaf names a clause falsified by its current partial assignment. A unit node records the actual clause that forces its chosen literal. A split node includes both Boolean children. The independent reader checks each of those conditions. A missing split branch is rejected. The reader performs no search for a missing branch and does not treat failure of one candidate as global UNSAT.

Every original source model restricts to a safe parameter satisfying every learned clause. Therefore a complete parameter-CNF refutation rejects every possible source model. Conversely, a satisfiable source always leaves its true parameter assignment feasible in the evolving master clauses. A new clause excludes its discovery parameter, so no complete parameter can be queried twice. There are at most 2^k matching queries, where k=|D|. This is a finite progress theorem, not a polynomial query bound.

The implemented search restarts DPLL after learning a clause. Its total parameter work is not bounded by the cost of a single DPLL run. Explicit search-node and matching-query caps return `unsupported` when reached; neither cap creates an UNSAT claim.

## 4. Full cost and certificate scope

Let N be the encoded source size, k the acquired number of parameters, Q the actual matching-query count, M the number of learned cuts, D_i the number of nodes in parameter-search invocation i, and P the node count of the final UNSAT tree when one is returned. Source identifiers have their original input bit lengths; counts and masks occupy O(poly(N)) bits in the operations described here.

The total work is

\[
T_{\rm acquire}(N)+
\sum_i\left[
T_{\rm DPLL,i}+T_{\rm matching,i}+T_{\rm learning,i}
+T_{\rm source/check,i}\right]
+T_{\rm final\ certificate}.
\]

The summands are actual operations. They include residual construction, source/interface and cube checking, matching/Hall readout, sorting, copying partial assignments, constructing proof nodes, and rebuilding the accumulated certificate records. Original constructor-layout revalidation and witness lifting, when the universal translation is used, are polynomial source operations outside this search sum.

A conservative polynomial-overhead bound for this implementation is

\[
T\le \operatorname{poly}(N)\left[
1+Q^2+(Q+1)\sum_iD_i+P\right].
\]

The Q² term covers repeated preparation/copying of the growing learned-clause and certificate lists. A DPLL node scans the current master clauses, of total length at most O(N+Mk), and copies at most k parameter entries. The `(Q+1) sum D_i` term therefore charges the growing clause database rather than concealing it. Source acquisition is polynomial (the retained greedy path packing has a coarse O(n^4) triple-check bound); each matching, learning, source-checking, and certificate-checking operation has polynomial cost in N. This is a written bit-cost analysis, not a formalized Python machine clock.

The counters report selected operations: parameter nodes, literal reads, unit steps, splits, copied assignment entries, matching-edge scans, obstruction triple visits, and hitting-set incidence visits. They are not presented as exact total runtime. `queried` additionally stores Q actual parameter vectors, costing O(Qk) entries. The peak search/proof storage is bounded by polynomial overhead in N times 1+Q+max_i D_i.

The final UNSAT reader has cost polynomial in N times 1+M+P. It checks every learned certificate and the full returned tree without calling parameter search. Thus a small certificate is not automatically a small acquisition cost: all earlier DPLL work remains in the total.

For an individual DPLL call, the Boolean recursion has at most 2^(k+1)−1 nodes. Restarting it can make the sum of node counts as large as Q times this bound. The earlier complete conditioning algorithm's poly(N)·2^k guarantee is **not** silently reassigned to this restart learner. Polynomial total work would follow from polynomial bounds on the actual learned/query count and accumulated search/proof work; no universal bounds of that kind have been established.

## 5. A source family with genuine large-cube elimination

For m≥1, place parameter vertices1,...,3m on a path. Add one exterior clique {a,b,c}, and private isolated exterior atoms z_0,...,z_(m−1). The positive blocks are

\[
(1,a),\quad (b,c),\quad
(\{3j+1,3j+2,3j+3\}\setminus\{1\})\cup\{z_j\}
\quad(0\le j<m).
\]

All atoms have one owner, no source clause is a unit, and the full clause-incidence graph is connected. The greedy acquisition deletes the whole 3m-vertex path. At the all-false parameter assignment, the first two blocks demand two resources but both have access only to the single clique {a,b,c}. Their Hall cut gives the learned unit alpha1. There are no candidates outside that cut resource, so the blocker set is empty.

The unit rejects all 2^(3m−1) parameter assignments with alpha1=false. The next matching query succeeds. The test at m=64 has259 atoms,907 source symbols and192 parameters. It uses2 matching queries,1 learned cut,384 DPLL nodes and110399 recorded literal reads. The acquired parameter space has2^192 elements. These counts show what this exact example does; they are not extrapolated to a universal running-time claim.

## 6. Exact dominance and equality of pin profiles

For a specified pin set T define

\[
\operatorname{Covered}(T)=\{i:B_i\cap T\ne\varnothing\},
\qquad
\operatorname{Forbidden}(T)=N(T)\cap(V\setminus D).
\]

The second component includes **all exterior atoms**, including unowned ones. Suppose T_1,T_2 are subsets of D, T_2 is internally safe, and

\[
\operatorname{Covered}(T_1)\subseteq\operatorname{Covered}(T_2),
\qquad
\operatorname{Forbidden}(T_2)\subseteq\operatorname{Forbidden}(T_1).
\]

Given any source model pinned by T_1, overwrite only D with T_2. Every block formerly covered by a pin remains covered; every other formerly required positive witness remains outside D. No newly selected pin forbids an exterior true bit that was previously allowed, and T_2 has no internal conflict. The resulting assignment is a source model with exactly the same exterior coordinates.

This transport is injective on the T_1-pinned fiber: all its members already have the same D coordinates, and the map retains every exterior coordinate. Consequently the conditional model count cannot decrease. Any goal depending only on exterior coordinates is preserved. The mathematical theorem does not need disjoint ownership, looplessness, or a clique partition; the Python checker accepts the inherited source grammar and additionally checks safety of both specified pin sets.

When the two profiles are equal and both pin sets are safe, overwriting in the opposite direction is the inverse map. The two conditional fibers therefore have equal raw counts, including any exterior-invariant goal. This is a genuine bijection, unlike the sparse matching witness normalization. The formal source is `../lean/PinProfile.lean`, including `dominant_pins_transport_model`, `dominant_fiber_count_le`, `equalProfileFiberEquiv`, and `equal_profile_conditional_counts`.

To count the full source by profile representatives, one must still multiply each conditional fiber by the number of safe pin sets with that profile, and sum over the actual profile classes. Neither the class list nor those multiplicities are provided for free by this identity.

### Profile boundaries and counterexamples

Dropping internal safety is invalid: coverage and exterior-neighbor information alone do not detect an edge whose two endpoints were both selected inside D.

Ignoring unowned exterior vertices loses exact counts and goals. For blocks(2,3) and edges12,23,14, the greedy deletion set is {1,2,3}, and exterior atom4 is unowned. Pin sets{3} and{1,3} cover the same block, but their conditional source fibers have sizes2 and1: selecting1 forbids atom4. Their full profiles correctly differ.

A terminal profile is also not automatically a congruence for adding later pins. For blocks(1,2),(3,4) and edges12,23, the actual deletion set is {1,2,3}. Prefix selections{1} and{2} have equal covered/exterior profiles. Appending pin3 is safe in the first case and conflicting in the second. A lawful prefix dynamic program must also retain blocked **remaining D pins**. The separate profile-acquisition implementation retains that information, checks its transition recurrence, and charges every retained state and transition.

Finally, the number of terminal profiles can itself be exponential. Put the3m parameter vertices on a path and give each triple its own block containing that triple and a private isolated exterior z_j. The source has4m atoms,14m−3 symbols, and one full incidence component. The acquired D is the whole path. Selecting the first vertex of each triple in any chosen subset gives a safe parameter set with exactly that subset of blocks covered; every exterior-neighbor set is empty. There are therefore exactly2^m distinct safe terminal profiles. Every safe pin set extends by choosing all z_j. This is an output-size obstruction to enumerating this particular complete profile representation, not a SAT-decision lower bound.

### Source-acquired existence frontiers and a checked limit

The prefix key can be pruned by a checked simulation: a replacement covers at least the old blocks and blocks no additional future pin or exterior atom. This reduces the preceding exponential complete-profile family to maximum width 2 for every m, with `4m+1` total retained states and `7m` transitions. It preserves existence and exterior goals, not profile multiplicities or raw counts.

A separate connected source family has incompatible coverage and exterior-blocking signatures and forces at least `2^m` raw terminal states under this same relation. The actual measured widths for m=1 through 8 are 3,8,21,55,144,377,987,2584. A variant supplies the same incompatible coordinates in actual occurrence-translated cores, after the retained padding and twin eliminations. The compiler's subsequent pure-literal pass eliminates both displayed families entirely, so these examples do not establish a bound against the full preprocessed compiler.

`FRONTIER_LIMIT.md` gives the complete source construction, the all-m proofs, measured state and comparison costs, the actual translated-core coordinate check, and the lawful pure-elimination argument. `frontier_antichain_fixture.json` contains explicit source clauses. `frontier_review_checks.json` binds the review to the current source hashes. The universal total-cost obligation concerns the states and comparisons surviving the actual lawful preprocessing, or a stronger exact readout with a proved bound.

## 7. Verification evidence

The executable receipt records:

| Check | Result |
|---|---:|
| All graph/partition sources through four atoms | 1,006;585 SAT,421 UNSAT |
| Matching queries across that corpus | 2,034 |
| Learned Hall cuts | 1,449 |
| Actual parameter DPLL nodes | 7,402 |
| Parameter literal reads | 35,673 |
| Specified pin profiles | 6,256 |
| Dominance relations checked | 8,763 |
| Actual model transfers checked | 2,882 |
| Equal-profile fiber-count checks | 5,782 |
| Arbitrary original-CNF translation/composition cases | 463;405 SAT,58 UNSAT |

The checks use direct original-clause model enumeration as the small reference, rather than the matching residual to define the expected answer. They also validate actual witness reconstruction into the retained padded target and then the original source. Separate negative controls reject representative-only cuts, omitted demand pins, malformed certificates, incorrect private witnesses, a missing DPLL split branch, and non-Boolean model values. Empty blocks and valid empty learned clauses are covered. The profile/output example is enumerated only in the small reference tests, with its enumerated assignment count disclosed in the receipt.

The Hall, cube and abstract learning laws are formalized separately. The Python DPLL engine, hitting-set producer, source integration, and complete bit-cost analysis have independent executable checks and written proofs; they are not presented as a kernel-verified Python interpreter.

## 8. Primary literature baseline

- Jean-Charles Régin, *A Filtering Algorithm for Constraints of Difference in CSPs*, AAAI1994. Matching provides an efficient allDifferent consistency method instead of listing all allowed tuples. [Primary paper](https://cse.unl.edu/~choueiry/Documents/ReginAAAI-1994.pdf).
- Nicholas Downing, Thibaut Feydy, Peter J. Stuckey, *Explaining alldifferent*, ACSC2012. Hall sets and domain restrictions provide explanations for propagation and failure in lazy clause generation. This is the closest direct baseline for Hall-derived clauses. [Author paper](https://people.eng.unimelb.edu.au/pstuckey/papers/alldiff.pdf); [author-institution publication record](https://research.monash.edu/en/publications/explaining-alldifferent/).
- The same authors, *Explaining Flow-Based Propagation*, CPAIOR2012,146–162. Flow-based propagators produce explanations for a lazy clause generation solver. [Author paper](https://people.eng.unimelb.edu.au/pstuckey/papers/explaining_flow.pdf); [author-institution publication record](https://research.monash.edu/en/publications/explaining-flow-based-propagation/).
- Olga Ohrimenko, Peter J. Stuckey, Michael Codish, *Propagation via Lazy Clause Generation*, Constraints14(3),2009,357–391. Propagation rules become clauses as they are needed, avoiding an eager translation of every possible rule. [Author paper](https://people.eng.unimelb.edu.au/pstuckey/papers/constraints09.pdf); [author-institution publication record](https://research.monash.edu/en/publications/propagation-via-lazy-clause-generation/).
- John N. Hooker, Greger Ottosson, *Logic-based Benders decomposition*, Mathematical Programming96,2003,33–60. Its inference-dual formulation obtains cuts from logical subproblem deductions and includes SAT as an example. [Primary publisher](https://link.springer.com/article/10.1007/s10107-003-0375-9).
- Laurent Doyen and Jean-François Raskin, *Antichains for the Automata-Based Approach to Model-Checking*, LMCS5(1:5),2009. Simulation-compatible closed sets can be represented by incomparable elements; effective operations and representation sizes require their own analysis. [Primary publisher](https://lmcs.episciences.org/1027); [primary paper](https://lmcs.episciences.org/1027/pdf).
- John N. Hooker, *Logic-based Benders decomposition for large-scale optimization*,2019. The author survey also distinguishes repeated master solves from branch-and-check. [Author preprint](https://arxiv.org/abs/1910.11944).

Some author-hosted PDF endpoints currently present a security interstitial on direct opening; their indexed primary text and institutional publication records were used for the stated scope. No result from this literature is inserted as an unproved formal axiom, and none of these baselines supplies a universal polynomial bound on this continuation's learned-cut count or accumulated parameter search.
