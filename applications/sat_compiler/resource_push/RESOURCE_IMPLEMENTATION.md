# Source-acquired guards, resource remapping, and complete binary-source readout

## Result and executable scope

`guard_frontier.py` implements an existence-preserving frontier for the existing disjoint-positive-block / negative-edge grammar. It acquires inclusion-minimal remaining-pin guards from actual source candidates, compares states by an acquired injective resource remapping with reserved witnesses for lost covered rows, and retains a direct replacement certificate for every generated candidate. It stores actual prefix representatives and every surviving source candidate, including candidates whose guard is redundant. Its independent receipt reader reconstructs the source frame, each actual prefix, every generated transition, every guard obligation, and the full terminal rejection cover.

`binary_source.py` supplies a complete polynomial receiver for source CNF whose clauses have size at most two. It acquires the source implication graph and exact reflexive reachability by breadth-first search. A different, bitset Warshall implementation replays reachability in the reader. Predecessor/SCC ranks construct a source model, or explicit opposite-literal paths certify a contradiction. This receiver is called before occurrence translation by the default compiler.

The default `hall_push/compiler_frontier.py` entry point is now `solve_cnf(formula, backend='resource')`. The explicit `backend='profile'` option retains the previous occurrence/profile route for comparison. Arbitrary source CNF outside the binary class still goes through the immutable occurrence constructor, checked padding/twin reduction, source-scoped pure elimination, full incidence components, and the new resource frontier. Unknown dispatch tags, incompatible backend receipts, and hidden pure continuations reject.

These are existence interfaces. Guard equality and resource remapping do **not** preserve raw source-model counts or arbitrary goals on named exterior atoms. The binary receiver does not establish a polynomial bound for the remaining arbitrary-CNF route. The Python acquisition and receipt readers are executable, tested adapters to the accompanying mathematical contracts; they are not themselves extracted or kernel-verified programs.

## 1. Source binding and complete guard acquisition

A `SourceFrame` records the exact signed source clauses and SHA-256 of their canonical signed-hexadecimal encoding, its disjoint positive blocks, all negative exclusion edges, all source atoms, a distinct sorted pin sequence, and the connected components of the exterior exclusion graph. Each exterior component must be a clique. The partition includes unowned exterior atoms, although only owned candidates can satisfy a positive block.

`source_binding.py` uses a version prefix, clause brackets, and a signed hexadecimal token with a separator for every full literal. Empty clauses, order, repetitions, and signs remain distinguishable, and the encoding size is linear in the source bit length. This avoids Python's decimal-integer conversion cap: a legal literal `1 << 20000` previously failed under `json.dumps`. The focused regression now checks that label and adjacent/sign-changed labels through binary and nonbinary compiler SAT/UNSAT decisions and direct frames, without changing the interpreter's conversion setting. Exact source-tuple comparisons remain part of the readers; the digest does not substitute for them.

The production frame uses the previously acquired and independently checked symbolic-matching deletion set and exterior partition. `acquire_frame` also accepts any explicitly supplied pin set whose exterior clique condition checks. This is useful for source examples such as C4; it does not pretend that every such pin set is the greedy obstruction packing.

At cut `i`, a stored representative is an actual selected subset of the first `i` pins. `source_prefix` reads its source exclusions to check safety, acquires its covered-block mask `C` and remaining-pin conflict mask `H`, and scans **every** owned exterior source candidate. For every uncovered block `b` and resource `q`, it retains the candidates `v` in that cell satisfying

`N(v) ∩ selected_prefix = ∅`.

Their guards are `N(v) ∩ remaining_pins`. The state stores the inclusion-minimal distinct guards; its `PrefixWitness` stores the complete actual `(block, resource, atom, guard)` list. Therefore an exterior witness is available under any selected suffix `S` exactly when some stored minimal guard is disjoint from `S`. The minimalization is exact because every discarded guard contains a retained one. No assignment table or SAT decision is consulted to acquire these guards.

The local recurrence erases the processed pin from every guard on a skip. On a take it first removes candidates and guards containing that pin, then erases the pin, minimizes, and drops covered rows. Future conflict masks are updated from actual pin adjacency. The verifier deliberately does not use this transition procedure: it recomputes each target from the actual selected prefix and the complete source candidate list.

The recorded transition list includes every safe skip/take edge and its actual prefix witness, including two edges that merge into one equal state. Thus equality merging does not hide an unchecked representative. Distinct states retain deterministic actual representatives; every retained representative must equal the regenerated candidate representative.

### Strictly coarser equality: the C4 control

Take blocks `(p,q)` and `(v,w)`, exclusions `pq`, `vw`, `pv`, `qw`, and pins `(p,q)`. After selecting `p`, only exterior witness `w` remains; after selecting `q`, only `v` remains. The old forbidden-exterior masks differ. The new terminal covered masks and the single resource guard cell agree. The source has two models, while the frontier keeps one terminal state. A goal requiring the omitted exterior witness can be lost. The executable receipt records the actual source, both masks, and the lost goal; this is an explicit scope control, not a claim of count or exterior-goal equivalence.

## 2. Acquired resource remapping and reservations

For a proposed replacement of state `A` by state `B`, the implementation first requires `H_B ⊆ H_A`. It computes

- `J`: rows uncovered in both states;
- `K = C_A \ C_B`: rows whose coverage is lost;
- `Q_A`: resource labels appearing in a nonempty guard cell of `A` in a row of `J`.

The bipartite left domain is the **tagged disjoint union** of `Q_A` and `K`. A resource edge `q → r` exists exactly when, for every common row and every guard `g` in the corresponding A cell, a B-cell guard `h ⊆ g` is acquired. A reservation edge `k → r` exists only when the B cell of row `k` has an empty guard. Every acquired edge carries actual A/B source atoms realizing its guard obligations, or the actual empty-guard reservation atom.

Augmenting paths acquire a matching covering the entire left domain. Injection is checked jointly across resource and reservation tags. Consequently remapped old resources cannot collide with each other or with a reserved witness. This is stronger than independently matching each row, and stronger than checking reservations separately. The test suite contains a true nonidentity two-resource permutation, a valid lost-row reservation, and a source where the remapped resource and reservation would collide.

The producer indexes actual source rows before comparing resource pairs. A possible target must occur in every required row; choosing one sparsest required row omits only pairs already disproved by an empty target cell. The reader checks every required guard on each matched edge directly, without trusting this search optimization.

### Primitive certificates are genuinely nontransitive

An actual source counterexample is

`((1,2,3), (-1,-6), (-5,-6), (-4,-3))`, pins `(1,4,5,6)`, cut `3`.

Use prefix masks `A=4`, `B=1`, `C=2`. Certificates `A → B` and `B → C` exist, but `A → C` does not: A has two useful resources in the remaining row, whereas C has only one. The reverse `C → B` also fails the remaining-conflict condition. These facts are checked in `test_resource_frontier.py` and independently reviewed in the accompanying audit.

The pruning code therefore never treats the primitive comparator as a partial order. Each retained target owns a group of all candidates currently mapped to it. A new state may remove that target only after **every group member** acquires its own direct certificate to the new state. Otherwise the old target remains. In the displayed insertion order `B,A,C`, both B and C must remain; A continues to point directly to B. Comparison results are cached within the layer, and group lists partition the candidates, so there are at most `C_i²` comparator acquisitions and quadratic logical grouping work for `C_i` distinct candidates. These event counts do not assume constant-time worst-case dictionary lookup; Section 5 charges its additional overhead.

## 3. Complete readout and the cheap positive probe

At a terminal state every surviving guard is empty. The solver selects an actual source candidate for each surviving cell and forms the corresponding source-derived matching instance. A positive matching is lifted to all source atoms, with unused atoms false, and checked against the original component source. A negative matching receipt contains a genuine Hall deficit.

For a frontier UNSAT receipt the reader requires a checked rejection for **every** retained terminal state. It verifies the whole automaton and every candidate replacement before accepting that cover. Omitting a terminal outcome, fabricating a Hall demand, inventing a guard witness, or changing the source hash is rejected by the recorded negative controls. A positive receipt must end at its actual successful outcome; an unvalidated suffix of outcomes is not accepted.

Before acquiring a frontier, `solve_frame` tests the actual assignment in which every pin is false. If matching succeeds, its source-bound positive certificate suffices and the frontier is never acquired. If it fails, that failure is only a rejected assignment: it is charged and checked, and the full frontier continues. A failed probe cannot become an UNSAT receipt. Raw experiments call `acquire_frontier` directly, or use `solve_frame(..., initial_probe=False)`, so this optimization does not conceal representation width.

## 4. Complete binary-CNF source receiver

For sorted source atoms `a_0,...,a_(n-1)`, positive literal `a_i` has index `i` and its negative has index `n+i`. A source clause `(u,v)` contributes implications `¬u → v` and `¬v → u`; a unit clause is treated as `(u,u)`. Empty clauses receive a separately source-checked immediate negative receipt. Repeated literals and tautologies retain their actual source occurrences, even if the graph has duplicate edges.

Breadth-first search from every literal produces complete reflexive reachability `R` and predecessor paths. For `m=2n`, define

`rank(a) = m * |{u : R(u,a)}| + min {u : R(a,u) and R(u,a)}`.

The second term is an actual SCC representative. A source variable is true when its positive literal has larger rank than its negative. Predecessor inclusion makes ranks monotone along implications; strict inclusion separates distinct SCCs connected by a path, and disjoint SCC minima break remaining ties. Complement-reversal of source implication reachability then makes this truth assignment implication-closed whenever opposite literals are not in one SCC. The producer rechecks the resulting source valuation.

If opposite literals are mutually reachable, the receipt supplies actual source-edge paths in both directions. The reader independently reconstructs every source implication, recomputes the complete reachability table with Warshall, reacquires the ranks, and checks either those paths or the exact rank-induced source valuation. It rejects missing reachability, invented reachability, wrong ranks, malformed paths, hidden source strengthenings, and unknown modes. The accompanying Lean contract treats an exact closure as carrying completeness and actual source-path soundness. The Python Warshall recurrence is separately executable evidence; it has not been replaced by an unverified native proof oracle.

The additional `BinaryAcquisition.lean` module constructs a concrete vector-of-vector table from the actual source, proves the Warshall update/closure laws, and supplies that closure certificate internally. Its `acquired_source_sat_iff` therefore has no supplied-table or supplied-path premise. Its materialization schedule contains exactly `m²+m³` cells. This kernel-checked finite algorithm is separate from the Python implementation and its machine runtime.

For `V=2n` literals and `E` unique implication edges, acquisition performs `O(V(V+E)+V²)` graph/rank work, plus sorting and source-integer costs. Its closure uses `V²` bits; producer BFS parents use `O(V²)` indexed entries. The reader has a conservative `O(V³)` bit-operation bound for its closure replay. These bounds are polynomial in the binary source encoding. They concern the binary receiver only.

## 5. Total frontier cost, including acquisition and checking

Let `N` denote the actual finite source encoding size, `W_i` the retained width, and `C_i ≤ 2W_(i-1)` the distinct generated candidate count. Every guard family contains at most one entry per owned exterior source atom. Every state, representative, transition, and matched guard obligation therefore has polynomial size in `N`; a guard mask has at most the number of pins in bits. All integer labels and source hashes remain bound to the actual input.

For one pair of states, compatibility acquisition and bipartite augmenting paths have polynomial cost. A coarse graph-event bound is cubic in the number of source atoms, with additional mask, source-reading and container costs. The independent cost review bounds one fresh pair acquisition or public direct check by `O(N^6)` in a conservative bit model. There are at most `C_i²` pair acquisitions per layer. The actual cache is a Python dictionary with up to `C_i²` entries; a worst-case lookup may scan that many colliding keys. The unconditional bound for the current implementation is therefore

`O(N^6 * (1 + sum_i C_i^4 + number_of_terminal_matching_calls))`.

The cache is layer-local, so fourth powers can be summed per layer. A deterministic bounded-key trie or balanced search tree would recover a polynomial factor times the quadratic comparison schedule, since each key has polynomial source size and `log C_i ≤ N`. That is a different container implementation, not an assumption about the current dictionaries. [COST_REVIEW.md](COST_REVIEW.md) supplies the full accounting, including the initial matching probe.

The certificate reader regenerates actual states and transitions, reads each supplied direct mapping, and checks terminal readouts. It does not repeat the producer's unsuccessful pair search. Its cost is polynomial in `N` and in the complete supplied receipt size. Its cheaper cost does not erase the producer's acquired comparisons or cached certificates. Layer caches can require `poly(N) * C_i²` space. The baseline greedy obstruction acquisition is also charged: its repeated triple scans have a conservative polynomial bound, rather than being a free structural oracle.

The JSON counters record named events: transitions, distinct candidates, retained states, guard subset/minimality checks, acquired compatibility pairs and edges, augmenting-path scans, source-candidate reads, and terminal matching calls. They are not a complete count of hashing, dictionary operations, source rereads, verification work, or bit-machine steps. The corrected formula charges the cache-size factor as well as polynomial local bit work. No universal polynomial bound on the acquired schedule has been established.

## 6. The prior raw exponential family now collapses before pure elimination

`private_witness_family(m)` reproduces the earlier connected private-exterior-witness example. The old forbidden-exterior frontier has at least `2^m` terminal signatures; measured old widths at `m=1,2,4` are `3,8,55`. In the new frontier the skip-all prefix directly replaces the take prefix at every pin. Its future-conflict mask is empty. Every still-useful old resource maps to itself, and the private exterior witness of the lost covered block supplies the required empty-guard reservation. That private resource is absent from the old common-row resource domain, so injection is preserved.

Inductively the new raw frontier has width one at every cut, `3m+1` total retained states, `6m` transitions, `6m` comparisons, and `3m` acquired reservations. The experiment checks these exact identities through `m=64`, with no pure pass or initial positive probe masking the acquisition. Separately, the existing pure preprocessor eliminates the family, and the standalone frame solver's all-false probe succeeds. All three observations are reported separately in `resource_experiments.json`.

## 7. A surviving occurrence-core obstruction and the stronger receiver

The new equality-chain source has binary positive blocks `X_i=(x_i^0,x_i^1)` and `Y_i=(y_i^0,y_i^1)`. Its exclusions are the within-block pairs, `x_i^0 y_i^1`, `x_i^1 y_i^0`, and the chain edges `x_i^1 x_(i+1)^1`. It is connected, every atom has both source polarities, and the source has `4m` atoms and `7m−1` binary clauses.

Its **actual** reduced occurrence core has `14m−2` atoms and a greedy deletion set of `12m` pins. Each original atom has one positive occurrence and at least two negative occurrences. Greedy acquisition removes its positive center and two negative leaves. Source numbering puts all `4m` positive centers before those leaves in the sorted pin order. The pure pass has zero steps, the full incidence graph has one component, and the initial all-false pin matching probe fails.

At the cut after the positive centers, every original positive block has no exterior candidate. The two deleted leaves of different centers are disjoint future-conflict coordinates. A source model chooses exactly one center from each X/Y pair; its future-blocker mask has cardinality `4m`. Choosing odd-index x bits freely, fixing the intervening x bits to zero, and setting `y_i=x_i` supplies `2^ceil(m/2)` actual source models with distinct such masks.

Any replacement chain in this implementation preserves inclusion of future-conflict masks. It also cannot lose coverage of an original positive block, because that row has no exterior reservation at any cut. A representative covering these rows with its future-conflict mask contained in one of the displayed model masks must select exactly the same centers. Hence the raw resource frontier still has exponentially many required states on this actual no-pure occurrence family. This is a limitation of the shared-suffix frontier, not a lower bound for SAT decision or for other receivers.

The regular experiment acquires raw frontiers only for `m=1,2`, measuring cut/maximum widths `9,81`, retained states `77,1081`, and comparisons `1088,140653`. A single earlier `m=3` diagnostic measured width `729`, `12869` retained states, and `15403887` comparisons, taking about 64.56 seconds before receipt checking; it is preserved separately and is not rerun by the normal experiment. No larger raw frontier was acquired. For `m=3,4,6,8` the regular script checks only source coordinates, actual model signatures, and the production compiler.

The source family is binary CNF, so the new source implication receiver handles every member before translating it. The production runs have zero translated symbols, zero acquired frontier states, and one source-binary call. This is a useful change of representation on a demonstrated obstruction. It does not turn the raw frontier's width into a polynomial bound, and it does not resolve the arbitrary-CNF cost obligation.

## 8. Verification evidence and reproduction

Run from the repository root:

```sh
python applications/sat_compiler/resource_push/test_resource_frontier.py
python applications/sat_compiler/resource_push/test_binary_source.py
python applications/sat_compiler/resource_push/test_source_binding.py
python applications/sat_compiler/resource_push/resource_experiments.py
python applications/sat_compiler/resource_push/replay_inherited.py
```

The current receipts bind their implementation, test, and compiler hashes:

| Receipt | Checked scope |
|---|---|
| `evidence/resource_frontier_checks.json` | All 1,006 graph/block-partition sources on zero through four atoms; 13,509 valid deletion frames; 112,949 actual prefixes; 462,723 direct availability checks; 249,096 acquired simulations; 419,043 suffix simulation checks; 136,991 frontier suffix checks; 18 rejected frontier mutations |
| `evidence/resource_frontier_checks.json`, universal section | 395 original-CNF inputs, 312 SAT and 83 UNSAT; 232 binary-source dispatches and 163 occurrence dispatches; agreement with direct models and the explicit profile baseline; three compiler/pure-scope mutations rejected |
| `evidence/binary_source_checks.json` | 2,514 binary source inputs, 2,004 SAT and 510 UNSAT; 29,482 reachability/rank checks; 27,288 source implication/model checks; 17 rejected mutations; every input checked through the default compiler |
| `evidence/source_binding_checks.json` | Complete encoding round trips and distinctions, 20,001-bit signed labels, binary/nonbinary SAT and UNSAT compiler readout, direct frames with and without the initial probe, two source-identity mutations, and unchanged interpreter conversion limits |
| `evidence/resource_experiments.json` | Private-witness raw collapse through `m=64`; actual no-pure occurrence coordinates and model signatures through `m=8`; bounded raw width acquisition; production binary-source handling |
| `evidence/equality_chain_m3_diagnostic.json` | The one exploratory larger raw run, clearly separated from normal reproduction and polynomial claims |
| `evidence/inherited_python_replay.json` and `evidence/inherited_stdout/` | All twelve inherited Python suites passed unchanged against a frozen current-source snapshot; each ran in its own complete temporary application copy; exact stdout bytes, suite hashes, and the complete Python-source snapshot are bound in the receipt |

The structural controls include C4 strict coarsening and its lost exterior goal, a genuine resource swap, reservation collisions, actual-source primitive nontransitivity, group-safe pruning, unowned source atoms, and empty positive blocks. These exact finite checks are independent support for the general contracts, not substitutes for the formal proofs or a universal complexity theorem.
