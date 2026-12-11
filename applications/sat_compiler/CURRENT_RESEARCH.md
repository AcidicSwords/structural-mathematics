# Source-acquired SAT compilation: exact guards, resource transport, and total cost

## Established result

This continuation strengthens the existing matching compiler in three concrete
ways. It acquires a smaller exact interface directly from all actual source
candidates; it transports successful continuations through checked resource
remappings and reservations; and it acquires a different polynomial-size
implication representation for every binary source formula. A new adversarial
family remains exponential for the shared-suffix frontier but is handled by the
binary source receiver before that frontier is built.

The general compiler remains complete for arbitrary valid finite CNF. Its
documented total cost includes acquisition, unsuccessful comparisons, retained
candidates, checking, and reconstruction. That cost is polynomial in the input
and acquired trace. **A uniform polynomial bound in the input alone for
arbitrary CNF has not been established.**

There is also an exact kernel-checked P-versus-NP formulation in terms of one
real machine and a globally bounded acquisition ledger. Constructing such a
ledger for every input remains a hypothesis. The equivalence does not assert
that the current compiler satisfies it.

The full source has **3,424 audited named theorem endpoints**, adding 214 in
nine modules to the preceding 3,210-endpoint checkpoint. Exact statements,
hypotheses and executed evidence are in
[THEOREM_INDEX.json](THEOREM_INDEX.json),
[SATFormal.lean](formal/SATFormal.lean), and
[the current receipt](evidence/current/consolidation_receipt.json).
The earlier [Hall/profile report](CHECKPOINT_HALL_PROFILE.md) and
[matching/boundary report](CHECKPOINT_MATCHING_BOUNDARY.md) remain checkpoints.

## 1. Source contract and protected consequence

The matching source grammar is

\[
F(B,E)=\bigwedge_b\left(\bigvee_{v\in B_b}x_v\right)
\land\bigwedge_{\{u,v\}\in E}(\neg x_u\lor\neg x_v).
\]

The compiler acquires a pin set D from the actual exclusion graph. Outside D,
the graph must be a disjoint union of cliques, whose labels are matching
resources. Positive blocks have disjoint ownership and exclusions are
loopless. These are checked source conditions, not properties asserted of
an arbitrary CNF without its occurrence translation. Unowned atoms are
allowed and remain relevant to stronger counting or coordinate receivers.

For a fixed safe selected pin set T, a block is demanded when no pin in T
covers it. An exterior atom v can witness that block exactly when v has no
neighbor in T. Its resource label gives an incidence in the acquired matching
graph. The inherited theorem identifies existence of a T-pinned source model
with a matching covering every demanded block.

Ownership makes witnesses for different blocks distinct; clique completeness
makes their resource labels distinct. The reverse construction selects actual
atoms for matched incidences and sets unused exterior atoms false. This
normalization proves existence, not a bijection with raw source valuations.

The earlier exact boundary relation, shared hidden witnesses, and conditional
lift weights remain available. The new guards and remapping use the SAT
existence receiver. They do not acquire counting or arbitrary-goal guarantees
merely because they share the same source.

## 2. Minimal guards are an exact acquired representation

At a pin-order cut let R be the remaining pins, T the selected prefix, and q
an exterior resource. Define

\[
\mathcal G_T(b,q)=\min_{\subseteq}
\{N(v)\cap R:
v\in B_b\setminus D,\ \ell(v)=q,\ N(v)\cap T=\varnothing\}.
\tag{1}
\]

Normalization retains inclusion-minimal distinct guards. Every retained guard
has an actual source atom, and every discarded guard contains a retained
guard. Acquisition scans all candidates, including candidates sharing a cell
or guard. The independent reader checks that complete list; it rejects an
omitted redundant atom even when the normalized key stays equal.

For every selected future set S contained in R,

\[
\exists\text{ available actual atom in cell }(b,q)\text{ after }T\cup S
\iff \exists g\in\mathcal G_T(b,q),\quad g\cap S=\varnothing.
\tag{2}
\]

This cell identity needs the source-candidate definition and suffix domain.
Ownership and clique completeness are needed later when interpreting the
cells as source matching. The formal declarations keep these scopes separate.

For finite guard families A and B define

\[
B\preceq A\iff
\forall g\in A\ \exists h\in B,\quad h\subseteq g.
\tag{3}
\]

The guard algebra proves that (3) is equivalent to availability in A implying
availability in B for every suffix. For necessity, test a guard g against its
complement: a B guard disjoint from that complement must be contained in g.
Two normalized families therefore have the same all-suffix availability
function exactly when their normalized families are equal.

A skip erases the processed pin from every guard and minimizes. A take first
removes guards containing that pin, then erases it and minimizes. Normalization
commutes with both operations, and refinement persists through any sequence
of common operations. The source module proves that these transitions equal
reacquisition from the actual updated prefix. It also proves that covered-row
cells can be omitted, including after transitions.

Every guard is a remaining-pin bit set. A normalized cell has at most as many
guards as its block has atoms. A conservative formal bound is
\(\sum_{b,q}|\mathcal G_T(b,q)|\le n\sum_b|B_b|\), with n the finite
source atom/resource bound. Thus each state has polynomial size. This does
not bound the number of states.

### Strict gain and precise loss

A checked C4 source has incomparable old forbidden-exterior sets and equal
new guard keys. A different three-atom source has equal terminal keys with
fixed-pin fiber sizes **two and one**. A goal naming one exterior atom also
distinguishes those fibers.

| Operation | Protected consequence |
|---|---|
| Earlier equal completed profiles | Exterior-preserving fiber bijection under the earlier safety assumptions |
| Equal normalized source guard keys | Matching/source existence under every legal common suffix |
| Resource remapping with reservations | One-way successful-suffix transport and source-model reconstruction |
| Earlier weighted boundary elimination | Exact conditional counts when actual lift weights and shared goals are retained |

No raw-count or arbitrary named-atom goal theorem is transferred from the
first or fourth row to the second or third.

## 3. Proved resource remapping and reservations

Let C_A,C_B be covered blocks and H_A,H_B forbidden future pins in states of
the same source frame and cut. A proposed replacement of A by B requires
\(H_B\subseteq H_A\). Define

\[
J=\mathrm{Blocks}\setminus(C_A\cup C_B),\qquad K=C_A\setminus C_B.
\]

Let Q_A contain resources having a nonempty A guard family in a common
uncovered row J. Acquire a compatibility graph on the **tagged disjoint
union** \(Q_A\sqcup K\). A resource q may map to resource r exactly when

\[
\forall b\in J\ \forall g\in\mathcal G_A(b,q)\
\exists h\in\mathcal G_B(b,r),\qquad h\subseteq g.
\tag{4}
\]

A lost covered block k may reserve r only when
\(\varnothing\in\mathcal G_B(k,r)\). Its actual empty-guard candidate is
immune to every remaining pin choice. A single matching must cover the
entire tagged left domain. Joint injectivity prevents two remapped resources,
or a remapped resource and a reservation, from colliding.

For transport, take a successful common suffix and its old residual matching.
Restrict it to blocks still demanded in both states, and compose its resources
with the acquired remapping. Equation (4) supplies available target atoms,
since smaller guards remain disjoint from the suffix. Add the reserved atoms
for lost coverage. The joint injection gives a matching; future-blocked
inclusion preserves suffix legality. The source theorem reconstructs a model.

The certificate persists through normalized skip/take operations by restricting
its domains, and through covered-row masking. Checked chains compose their
semantic simulations.

### Primitive certificate syntax is not transitive

Consider the actual source

\[
B_0=\{1,2,3\},\quad
E=\{\{1,6\},\{5,6\},\{4,3\}\},\quad D=(1,4,5,6).
\]

After three pins, let A select {5}, B select {1}, and C select {4}.
A→B has a primitive certificate because B covers the row. B→C reserves the
unthreatened exterior atom 2. A→C has no primitive certificate: two useful
source resources both have the single target resource {2} as their
neighborhood. This is a concrete Hall deficit.

The semantic implications still compose. The implementation uses direct
replacement certificates: every generated candidate points directly to an
actually retained candidate. Removing a retained target requires direct
certificates for all candidates already mapped to it. The complete reader
rejects a forged transitive map and an omitted map entry. In insertion order
B,A,C the correct procedure retains B and C.

## 4. Complete composition and charged work

The default compiler recognizes binary original sources first, using Section
6. Other CNF uses the existing occurrence construction, checked reductions,
source-scoped pure trace, and full clause-incidence components. Every remaining
component uses source-acquired matching pins and the resource frontier. The
previous profile backend remains explicitly selectable for comparisons.

At every cut, the reader regenerates all safe skip/take transitions from
actual representative prefixes. It checks distinct candidates, retained
representatives, and a direct certificate for each candidate. Induction over
cuts preserves existence of a successful complete path. At the terminal cut,
every surviving guard is empty and actual atoms give the matching readout.

A positive result reconstructs an original source assignment. A negative
frontier result needs a checked rejection for **every** retained terminal
state. A failed all-false-pin probe is only a failed assignment; it cannot
certify global UNSAT. A successful probe can return its checked source model
without acquiring the frontier.

Full-incidence components use disjoint source variables, so their witnesses
compose. A rejected component rejects the conjunction. Checked reverse lifts
lead from component models to the original CNF. Both fields of a pure trace
must equal the actual reduced source; an unrequested strengthening is rejected.

Let N be the source encoding bit length, W_i retained width, C_i the distinct
candidate count at cut i, and T terminal matching calls. Then
\(C_i\le2W_{i-1}\). One state, compatibility acquisition, matching, and local
certificate check have polynomial bit cost in N. At most \(C_i^2\) pair
comparisons are acquired per layer, with failed comparisons charged.

This event count is distinct from dictionary runtime. The present Python
cache uses deterministic hash keys. Worst-case collisions can add work
depending on its \(C_i^2\) entries, so the conservative implementation bound is

\[
T_{\mathrm{total}}\le\operatorname{poly}(N)
\left(1+\sum_i C_i^4+T\right).
\tag{5}
\]

The [cost review](resource_push/COST_REVIEW.md) details the local operations,
containers, source rereads and reader scope. The smaller
\(\sum_iC_i^2\) counts acquired pair comparisons. A deterministic bounded-key
table could recover a bound polynomial in N times that count; this is not
assumed of the current Python dictionaries. Reading a supplied receipt is
polynomial in N and its complete size.

The occurrence construction has polynomial output size in the original
encoding, so composing these charged stages retains a polynomial bound in
the original input and acquired trace. A polynomial bound on that trace
for every input remains the missing input-only bound.

## 5. What the adversarial families establish

### The previous raw obstruction now collapses

On the earlier connected private-witness family, skip-all replaces take at
every pin. Its future-conflict set is empty. Common-row resources map to
themselves; lost coverage uses a private empty-guard reservation whose
resource is absent from the common-row domain. Joint injectivity follows.

The raw resource frontier has width one, 3m+1 retained states, 6m transitions,
6m comparisons, and 3m reservations. The experiment checks these exact
identities through m=64 without pure elimination or a successful initial
probe hiding acquisition. Those two additional shortcuts are recorded
separately.

### A different source defeats same-suffix compression

Use positive binary blocks X_i={x_i^0,x_i^1}, Y_i={y_i^0,y_i^1}. Exclude the
pair inside each block, \(x_i^0y_i^1\), \(x_i^1y_i^0\), and consecutive
\(x_i^1x_{i+1}^1\). This connected binary source has 4m atoms and 7m−1
clauses. Every atom has both polarities, so pure elimination does nothing.

Its actual reduced occurrence core has 14m−2 atoms and 12m acquired pins.
Every original atom gives one positive center and at least two negative
leaves. Greedy induced-path packing deletes each center and two private
leaves. Source order puts all 4m centers before those leaves. At that cut,
original positive blocks have no exterior witnesses, so their coverage cannot
be dropped with a reservation. Different center selections also forbid
disjoint future-leaf coordinates.

Choose x bits freely at alternating positions, fix intervening positions to
zero, and set y_i=x_i. This yields \(2^{\lceil m/2\rceil}\) actual models.
A complete-row replacement with forbidden set contained in one of these model
signatures must select exactly the same centers. The current shared-suffix
representation therefore requires exponentially many representatives here.

The abstract finite-signature theorem is kernel-checked: a retained family
covering m independent binary signatures under complete-row/subset conditions
has at least \(2^m\) elements. The occurrence-specific coordinates above have
a written proof and executable checks. The abstract theorem is not described
as a kernel proof of every occurrence-constructor coordinate.

Regular raw experiments measure widths 9 and 81 at m=1,2. A retained earlier
m=3 diagnostic measured width 729, 12,869 retained states, and 15,403,887
comparisons. That exploratory run is separated from regular reproduction and
from polynomial claims.

These are representation lower bounds. Even “future bits equal earlier bits”
has \(2^m\) distinct same-suffix languages and an immediate witness
reconstruction. The binary source route exploits that distinction for this
family, before the expensive occurrence frontier is created.

## 6. Binary acquisition proved through the actual source

From each binary clause (a∨b), acquire implications ¬a→b and ¬b→a. A unit a
gives ¬a→a. Empty clauses remain explicit contradictions; absence of an edge
does not permit their deletion.

The source module encodes n variables as m=2n literal indices and proves
complement involution, literal truth semantics, and complement reversal of
actual paths. It first proves source correctness for a certified exact
closure, including source-path soundness. Invented or incomplete table entries
cannot act as an oracle.

The new acquisition module then removes that supplied-closure hypothesis.
It stores a concrete vector of m vectors of Boolean cells. Starting with
equality or an actual source edge, each middle k materializes a fresh table

\[
R_{k+1}(a,b)=R_k(a,b)\lor
(R_k(a,k)\land R_k(k,b)).
\tag{6}
\]

An update establishes closure through k and preserves closure through every
earlier processed middle. The final table is reflexive, transitive, contains
all source edges, and asserts only actual source paths. Induction on paths
proves completeness. Thus the table is exactly source reachability. No
supplied ordering, closure, satisfying assignment, or SAT oracle is a premise.

There are m² Boolean cells, m² initial cell constructions, and exactly m³
update cells in the explicit schedule. Materialization avoids recursively
nested relation functions. The schedule cardinality is kernel-checked; it is
not identified with Lean evaluation ticks, Python time, or the actual-machine
ledger. Source-edge tests and indexing add polynomial work.

For acquired reachability R, define

\[
r(a)=m|\{u:R(u,a)\}|+
\min\{u:R(u,a)\land R(a,u)\}.
\tag{7}
\]

Ranks are below m(m+1), monotone along reachability, and equal only inside one
strong component. When no literal is mutually reachable with its complement,
make literal a true exactly when \(r(\neg a)<r(a)\). Complement reversal
makes this truth assignment implication-closed and gives complementary
literals opposite truth values. The source theorem is

\[
\operatorname{SAT}(F)\iff []\notin F\ \land\
\forall a,\neg(R(a,\neg a)\land R(\neg a,a)),
\tag{8}
\]

where R is the **constructed** table. The same development constructs and
proves a satisfying assignment in the positive case.

The Python producer uses BFS, with a different bitset Warshall reader.
Negative receipts contain actual opposite-literal paths; positive receipts
contain the rank valuation and are checked against the source. The Lean
bounded-path reader is another independently stated interface. Python is
tested against exact finite semantics but is not claimed to be extracted
from Lean.

Binary satisfiability is a classical polynomial class; the stronger
linear-time SCC baseline is due to Aspvall, Plass and Tarjan. The present
work supplies explicit source/receiver integration and checked acquisition.
Every tested member of the new adverse family uses this route with zero
translated symbols and zero frontier states.

## 7. An exact P-versus-NP statement

Fix one deterministic machine M and encoded source word w. A source trace gives
configurations s_i, actual segment lengths c_i, nonnegative potentials Φ_i,
and credits a_i, with

\[
s_0=\operatorname{start}_M(w),\qquad
\operatorname{run}_M(c_i,s_i)=s_{i+1},\qquad
c_i+\Phi_{i+1}\le\Phi_i+a_i.
\tag{9}
\]

The final configuration must give the correct encoded SAT decision, including
the reference encoding's behavior on invalid words. The reference solver is
used in the correctness specification; M receives no solver oracle.
Composition of actual runs proves that \(\sum_i c_i\) is a genuine complete
execution length. Telescoping gives

\[
\sum_i c_i+\Phi_{\rm final}\le\Phi_0+\sum_i a_i.
\tag{10}
\]

If fixed polynomials bound initial potential and the **sum of all credits**
for every input, the fixed machine has a polynomial clock. The inherited
binary SAT bridge then yields the checked equivalence

\[
\boxed{
P=NP\iff
\exists\text{ one actual machine and complete trace family with
polynomial initial potential and polynomial total credit}.}
\tag{11}
\]

Conversely, a polynomial SAT machine gives a one-segment trace charging its
full run. This is an exact compositional amortized reformulation. It does not
solve the global-budget premise. Its dual negation quantifies over every
fixed machine and complete actual execution family, not one frontier policy.

The proof evidence describing traces need not be computed by M if it only
certifies M's behavior. Equation (9) still fixes the real uniform machine's
entire execution and correct endpoint. Every computation used by M to choose
actions belongs to its segments. Polynomial credit per step is insufficient:
the formal control with \(2^n\) unit-cost steps has nonpolynomial total cost.

No trace realizing this Python compiler as the formal Cook machine has been
constructed here. No polynomial global ledger for arbitrary CNF has been
supplied. Both obligations remain explicit.

## 8. Verification, literature and the next obligation

The current replay compiles 3,424 endpoints, audits their exact axiom sets,
and rejects 62 false semantic controls. The axiom union is ordinary
propext, Classical.choice and Quot.sound. No admissions, custom axioms or
native proof oracles are used. Nine new modules contribute 214 endpoints.

The guard executable suite checks 1,006 small graph/block sources, 13,509
frames, 112,949 prefixes, 462,723 availability cases, 249,096 acquired
simulations, and 419,043 suffix transfers. Original-CNF composition checks
cover 395 formulas: 232 binary-source and 163 general occurrence dispatches.
The binary suite checks 2,514 sources. Eighteen frontier, seventeen binary,
and three compiler/pure-scope mutations reject. All twelve inherited suites
pass unchanged. The independent review adds completeness and direct-pruning
controls. Exact receipts and reproduction scope are in
[VERIFICATION.md](VERIFICATION.md).

Relevant primary baselines:

- [Freuder, Eliminating Interchangeable Values in Constraint Satisfaction Problems (1991)](https://cdn.aaai.org/AAAI/1991/AAAI91-036.pdf): substitutability and recoverable solutions have a substantial existing CSP theory.
- [Choueiry, Faltings and Weigel, Abstraction by Interchangeability in Resource Allocation (1995)](https://ijcai.org/proceedings/1995/218): resource interchangeability is an established abstraction.
- [Doyen and Raskin, Antichains for the Automata-Based Approach to Model-Checking (2009)](https://lmcs.episciences.org/1027): semantic simulations and antichain representations are established algorithmic methods.
- [Aspvall, Plass and Tarjan, A Linear-Time Algorithm for Testing the Truth of Certain Quantified Boolean Formulas (1979)](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf): implication graphs and strong components supply the stronger classical 2-SAT baseline.
- [Cook, The P Versus NP Problem](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf): one uniform machine and an input-length polynomial clock are the global quantifiers.

No general novelty claim for guards, simulation, interchangeability, matching,
or implication closure is made. The work is the specific source-bound
formalization, integration, reconstruction, hypotheses and counterexamples.

The next substantive target is a source-acquired continuation transformation
that can change future pins when preserving the same suffix retains too much.
It must be discoverable and checkable from the source, reconstruct a valid
original witness, compose with other such transformations, and charge all
discovery and readout work. Binary implication acquisition is a complete
worked example of this representation change. A version for arbitrary CNF
with a global polynomial ledger would instantiate (11); it is not assumed.
