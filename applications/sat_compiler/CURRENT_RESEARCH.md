# Source-acquired SAT compilation: Hall learning, exact profiles, and composition

## Result

The previous compiler acquired a compact conditional matching representation,
but could still enumerate its remaining Boolean parameters. This continuation
adds three lawful operations before that enumeration becomes necessary:

1. A failed matching produces a source-checked clause that excludes a whole
   parameter region and preserves every original source model.
2. Source-checked repairs and pure-variable substitution remove parameters with
   explicit witness reconstruction and retained receiver hypotheses.
3. A directly acquired prefix profile supports exact weighted merging, or a
   stronger existence-preserving simulation that discards dominated states.

The third operation has a proved composition law: its simulation is preserved
by every legal future pin choice. An easy connected family with exponentially
many exact terminal profiles has an existence frontier of width at most two.
Thus the new construction passes a concrete failure of the preceding complete
profile representation without treating that failure as a SAT lower bound.

There is a complete, source-derived construction for every CNF translated by
the retained occurrence compiler. Its total cost is polynomial in the input
and the **actual acquired frontier or search trace**. A uniform polynomial
bound on that trace for every translated SAT instance is not established.
Consequently this continuation does not prove P=NP or P!=NP.

The isolated Lean 4.36 development adds **157 named theorem endpoints across
13 modules** to the preceding 3,053-endpoint source. The full current source
has **3,210 endpoints**. The verification receipt, source hashes and theorem
signatures in `evidence/current/` state the executed status; Python correctness
checks and written bit-cost bounds are distinguished from kernel theorems.

## 1. Source and lawful matching representation

For a finite atom set V, positive blocks B_i and exclusion edges E, use

\[
F(B,E)=\bigwedge_i\left(\bigvee_{v\in B_i}x_v\right)
\land\bigwedge_{\{u,v\}\in E}(\neg x_u\lor\neg x_v).
\]

The matching compiler checks disjoint block ownership, looplessness, and a
clique partition of the exterior exclusion graph. The partition is acquired
from the actual source after deleting a source-certified set D of pins. Its
greedy induced-path packing and all subsequent verification work are charged.
Unowned atoms are allowed; their exterior values remain relevant to counting
and protected goals.

For a fixed safe selected set T contained in D, a block is demanded exactly
when T does not hit it. An exterior atom is available exactly when it has no
selected pin neighbor. Available atoms in a demanded block give incidences
to their fixed exterior clique resources. The source has a T-pinned model if
and only if this bipartite graph has a matching covering the demanded blocks.

The forward proof chooses true atoms from a source model. Ownership makes
different block choices distinct, and clique completeness makes their resources
distinct. The reverse proof chooses an actual source atom for every matched
incidence and sets unused exterior atoms false. This last normalization proves
existence; it is not a raw-model bijection. The previous 12-model versus
6-selector example and the separately scoped permanent theorem remain intact.

The preceding exact boundary eliminations are also retained. They preserve the
joint boundary relation and any hidden goal included before elimination. Their
weighted versions retain the actual lift multiplicities. Independent support
bits are not substituted for a shared-witness relation.

## 2. Hall deficiencies become source consequences

Fix original block indices U and exterior resource labels R with |R|<|U|.
Define

\[
P_U=\bigcup_{i\in U}(B_i\cap D),
\qquad
C_{U,\bar R}=\{v\notin D: v\in B_i\text{ for some }i\in U,
\ \operatorname{label}(v)\notin R\}.
\]

The following entire parameter region is impossible for a source model:

\[
T\cap P_U=\varnothing
\quad\land\quad
\forall v\in C_{U,\bar R},\ T\cap N_D(v)\ne\varnothing.
\tag{1}
\]

Every block of U remains demanded, while every candidate escaping R is blocked.
A source model would need |U| distinct resources inside R. Conversely, Hall's
theorem supplies such a deficient U,R whenever fixed-parameter matching fails.
The full finite separator family characterizes matching exactly; the learning
algorithm acquires only the separators it actually uses.

Choose B contained in D that hits N_D(v) for every actual v in C_(U,bar R).
Then the ordinary Boolean clause

\[
L_{U,R,B}(\alpha)=
\left(\bigvee_{p\in P_U}\alpha_p\right)
\lor\left(\bigvee_{b\in B}\neg\alpha_b\right)
\tag{2}
\]

is a consequence of the original source. If it were false, region (1) would
hold. Adding the clause therefore preserves **every** source model, including
an arbitrary predicate on that same witness.

At a failed assignment, B=T always works. A smaller blocker set is acquired by
greedy deletion with live hit counts and a private candidate witness for each
retained blocker. This proves inclusion-minimality, not minimum cardinality.
The certificate reader checks every original candidate outside R, including
all candidates sharing a cell; inspecting one available-cell representative
would be unsound. It also checks positive demand pins, strict deficiency,
domains and literal polarity.

A currently falsified learned clause has at most |D| distinct literals. It
rejects a cube with 2^(|D|-|P_U|-|B|) Boolean assignments. That quantity includes
unsafe assignments and overlap with earlier cuts; it is not a source-model
count or necessarily a count of newly excluded assignments.

### Explicit search and global rejection

The implementation includes its parameter DPLL engine and a separate reader
for its refutation. Unit nodes cite an actually forcing clause, split nodes
contain both Boolean children, and leaves cite a falsified clause. Both the
search and reader use explicit stacks, so a long sequence of unit assignments
does not encounter Python recursion depth as an implicit stopping rule.

A failed matching is a local rejection. Global UNSAT requires checked Hall
clauses together with complete parameter-space rejection. The formal learning
layer states this coverage premise explicitly. Each new clause rejects a
currently admitted candidate, so learning makes strict finite progress; this
does not bound the number of iterations by a polynomial.

For Q matching queries, D_i visited nodes in the i-th parameter search and P
nodes in the final refutation, the documented implementation has a conservative
total bit-cost bound

\[
T_{\rm lazy}\le\operatorname{poly}(N)
\left(1+Q^2+(Q+1)\sum_iD_i+P\right).
\tag{3}
\]

This includes setup, growing clause/certificate lists, source rereading, matching,
learning, assignment copying and final certificate checking. Counters identify
selected events rather than an exact whole-machine clock. Repeated DPLL calls
can revisit search work: the old conditioning bound poly(N) times 2^|D| is not
silently attributed to a restart learner.

### A checked large-region gain

The connected Hall-unit family in `hall_push/theory/HALL_LEARNING.md` has no
unit source clauses. Its m=64 instance has 259 atoms and 192 acquired pins.
One checked Hall clause forces its first pin true and rejects a cube of size
2^191. The implementation makes two matching queries, learns one Hall clause,
and records 384 DPLL nodes and 110,399 literal reads. These are actual source
measurements, with all remaining cost categories retained in (3).

## 3. Source repairs and exact elimination

### Exchange dominance

An atom u can replace v when:

- u and v are distinct and the source exclusion list is loopless;
- every positive block containing v also contains u;
- every exclusion neighbor of u outside {u,v} is already a neighbor of v.

The repair is

\[
w'(v)=0,\qquad w'(u)=w(u)\lor w(v),\qquad
w'(z)=w(z)\quad(z\notin\{u,v\}).
\tag{4}
\]

If a block loses its true v, it retains true u. If u becomes newly true, any
external conflicting true atom would already have conflicted with v. The
possible internal edge causes no problem because v is now false. Thus (4)
preserves source models, is idempotent, and fixes every model with v=false.
It proves satisfiability equivalence with the restriction v=false and preserves
the full existential relation on coordinates outside {u,v}.

No block ownership is needed for this repair theorem. Its later matching
corollary reinstates ownership and the acquired outside clique partition.
An additional receiver must be closed under the repair. A sufficient literal
test excludes +v and -u; a goal outside both changed atoms is preserved exactly.
The sequence theorem also checks that no later keeper can revive an earlier
dropped atom.

### Twins and raw counts

Mutual dominance admits the OR quotient t=u OR v. Its conditional lift weights
depend on the internal exclusion:

| OR bit t | No internal u-v edge | Internal u-v edge |
|---|---:|---:|
| false | 1 | 1 |
| true | 3 | 2 |

These multiply the residual-model indicator, so an unsatisfied residual has
zero lifts. They count source assignments, not matchings. A protected occurrence
of either atom can change the weights even when it is safe for existence;
the executable count interface rejects such a goal rather than reuse the
unconditioned table.

### Pure substitution and cumulative cost

The general CNF pass scans actual signed occurrences, removes clauses made true
by a certified pure assignment, and deletes the remaining occurrences of that
variable. Its reverse witness lift is explicit. For a trace of k substitutions,
the formal size argument proves

\[
\sum_{j<k} S(F_j)\le kS(F_0),
\]

where S counts clauses and literal occurrences. The implementation removes a
currently occurring variable on each successful step, so k is bounded by the
initial variable count. Verification and reconstruction are additional charged
passes. Goals are included before scanning.

For m>=1, the earlier parameter trap

\[
F_m=\bigwedge_{i=1}^m
[(x_i\lor y)\land(x_i\lor y\lor z_i)\land(\neg x_i\lor y)]
\land(\neg y\lor z)
\]

now reduces to an empty residual by setting z=true and then y=true, for every
m. A separate run on its actual reduced occurrence target also eliminates the
whole target and lifts a witness through the padded construction. Both routes
use no SAT oracle and no parameter branch. The original source has 2^(2m)
models: y,z are forced and x_i,z_i remain free. A canonical returned witness
does not turn that number into one.

## 4. Exact completed pin profiles

For a selected pin set T contained in D define

\[
C(T)=\{i:B_i\cap T\ne\varnothing\},\qquad
O(T)=N(T)\cap(V\setminus D).
\]

Suppose T_1,T_2 are both subsets of D, T_2 is internally safe,
C(T_1) is contained in C(T_2), and O(T_2) is
contained in O(T_1). Overwriting only D with T_2 transports every T_1-pinned
source model while retaining every exterior coordinate. Blocks formerly hit
by a pin stay hit; remaining witnesses remain outside; no new exterior conflict
is introduced.

The map is injective on the first fixed-pin fiber. If both profiles are equal
and both pin sets are safe, the opposite overwrite is its inverse. Consequently
the two conditional fibers have equal counts, including any exterior-invariant
goal. The formal theorem does not need ownership or a clique partition.

All exterior atoms matter. Omitting an unowned exterior atom can conflate fibers
of sizes two and one. Full-source counting by profiles must additionally retain
the multiplicity m_p of safe pin sets with each profile:

\[
\#\operatorname{Models}(F)=\sum_p m_p\,Z_p,
\tag{5}
\]

where Z_p is the number of exterior completions of a representative. Computing
Z_p is a separate counting task; a matching existence oracle is not substituted
for it.

The identity uses one fixed finite variable carrier throughout. The Python
reference checks take that carrier to be the atoms occurring in the source.
Free coordinates removed from a residual still contribute their lift
multiplicities; changing the counted carrier is not a counting-preserving step.

## 5. Acquire a profile before generating all pin choices

A completed profile is not automatically closed under future choices. For
blocks {1,2},{3,4}, edges 1-2 and 2-3, and acquired pins D={1,2,3}, partial sets
{1} and {2} cover the same block and forbid no exterior atom. Appending pin 3
is safe only for the first. This is a direct counterexample to premature
profile merging.

After processing i pins, let R_i be the unprocessed pins. Retain the key

\[
K_i(T)=\bigl(C(T),\ N(T)\cap R_i,\ O(T)\bigr).
\tag{6}
\]

The next pin p may be selected exactly when it is absent from the middle set.
Skipping p removes it from that set. Selecting p unions the source-acquired
singleton coverage and neighbor sets, then removes p from the remaining-pin
set. Looplessness and safety of the existing prefix are the legality premises.

**Equality congruence.** Equal keys admit the same choices and produce equal
successor keys. This follows directly from equality under union and removal;
`source_transition_exact` identifies those operations with the actual source.
Induction gives exact forward composition for every legal suffix.

The weighted implementation starts with weight one at the empty key, branches
over allowed zero/one choices, and adds the weights of equal successor keys.
At each layer, its weight is exactly the number of safe prefixes represented
by that key. The two branches are disjoint because they disagree at the newly
processed pin. Summing coalescing weights therefore neither loses nor duplicates
pin choices. At termination it acquires the m_p in (5) without first enumerating
every complete assignment. A separate reader checks the whole recurrence and
retained prefix representatives.

For B blocks, k pins and O exterior atoms, each weighted state uses at most
B+3k+O+1 payload bits: three masks, a representative and a count of at most
2^k. Every intermediate state and count bit is retained in the accounting.
The reader's representative checks add at most k transition replays per stored
state. Dictionary and allocation costs receive polynomial overhead; selected
event counters are not a bit-machine proof.

As an exact counting demonstration, for m>=1 take m disjoint three-vertex paths as the
exclusion graph and one positive block containing all 3m atoms. The greedy
acquisition makes all 3m atoms pins, but the weighted profile graph has maximum
width three in the checked family. Each path has five independent subsets.
The two terminal weights are 1 for the uncovered empty selection and 5^m-1 for
the covered selection. Because there is no exterior, the latter is exactly the
raw source-model count. The source's full clause-incidence structure is connected
by its single positive block.

## 6. A stronger simulation for existence

For two keys, let B simulate A when

\[
C_A\subseteq C_B,\qquad
R_B\subseteq R_A,\qquad
O_B\subseteq O_A.
\tag{7}
\]

B covers at least the blocks covered by A and forbids no additional future pin
or exterior atom. If a choice is legal from A it is legal from B. Union with the
same singleton masks and removal of the processed pin preserve all three
inclusions. Thus (7) persists through every legal common future choice sequence.
At termination it becomes the model-transport law of the completed profiles.
This preserves every exterior-invariant goal; a goal inspecting changed pins
requires its own condition.

The existence implementation keeps maximal incomparable keys after each step.
Its certificate maps **every** generated candidate to an actually retained key
that simulates it. The reader regenerates candidates from the previous retained
layer, checks those maps, and checks actual representatives. Induction shows
that every original safe prefix is simulated by a retained prefix. A satisfying
original completion therefore survives under explicit pin overwrite.

This object has no multiplicity field. Dropping a dominated key is not weighted
merging and does not preserve raw counts. The typed separation in the executable
interfaces makes that distinction visible.

### Exponentially many exact profiles, width-two existence frontier

Put pins 1,...,3m on a path, and use blocks

\[
B_j=\{3j+1,3j+2,3j+3,z_j\},\qquad 0\le j<m,
\]

where the z_j are isolated exterior atoms. The actual induced-path acquisition
chooses all 3m path atoms as D. The full source has one incidence component.
For each subset of blocks, selecting the first pin of precisely those triples
is safe and realizes exactly that coverage set. Every exterior-neighbor set is
empty. Thus there are exactly 2^m distinct safe terminal profiles.

The existence frontier has width at most two, for **every m**, by the following
induction. After each complete triple, one retained state covers all completed
blocks and blocks no future pin. The first pin of the next triple gives two
incomparable candidates: skip it, or cover the new block while blocking the
second pin. After the second pin, a successor covers the new block and blocks
no future pin; it dominates the other candidates. At the third pin, skipping
it dominates taking it, since that block is already covered and taking it can
only block the following pin. This restores the induction hypothesis.

The retained widths within each triple are 2,1,1. There are 4m+1 retained states,
7m generated transitions and one terminal matching query. The executable checks
m=1,2,4,8,16,32,64,128; the universal width argument is the written induction
above, using the kernel-checked transition and simulation laws. It is not
attributed to a separately formalized all-m Python runtime theorem.

### A retained counterexample to a universal raw-frontier bound

The width-two example does not generalize to every source. For m>=1 keep the 3m-pin path,
and for each triple use fresh exterior atoms z_i,q_i,p_i,u_i,w_i and blocks

\[
(s_i,z_i),\quad(t_i,q_i),\quad(r_i,p_i),\quad(u_i,w_i),
\]

where s_i,t_i,r_i are its consecutive path pins. Add the edge s_i-u_i. Greedy
path packing again deletes the whole path and leaves an edgeless exterior.
The source has 8m atoms, 24m-3 clause/literal symbols and one full incidence
component.

For every safe pin set, block (s_i,z_i) is covered exactly when s_i is selected,
and exterior u_i is blocked exactly when s_i is selected. If state B simulates
A, coverage inclusion forces S_A to be contained in S_B, while exterior-blocker
inclusion forces S_B to be contained in S_A. Hence simulation preserves the
entire selected-s signature. Every subset of the spaced s_i is safe, giving
at least 2^m incomparable terminal signatures. This disproves a uniform
polynomial width claim for this **raw** profile order and acquisition.

The measured terminal widths at m=1,...,8 are 3,8,21,55,144,377,987,2584. The
m=8 run performs 40,423,945 recorded dominance comparisons. The cost is retained
in the evidence, rather than replaced by the size of a single state.

This family is easily satisfiable: all path pins false and all exterior atoms
true is a model. The proved pure-substitution pass reduces it to an empty
residual, and also eliminates its checked occurrence-translated variants.
The production universal frontend therefore runs that pass before acquiring
the profile frontier. The counterexample remains relevant to the raw
representation, but is neither a lower bound for the composed compiler nor
a lower bound for SAT. The expanded review also checks the source-bound
signature in actual reduced occurrence cores without enumerating those cores'
full frontiers.

## 7. Representation and composition theorem with complete cost

**Theorem, mathematical algorithm statement.** For every finite CNF source F,
the actual occurrence translation, checked padding/twin reduction, checked pure
substitution, source partition acquisition, and existence-frontier construction yield a finite
certificate-bearing computation such that:

1. Its positive result lifts through the target to an actual F-model.
2. Its negative result checks every retained terminal rejection and all prefix
   simulation maps, and implies F has no model.
3. Every translated instance is covered; no successful recognizer, modulator,
   frame, matching witness or parameter answer is supplied as an oracle.

**Proof.** The retained occurrence translation is existentially equivalent to
F, and its output meets disjoint positive ownership and loopless exclusions.
The checked padding and twin reductions preserve that existence relation with
explicit lifts. A source-bound pure trace preserves existence and has a reverse
witness lift; the reader requires its effective source to equal the actual
reduced formula, so it cannot introduce an additional unrequested constraint.
Induced-path packing terminates and certifies a clique exterior.
Every source model has safe pins. Exact prefix transitions generate its choices;
the simulation induction retains a prefix whose completion transports that
model. At termination, fixed-pin matching is exact. Hence absence of a matching
for every retained terminal representative excludes every model. Conversely,
any returned matching lifts to a reduced source model, then a padded target
model, then an original F-model. Each step uses its stated hypothesis.

Decompose only by connected components of the **full clause-incidence** source.
These components have disjoint variables, so their positive witnesses combine
and one rejected component rejects the conjunction. Acquisition/search costs
add across components. Decomposing only the exclusion graph would ignore
positive blocks that couple its components and would be unlawful.

Let N be the encoded original-source size. For component j, let M_(j,i) be the
number of candidate keys generated at layer i before pruning, and let S_j be
the number of retained states and certificate-map entries. The materialized
source and its fixed-pin matching reader have polynomial size/cost in N. The
implemented pairwise dominance acquisition gives the conservative bound

\[
T_{\rm frontier}(F)\le\operatorname{poly}(N)
\left[1+\sum_j\left(S_j+\sum_i M_{j,i}^{\,2}\right)\right].
\tag{8}
\]

This charges translation and revalidation, masks and integer bit lengths,
candidate generation, both pairwise comparison passes, stored domination maps,
terminal matching, full negative-certificate checking and witness reconstruction.
All counts have polynomially many bits in the translated source size. Formula
(8) is a written implementation cost bound; it is not asserted as a Lean model
of the Python runtime.

For every class on which the bracketed acquisition budget is polynomial in N,
(8) is a polynomial **total** decision-and-reconstruction theorem. The width-two
family above is one fully described such class. Every CNF is still handled by
the same complete algorithm, but no universal polynomial bound for the bracketed
quantity follows merely from the polynomial size of one key or one transition.

The universal layer is `hall_push/compiler_frontier.py`. It uses the actual
constructor and reduction, performs checked pure substitution, acquires full
incidence components, runs the new
frontier backend, verifies component certificates and reconstructs the original
source witness. No original-CNF SAT oracle is part of the production route.

## 8. Verification and trust boundaries

| Layer | Evidence and scope |
|---|---|
| Complete Lean source | 3,210 named endpoints; all proof bodies compiled and all listed axioms audited by the current receipt |
| New formal contribution | 157 endpoints, 13 modules, 20 semantic false controls |
| Retained matching/boundary checkpoint | 304 earlier extension endpoints, 25 retained semantic controls, original source hashes |
| Hall learning implementation | 1,006 graph/partition sources, 463 original-CNF translations, explicit DPLL proof checking and malformed-certificate controls |
| Repair and pure substitution | 584 block sources, 3,504 ordered dominance candidates, 1,848 twin fibers, 273 arbitrary small CNFs |
| Weighted profile acquisition | 3,072 acquisitions, 9,216 independently enumerated prefix layers, weighted raw-model identities |
| Existence frontier | 3,072 acquisitions, 20,505 source-prefix simulations, 232 original-CNF compositions, full rejection and mutation checks |
| Independent reader review | Incorrect dominance directions, omitted candidates, forged representatives, malformed masks and incomplete terminal rejections rejected |

The formal layer proves source semantics, exact matching/Hall statements, model
transport, conditional count identities, repair/substitution laws, source
transitions and simulation composition. It does not claim extraction or a full
verification of the Python dictionaries, all search control flow, certificate
serializers, or bit-machine runtime. The implementation has separate exact
reference tests and rejection controls. A source edit invalidates a receipt
until it is replayed or a proved transfer establishes its applicability.

## 9. Literature position and remaining mathematical target

Matching-based allDifferent filtering goes back to
[Regin (AAAI 1994)](https://cse.unl.edu/~choueiry/Documents/ReginAAAI-1994.pdf).
[Downing, Feydy and Stuckey (2012)](https://research.monash.edu/en/publications/explaining-alldifferent/)
study explanations for allDifferent propagation.
[Ohrimenko, Stuckey and Codish (2009)](https://research.monash.edu/en/publications/propagation-via-lazy-clause-generation/)
develop lazy clause generation. Logical subproblem cuts and master search are
part of [logic-based Benders decomposition](https://arxiv.org/abs/1910.11944).
[Doyen and Raskin (2009)](https://lmcs.episciences.org/1027)
use simulation preorders and antichains to avoid explicit automata constructions.
These are the relevant baselines; the general ideas of Hall explanations,
logical cuts or simulation pruning are not claimed as new here.

The contribution in this continuation is their source-specific derivation,
formal hypotheses, exact receiver and counting distinctions, explicit
reconstruction, and charged acquisition/composition in this compiler.

The remaining universal target is now concrete: construct a stronger
source-acquired, operator-closed representation, or prove a polynomial budget
for the residual frontier after sufficient lawful preprocessing, with acquisition
and final readout both charged on every translated instance. The raw profile
order already has the explicit exponential counterexample above, so a uniform
bound for that unchanged order is not left as an untested conjecture. Equal
terminal consequences alone are too
weak for composition; preserving the whole weighted fiber can be unnecessarily
expensive for existence. The new prefix simulation gives a proved intermediate
contract and an example where it removes an exponential representation cost.
