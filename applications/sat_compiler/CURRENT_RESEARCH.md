# The full P-versus-NP target: uniform acquisition and exact composition

## Result and scope

This continuation does **not** prove either P = NP or P ≠ NP. It checks the
connection to the exact deterministic-machine/checking-relation statement,
proves a source-level witness-transport reduction, and establishes a balanced
representation/composition theorem covering every finite CNF under explicitly
retained semantic and cost hypotheses. No universally efficient SAT
instantiation of those hypotheses has been obtained.

The preceding source-acquired guards, matching representation, exact boundary
elimination, binary-CNF receiver, and compiler remain available. Their
[resource/guard checkpoint](CHECKPOINT_RESOURCE_GUARDS.md),
[Hall/profile checkpoint](CHECKPOINT_HALL_PROFILE.md), and
[matching/boundary checkpoint](CHECKPOINT_MATCHING_BOUNDARY.md) preserve the
earlier statements and evidence. The current work changes the formal
development and its research documentation; it does not change the Python
compiler's algorithm.

The useful advance is a precise separation of four requirements:

1. A representation denotes the required source relation exactly.
2. A uniform algorithm acquires that representation from the actual source.
3. All repeated compositions, including failed candidates, remain globally
   bounded in encoded size and total work.
4. The requested final consequence can be read from the representation at the
   stated cost.

Short representations alone establish none of the other three requirements.
The new proofs make two particular failures concrete and give an explicit
sufficient growth law for the positive composition route.

## 1. The formal target uses actual Cook machines

Let a polynomial-time checking relation $R$ decide its entire encoded-pair
language. For a fixed certificate exponent $k$, write

\[
L_{R,k}=\{w:\exists y,\ |y|\le |w|^k\ \land R(w,y)\}.
\]

`Resolution.MachineQuantifiers.equality_iff_relation_clocks` proves the exact
binary relation formulation:

\[
\mathrm P=\mathrm{NP}
\iff
\forall A,R,k,\quad
\operatorname{Check}_A(R)\in\mathrm P
\Longrightarrow
\exists M,d\;\forall w\;\exists b,
\]

where

\[
\operatorname{state}\bigl(M^{|w|^d+d}(\operatorname{start}_M(w))\bigr)
=\operatorname{halt}(b),
\qquad
b=\mathrm{true}\iff w\in L_{R,k}.
\]

The quantified machine has finite states and tape symbols and performs actual
deterministic single-tape transitions. Its machine and exponent are fixed
before all input words. The certificate bound is exactly $|y|\le |w|^k$,
including the short-input cases. The checker must decide the whole encoded
language; it is not an oracle available only on promised inputs.

The dual theorem, `separation_iff_relation_obstruction`, says that one
polynomial checking relation and one certificate exponent must defeat every
deterministic machine and every polynomial clock. A timeout is a failure to
produce the correct halted answer, just as an incorrect halted Boolean value
is. Neither theorem asserts that its right-hand side holds.

The existing `Joint.Exec.BinaryBridge.equality_iff_clock` specializes this
target to binary CNF satisfiability using the pinned upstream verified
Cook-Levin construction. The final upstream completeness theorem discharges
the tableau compiler and checker premises; they are not silently left as
assumptions in this endpoint. Malformed binary words are covered and rejected.
The existing `LongValid` endpoints also express the negative direction on
arbitrarily long valid CNF encodings and on all correct total SAT solvers.

### Why the order of quantifiers is part of the mathematics

The new module constructs a genuine finite machine that returns a fixed
Boolean after one physical tick. Consequently it proves, for every Boolean
specification $f$,

\[
\forall w\;\exists M_w,\qquad
M_w\text{ is polynomial-time and returns }f(w)\text{ on }w.
\]

One simply chooses the constant-answer machine whose answer is $f(w)$.
This theorem provides no method for discovering the right answer from $w$.
The incorrectly reordered SAT condition is therefore already true. It cannot
replace $\exists M,d\;\forall w$, even if the per-input machine has a
one-step bound.

### Alphabet and encoding scope

The pinned `PvsNP.P` and `PvsNP.NP` are defined over `Bool`. Binary Cook
machines with unrestricted polynomial exponents are a standard presentation
of the full problem. Cook's official statement explains the efficient coding
between any fixed finite alphabet of size at least two and a binary alphabet.
A resolution of this binary target would therefore resolve the conventional
problem; it is not a bounded-width or restricted-machine substitute.

The current tree does **not** contain a separate kernel-checked transfer
theorem for every arbitrary finite input alphabet. That additional theorem
would need actual encoders, malformed-code rejection, machine simulations,
polynomial overhead, and the exact certificate convention. The generic
`POver` clock lemma does not supply that simulation.

The binary CNF grammar uses unary variable indices. This is compatible with
the verified completeness construction, which generates densely named
variables and bounds its actual output and runtime. A Python formula with
arbitrary integer labels needs an explicit normalization/encoding realization
before its object-level event counts become a bound for this machine grammar.

See [the machine audit](resolution_push/MACHINE_QUANTIFIER_AUDIT.md) for the
source declarations and the scope of the independent inspection.

## 2. A small future-changing transport can still contain the SAT answer

Fix any CNF $F(x)$, introduce a fresh Boolean $b$, and construct the actual
guarded CNF

\[
G_F(b,x)=\bigwedge_{C\in F}(\neg b\lor C(x)).
\]

Its two fibers are exact:

\[
G_F(0,x)=\mathrm{true},\qquad G_F(1,x)=F(x).
\]

In particular $G_F$ itself is always satisfiable, and every assignment to the
original variables supplies an explicit false-branch model. Define a
requested directional transport to be a total map $T$ satisfying

\[
\forall x,\quad G_F(0,x)\Longrightarrow G_F(1,T(x)).
\]

The new `WitnessTransportAcquisition` module proves

\[
\boxed{\ \exists T\text{ with this property}\iff F\text{ is satisfiable}.\ }
\]

**Proof.** Given such a map, apply it to the all-false original assignment.
Its output satisfies $F$. Conversely, if $a$ satisfies $F$, the constant
map $T(x)=a$ transports every false-branch model to the true branch. Both
directions are proved without assumptions on the shape of $F$. Empty
formulas and formulas containing an empty clause are included.

For $n$ variables, that constant map has a code consisting of exactly $n$
Boolean values. The module gives the code, its decoder, and the reconstruction
identity. This code is linear in the declared finite domain of $n$ variables.
Relating $n$ to an encoded source length additionally requires a proved dense
normalization of the occurring variables; unused declared coordinates are not
bounded by the current code theorem. Even when such a short code exists,
acquiring it means finding a satisfying assignment. Deciding
whether the requested transport exists means deciding SAT.

This is a directed acquisition result. A SAT algorithm need not perform this
particular transport: it can keep the easy $b=0$ branch when solving $G_F$.
The construction does not establish a lower bound for all transport policies,
all SAT algorithms, or all deterministic machines. Its consequence is that
"short transport exists" cannot discharge the source acquisition obligation.

### Exact growth in the actual binary language

The executable source transformation reserves atom zero for $b$ and maps
each original atom $v$ to $v+1$. In the project's binary CNF grammar,
the following exact length identity is proved:

\[
|\operatorname{encode}(G_F)|
=|\operatorname{encode}(F)|+\operatorname{size}(F)+2|F|,
\]

where $|F|$ is the number of clauses and `size` counts literal occurrences
plus one per clause. The derived bound is

\[
|\operatorname{encode}(G_F)|\le4|\operatorname{encode}(F)|.
\]

This is a proved linear **output-length** bound and a source-semantic
reduction. This module does not additionally realize the transformation on a
physical Turing machine or claim a proved machine runtime for it.

### Existence and counting remain separate

A constant map usually merges many assignments. It certifies nonemptiness of
the target fiber, not equality of its number of models. For example, with one
original variable and $F(x)=x$, the false fiber has two models and the true
fiber has one, yet a constant transport exists.

The earlier matching and exact-boundary results retain their own ownership,
looplessness, clique-partition, shared-witness, exterior-goal and lift-weight
hypotheses. An existence-preserving map does not replace the injection,
bijection, or weighted fiber identity needed by a counting theorem. No
conclusion about exact #SAT evaluation follows from the new existence proof.

The inspection also found that the repository already handles shared-circuit
composition of repairs and proves that checking a supplied global repair can
encode UNSAT. These existing results are used, not duplicated. See
[the continuation audit](resolution_push/CONTINUATION_TRANSPORT_AUDIT.md).

## 3. Balanced composition: the exact sufficient growth law

Let $R$ be a representation type and $D(r,x)$ its meaning under one shared
assignment $x$. Suppose `acquire` and `join` obey

\[
D(\operatorname{acquire}(a),x)\iff\operatorname{source}(a,x),
\]

\[
D(\operatorname{join}(r,s),x)\iff D(r,x)\land D(s,x).
\]

`BalancedClosureGrowth.compile_exact` proves that compiling any balanced tree
preserves the conjunction of its leaf relations. The same $x$ appears on
both sides of every join. Replacing this with separate existential witnesses
would be false: $x$ and $\neg x$ each have a model, but their conjunction
has none.

A Boolean readout $q$ requires the additional law

\[
q(r)=\mathrm{true}\iff\exists x\,D(r,x).
\]

Only with that law does `readout_exact` turn exact representation into an
exact SAT decision. It makes no assertion that such a readout is cheap.

### Representation size

Let $s(r)$ be a nonnegative size measure, typically an encoded length plus
one. An algorithmic application must prove that this measure bounds a faithful
finite encoding; assigning small abstract weights does not establish compact
storage. Assume each acquired leaf has size at most $S$, and assume

\[
s(\operatorname{join}(r,t))\le c\bigl(s(r)+s(t)\bigr).
\]

For a fully balanced tree of height $h$, induction gives

\[
s(\operatorname{compile}(T))\le S(2c)^h.
\]

If $2c\le2^d$ and $N=2^h$ is the number of leaves, then

\[
\boxed{\ s(\operatorname{compile}(T))\le S N^d.\ }
\]

The proof includes every intermediate subtree. A constant multiplicative
factor at each of logarithmically many levels becomes a fixed polynomial
exponent. The factor and exponent must remain uniform across inputs for this
to be a uniform polynomial bound.

### Total charged work

The module defines a work recurrence that sums every leaf acquisition and
every join. Suppose acquisition costs at most $A_0$, a join costs at most

\[
K(s(r)+s(t))^e,
\]

and final readout costs at most $L s(r)^f$. The proved total bound is

\[
\boxed{
W(T)+\operatorname{readoutCost}(\operatorname{compile}(T))
\le
2N\left[A_0+K(2SN^d)^e\right]+L(SN^d)^f.
}
\]

This is an explicit polynomial expression in $N,S,A_0$, for fixed
$c,d,K,e,L,f$. The total includes the supplied acquisition, join and readout
charges. It does not identify those natural numbers with physical runtime by
definition. Source parsing, construction/traversal of the schedule, indexing,
allocation, coefficient bit lengths and other work must be covered by an
actual realization, either within those charges or by an additional proved
preprocessing/runtime term.

### Why merely polynomial local growth fails

Consider a materialized table for one free Boolean variable: it has two rows.
Combine independent tables by their Cartesian product. Every merge has the
local polynomial size bound $ab\le(a+b)^2$, but a balanced construction obeys

\[
s_0=2,\qquad s_{h+1}=s_h^2,
\qquad s_h=2^{2^h}=2^N.
\]

The new module proves this on actual lists of Boolean rows. The list has
exactly $2^{2^h}$ entries, and each row has length $2^h$. The exponential
quantity is materialized data, not just the numerical magnitude of a compactly
encoded integer. At $N=16$, the list already has 65,536 entries.

This refutes the specific inference from polynomial local closure to a
polynomial global representation. It is not a general time lower bound for
SAT: a different representation can store the unrestricted relation compactly.

## 4. Every CNF has a linear-size balanced source schedule

The `BalancedCNFComposition` module removes a coverage assumption from the
preceding theorem. For a formula with $m$ clauses, it defines

\[
h=\lfloor\log_2(m+1)\rfloor+1,
\qquad N=2^h\le2(m+1).
\]

It then constructs a fully balanced tree containing every actual clause and
pads unused positions with a distinct `True` identity. Padding never uses an
empty clause: the empty clause means `False`. Leaves are indexed by
`Option (Fin F.length)`, so the acquisition hypotheses range over the actual
source clauses and the identity, rather than all clauses of unbounded length.

The kernel-checked statements include:

- Exact assignment semantics: the source tree denotes $F(x)$.
- At most $4(m+1)$ total tree nodes.
- Exact existence readout for every CNF, given the three semantic laws.
- The explicit total charged-work bound

\[
4(m+1)\left[A_0+K\bigl(2S[2(m+1)]^d\bigr)^e\right]
+L\bigl(S[2(m+1)]^d\bigr)^f.
\]

Empty formulas, empty variable types, empty clauses, repeated clauses and
arbitrary shared variables are allowed. Thus no translated CNF is omitted
because its clause count is not a power of two or because it falls outside a
graph-width promise.

This proves **universal coverage of the schedule and conditional composition**.
It does not prove that the matching compiler's representations satisfy the
size/readout hypotheses on every source. Nor does a theorem with parameters
for an individual $F$ make those parameters uniform across all $F$.

To obtain a polynomial bound in binary input length $n$, one would still
need fixed algorithms and fixed exponents, polynomial bounds $S(n),A_0(n)$,
the encoded-length bound $m\le n$, a polynomial source-to-representation
realization, and the polynomial exact readout. With these contracts actually
instantiated, the displayed inequality supplies the global arithmetic bound;
an actual-machine realization and the verified class bridge supply the
complexity consequence. If $S(n)\le a(n+1)^p$ and $A_0(n)\le b(n+1)^q$,
one degree for the displayed charged bound is

\[
\max\{q+1,\ e(p+d)+1,\ f(p+d)\}.
\]

Any separate preprocessing or machine-realization overhead must be added.
The additive growth law is sufficient, not a necessary condition for every
possible representation: a different construction may instead prove a global
amortized potential or another sharing bound.

### The readout obligation is substantive

Ordinary CNF syntax already has cheap acquisition and additive conjunctive
composition: store the formula and concatenate clause lists. Its semantics
is exact under a shared assignment. Testing that assignment is polynomial.
The final existential readout is precisely SAT.

This provides a direct diagnostic for any new representation proposal.
Compact syntax and exact closure are not enough. A successful construction
must improve the existence query while retaining efficient acquisition and
composition. The separation of succinctness, supported transformations and
supported queries is the established knowledge-compilation viewpoint, rather
than a new complexity theorem of this project.

## 5. What the broader repository already supplies

The audit followed the active continuation through the existing repairs,
shared circuits, source guards, finite-rank interfaces and machine bridge.
It found several ingredients that should not be rebuilt as apparent new
progress:

| Ingredient | Existing result | Remaining use condition |
|---|---|---|
| Shared repair composition | Actual circuit sharing with additive gate accounting | Acquire correct repairs uniformly |
| Common-witness repair algebra | Commuting retractions and common-model fallback | Obtain the model/repairs without assuming SAT solved |
| Global repair validation | Small repair circuits can encode UNSAT in validity | Bound and justify validation work |
| Decision-to-witness conversion | Actual pinned CNF queries, reconstruction and query-length/call bounds | Supply a polynomial exact SAT receiver |
| Physical query-loop composition | One continuing machine tape, prepared workspace and finite loop | Discharge initialization and efficient receiver premises |
| Resource/frontier compiler | Complete source-bound existence semantics and reconstruction | Bound the entire acquired trace in input length |
| Finite-rank operator compression | Exact contextual tests under stated closure/rank hypotheses | Obtain an efficient, source-derived SAT instance of those hypotheses |

These links preserve useful structure. None is licensed to erase a
correlation, switch from shared to independent witnesses, ignore reconstruction,
or charge only the successful branch of discovery. An output-sensitive bound
in an acquired trace remains different from an input-only worst-case bound.

## 6. The negative direction has a real but insufficient machine lower bound

The existing development contains more than representation-specific lower
bounds. Its theorem
`PvsNP.SATCrossing.ValidSource.valid_near_quadratic_at_every_length` quantifies
over every correct machine in the actual Cook single-tape model. At every
length $N\ge3841$, it supplies a valid unsatisfiable CNF encoding such that
any halting bound $t$ satisfies

\[
N^2\le743424(\log_2N+1)(|M.\mathrm{State}|+3)(t+N).
\]

For a fixed correct total machine, this is a near-quadratic time lower bound.
It does not exclude a quadratic, cubic, or higher-degree polynomial solver.
This is an existing result re-examined in the present audit, not a newly
obtained lower bound.

The accompanying `CrossingCeiling` proof explains why scaling the same
separated-half argument does not close that gap. Distinguishable rows must
have different left halves; $B$ bits allow at most $2^B$ such rows. The usable
per-cut threshold is below $B$, and the numerical counting target is bounded
by the square of total input length. That is a proved ceiling for this
particular argument, not a limit on all possible lower-bound methods.

A separate existing `CookFeedback` result checks the direct self-reference
attempt. An explicit tableau with $T$ time rows has an encoded size of at
least $4T+7$ bits. The advertised positive polynomial clock on the resulting
formula therefore exceeds $T$. Padding cannot restore the required deadline
closure. This is about the advertised clock, not a claim that every machine
actually spends its full clock; a program-level fixed point does not supply
an equal-size, equal-deadline finite-word fixed point.

Thus both directions were investigated. The upper route still lacks a
universally efficient exact acquisition/readout construction; the audited
lower route still lacks a mechanism that excludes every fixed polynomial
exponent. The existing conditional magnification results retain the uniform
upper-construction and cofinal lower-bound hypotheses needed for that lift.

## 7. The unresolved mathematical statement

For the positive direction, the shortest sufficient target remains

\[
\exists M,C,d\;\forall w,\quad
M\text{ correctly decides binary CNF satisfiability on }w,
\qquad
\operatorname{time}_M(w)\le C(|w|+1)^d.
\]

The machine must reject malformed encodings and halt on every word. The new
balanced theorem gives a concrete way to organize a possible construction,
but the uniformly cheap exact representation/readout pair has not been
constructed.

For the negative direction, one must rule out every deterministic machine and
every fixed polynomial clock. Exponential tables, frontier widths, fixed
suffixes, particular matching policies and failures of individual repair
languages cannot discharge that quantifier. This continuation proves no such
unrestricted obstruction.

The decisive next mathematical task is therefore to construct and prove a
uniform source-derived representation whose **existence readout** and
**complete acquisition/composition cost** are both polynomial for arbitrary
CNF, or to establish an obstruction that applies to every deterministic
machine. Neither result is assumed by the current Lean source. The exact
contracts and counterexamples here identify where a proposed resolution must
provide new mathematics.

## 8. Verification and provenance

The consolidated source has **3,478 audited named theorem endpoints**,
including **54 new endpoints in four modules**. The actual whole-source build
and transitive axiom audit are recorded in
[the current receipt](evidence/current/consolidation_receipt.json). All
audited endpoints use only the permitted standard axioms `propext`,
`Classical.choice` and `Quot.sound`; individual endpoints may use fewer.

The new standalone sources are:

| Module | Endpoints | Scope |
|---|---:|---|
| [MachineQuantifiers](resolution_push/lean/MachineQuantifiers.lean) | 8 | Exact relation clocks and a concrete quantifier-order control |
| [WitnessTransportAcquisition](resolution_push/lean/WitnessTransportAcquisition.lean) | 27 | Requested transport iff SAT, code reconstruction, actual binary length |
| [BalancedClosureGrowth](resolution_push/lean/BalancedClosureGrowth.lean) | 12 | Exact conjunction, explicit size/work bounds, materialized exponential growth |
| [BalancedCNFComposition](resolution_push/lean/BalancedCNFComposition.lean) | 7 | Every-CNF schedule, semantics and conditional total bound |

The full assembly also reruns **66 semantic false controls**, including four
new controls for false padding, independent-witness conjunction, unwarranted
quadratic frontier growth, and an unjustified false-to-true transport. A
control counts as successful only when Lean rejects the false proposition;
missing imports or elaboration setup failures do not count.

Lean is pinned to 4.36.0. PvsNP is pinned to
`49e7ba37f3762d835585a0624c788021cf3d3259`; Mathlib is pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The relevant PvsNP import targets
were rebuilt from source in the restored environment. Mathlib dependencies
use the pinned official cache; this is not described as a fresh compilation
of all of Mathlib. The complete application proof bodies were freshly
compiled, rather than merely importing an old application object file.

The Python implementation is unchanged. Its previous executable replay is
retained with the resource checkpoint and remains bound to those unchanged
sources. The new theorem count is a verification inventory, not evidence
that the unrestricted complexity problem has been resolved.

## Primary references and novelty boundary

- Stephen Cook, [The P versus NP Problem](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf):
  the exact problem definition, alphabet coding and completeness baseline.
- Clay Mathematics Institute, [P vs NP](https://www.claymath.org/millennium/p-vs-np/):
  the official page continued to label the problem unsolved when checked on
  11 December 2026.
- Adnan Darwiche and Pierre Marquis, [A Knowledge Compilation Map](https://www.cril.univ-artois.fr/~marquis/darwiche-marquis-jair02.pdf),
  JAIR 17 (2002), 229–264: succinctness, query support and transformation
  support must be evaluated separately.
- [Pinned PvsNP source](https://github.com/dean-jordan/p-vs-np/tree/49e7ba37f3762d835585a0624c788021cf3d3259):
  the actual machine/checking-relation formalization and the verified
  completeness and search interfaces used by this application.

The guarded source construction and balanced-tree arithmetic use elementary
standard ideas. Their contribution here is an exact, source-bound Lean
integration and an explicit audit of their scope. No independent discovery
claim or new general complexity lower bound is made.
