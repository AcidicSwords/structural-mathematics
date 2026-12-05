# Nonlinear residual projection (NB.01–06)

Continuation of [GB/AB](GUARDED_BOUNDARY_ACQUISITION.md), [EX.03–07](EXISTENTIAL_FRONTIER.md),
[AG.00/05/09](ALGEBRAIC_OBSERVER.md), [CR.07/12–18](COMPOSITIONAL_RESIDUALS.md), and
CO/RR/FI. 2026-12-05. The target is the standard uniform deterministic
bit-complexity problem P versus NP, not the existence of a finite decision
procedure. No unconditional solution or independent publication priority
is claimed. Historical manifests and proof-ledger scope are unchanged.
The Lean file contains the exact projection and executable reference
correctness targets, plus explicit finite-machine complexity definitions.
Its kernel status must be checked on the commit; Python execution is
independent of that admission.

## NB.01 — Actual Boolean ring and source-local acquisition

Let B_n=F_2[x_1,...,x_n]/(x_i^2-x_i for all i). It is the ring of all
functions on the Boolean cube: each point a has indicator
delta_a=product_(i:a_i=1) x_i product_(i:a_i=0)(1+x_i), and the indicators
form the evaluation basis. Every polynomial reduces to a multilinear
one, so the ring has dimension at most 2^n; the 2^n independent point
indicators show equality and uniqueness of multilinear coordinates.
Multiplication of squarefree monomials uses support union, and addition
uses parity cancellation.

For each actual clause scope S of a width-at-most-three CNF, intersect
all source clauses whose scopes lie in S. At most 8 local Boolean
assignments are tested. For every forbidden assignment a on S acquire
delta_a in B_S, extended to B_n. A point indicator is zero on every
allowed local assignment. Conversely an assignment violating an original
clause violates its own scope table and makes at least one such
indicator 1. Thus simultaneous zeros of the acquired rows are exactly
the source models. For each table, these indicators span the ENTIRE
vanishing function space on its local scope. This is not merely the
affine hull. All linear combinations preserve the zero set; conversely
the original rows belong to the span. There are <=8m raw rows, each
of <=8 terms, and acquisition including the subset-clause comparisons
is polynomial in the 3-CNF description length.

These local equations also admit a signed-integral transfer: introduce
a Boolean observation q_T=product_(i in T)x_i for every monomial used
on a local scope and include the corresponding local table with these
digits. A valid rowwise GF(2) identity sums against arbitrary signed
row weights to the same identity on the monomial marginals modulo two.
Overlap identifies shared monomial observations. A linear combination
equal to the constant 1 excludes the normalized signed integral profile
directly. This is the nonlinear analogue of AB.01; the Python producer
implements Boolean source-row algebra, not the full explicit signed
table producer.

## NB.02 — Shared residual elimination

Let F be any finite system of equations f=0 over B_n. Fix an input x
and denote the other coordinates by z. Write f^0(z)=f(0,z) and
f^1(z)=f(1,z). Let V_0 and V_1 be their respective linear spans in
B_(n-1). A value z admits an extension iff V_0 vanishes on z OR V_1
vanishes on z. Equivalently, every product a*b with a in V_0 and b
in V_1 vanishes at z: if neither branch vanishes, a nonzero value
from each has nonzero product. This proof works for functions with
values in any integral domain; the Boolean ring itself has zero
divisors, so the argument is POINTWISE in F_2, not a domain claim
about B_n.

Compute U=V_0 intersect V_1 and complements V_0=U direct-sum A,
V_1=U direct-sum B. The exact projected equation space can be taken as

    W = U + span {a*b : a in A, b in B}.

Proof: a common equation must vanish in either branch. On its zero
set, branch feasibility reduces exactly to vanishing of A or B.
Pointwise multiplication is bilinear, so bases of A and B suffice.
Taking a row basis of W preserves precisely the zero receiver.
The number of new candidate products is dim(A)*dim(B), rather than
|F|^2. Output rank is at most dim(U)+dim(A)*dim(B).
This is a generator-space bound, not a lower bound on the size of a
zero-equivalent circuit, ideal presentation, or arbitrary decision proof.

Compute the common space by reducing a basis of V_1 modulo a triangular
basis of V_0, retaining the original V_1 combinations. A reduced-zero
dependency supplies a vector in the common space. Independent reduced
images together with these dependencies generate the original basis,
so all kernel vectors are generated. Basis extension of U inside
each branch gives the complements. Neither a global membership oracle
nor an enumeration of source models is used.

At the ideal level, in a Boolean ring I intersect J = I*J: a member f of
both satisfies f=f^2 in I*J, and every product term belongs to both.
The displayed rule computes generators for that existential intersection
by shared linear residuals, without first acquiring either full ideal.
It is a Boolean specialization of algebraic elimination and is related
to resolution/Davis-Putnam variable elimination and Boolean Groebner
bases. No claim of priority for these classical operations is made.

## NB.03 — Nonlinear functional pivot by actual derivative acquisition

Every Boolean polynomial has unique decomposition f=f^0+x Delta_x f,
where Delta_x f=f^0+f^1 and Delta_x f is independent of x. The
operator Delta_x is F_2-linear. Given the current equation span V,
compute its image under Delta_x, recording source-row combinations.
If 1 belongs to that image, acquire a polynomial p in V with
Delta_x p=1. Necessarily p=x+h(z). This is an actual constraint,
so all satisfying assignments have x=h(z). Project by replacing every
f in a basis of V by

    f^0+h*Delta_x f.

This is exact in BOTH directions, with unique lift x=h(z). The
substitution is linear on V and kills the nonzero pivot p, so the
output row rank is at most dim(V)-1. No search over candidate h
functions, supplied gate decomposition, or Boolean assignment is
needed: only elimination on the derivative image. For example the
two source equations x+xy+yz=0, xy=0 acquire x=yz by cancellation.
A polynomial with zero derivative is x-independent; if 1 is not in
the derivative image this particular functional-pivot rule declines,
not a proof that x has no functionally forced value.

Use NB.03 first and NB.02 otherwise. Select a remaining variable with
a small actual pivot/low incidence, or replay an explicit order.
Every step reduces the number of remaining variables. If 1 is in the
current row span, return UNSAT. If the span is zero, choose arbitrary
remaining bits and lift through the stored pre-projection constraints
in reverse order: test branch 0 and use 1 only when 0 fails. NB.02/03
guarantee a successful branch. Check the final model on the original
clauses. With no variables, all functions are constants; a nonzero
row is 1. This gives unconditional termination and correctness of the
complete solver. A capped run may return UNKNOWN. Replay reconstructs
the actual source rows and exact projections, checks the reported
statistics and contradiction or original model; it is not merely a
check of a claimed final polynomial detached from its source.

## NB.04 — Actual bit-cost invariant, not a rank-only claim

Let T_i be the total number of monomial occurrences stored across the
row basis after step i; n is the number of densely renumbered variables.
Each monomial mask has n bits. The two restricted row families and
the derivative family use at most T_i distinct masks each; their row
combinations use only their union, and the pivot witness uses only
the original masks. A candidate product of such rows uses at most
T_i^2 distinct union masks. There are at most T_i^2+T_i candidate rows
in a shared elimination, and at most T_i rows in a functional
elimination. Intermediate basis combinations cannot introduce a
monomial outside the union of candidate monomial supports, which
has size O(T_i^2+T_i). Therefore elementary deterministic exact
sparse operations (use sorted lists if necessary instead of hash
tables) take polynomial bit time in n and 1+T_i at each step.
Testing every possible pivot/choice costs a further polynomial
factor n. Retaining history, reading the source and replaying the
witness also have polynomial cost in these same quantities over
at most n stages.

In particular if max_i T_i has a uniform polynomial bound in the
input bit length, the algorithm decides 3-SAT in polynomial time.
The proof does not infer such a bound from output rank alone.
The Python implementation uses sets and a step budget, not a certified
bit-operation budget or a compiled machine-time theorem.

A concrete representation breaker: retain n original bits and encode
with O(n) bounded-width CNF gates the requirement that the bits are
neither all zero nor all one. Its forbidden set is the two antipodal
points. After eliminating the auxiliaries, EVERY exact system of
multilinear GF(2) equations on those original bits has a nonzero
equation taking value 1 at each excluded point. All equations must
vanish on every other point, so every equation is one of
0, delta_a, delta_complement(a), delta_a+delta_complement(a).
In any independent polarity choice (x_i or 1+x_i), one of the
excluded points has at least ceil(n/2) zero coordinates. Its point
indicator has exactly 2^(number of zeros) distinct multilinear
monomials. The two antipodal indicators share just the full
monomial (both supports require all n variables together); their
sum has at least 2^ceil(n/2)-1 monomials. Thus every exact sparse
equation system on that projected interface has exponential size,
even after choosing polarities, although the original CNF is small.

Cross this particular representation boundary without changing
semantics: the failure indicator has the factored circuit
product_i(1+x_i)+product_i x_i, size O(n), since the two supports
are disjoint. More generally in a Boolean ring the ideal generated
by f_1,...,f_m is principal, with generator
D(F)=1+product_i(1+f_i). Each f_i D(F)=f_i by idempotence, and D(F)
is in the ideal by expansion; consequently both ideal inclusions
hold. D(F) is exactly the failure function. Existential elimination
maps D to D^0 D^1; with common part U and residuals A,B the projected
failure is D(U)+(1+D(U))*D(A)*D(B). This provides a factored
alternative when the explicit sparse basis is too large. Its
global circuit-size growth and canonical zero tests are distinct
obligations. The breaker is about a demanded exact retained
projection, NOT every elimination order for decision, and NOT a
separation of complexity classes. EX.04's live projection and
guarded acquisition are additional representations that can bypass
particular cases.

## NB.05 — Nonlinear conservation acquired from ordinary 3-CNF

For k independent pairs x_i,y_i, encode separately a_i=x_i*y_i
and b_i=x_i*y_i, then encode two XOR chains with sums of a_i and b_i
fixed to opposite bits. Each gate's truth relation is encoded by
the four forbidden assignments on its three variables. The source
has 6k-2 variables and 16k-6 clauses for k>=1 (when k=1, the
two final units replace both empty XOR chains). The AND graph has
full affine hull: its four allowed points are affinely independent.
Each AND failure polynomial a_i+x_i*y_i vanishes on the local gate,
and hence belongs to the NB.01 local indicator span, likewise b_i.
Adding the 2k identities gives sum_i(a_i+b_i)=0. Adding the two
parity-chain consequences gives sum_i(a_i+b_i)=1. Hence 1 belongs
to the source row span, detected before any variable elimination.
No supplied gate labels or guessed global polynomial directions.

The original local affine relaxation is feasible: the AND gates
give no affine constraint; choose distinct feature parities and
corresponding XOR outputs. The original singleton marginal LP is
also feasible: put 1/2 on both values of each input and each
feature, use equal mass on 000,111 for each AND relation, uniform
allowed rows for internal XORs, and the two allowed input pairs
for each fixed final XOR output. All singleton marginals agree,
including the final units. Thus the immediate nonlinear cancellation
is stronger than either standalone relaxation on this family.
No claim is made that guarded learning or another algorithm needs
exponential time on it.

At k=20 the independent test observes n=118, m=314, 318 raw
local rows and zero variable eliminations. Other executed tests:
3720 exact projection-vs-Boolean-enumeration comparisons in both
projection modes, 1848 full decisions with forward, reverse and
source-selected orders (all 256 two-variable clause subsets and
360 seeded formulas); original row semantics checked for every
assignment in these small sources, altered receipts and missing
source rejection, empty source and empty clause, step-budget
refusal, 30 common equations retained without a quadratic
cross-product. The first pivot test expected an unnecessarily
reduced representative h; it was repaired to require a genuine
nonlinear derivative combination instead. Source blob
988f4cec65f23f4c73f67aa7e408187899359f29 and test blob
dff2dcda9d6e753e9444b551ee055b796a6e8ee7 are the exact locally
executed bytes.

## NB.06 — Exact Lean statement of the Clay target

research/graded_wave/NonlinearBoundary.lean gives candidate kernel
proofs of pointwise product-zero equivalence, vanishing under linear
span and shared submodule projection, exact one-variable and iterated
existential projection, list implementation of the uncompressed
projection, correctness for all finite CNFs of the executable
decideCNF, GF(2) interpolation and functional-pivot lifting. The
sparse Gaussian implementation and its bit-cost proof remain
separate written/reference obligations.

ComplexityTarget.ClassP uses ONE fixed Mathlib TM2 machine for a
Boolean decision function with a Polynomial Nat time bound in
the actual identity-encoded input bit length. Every stack alphabet
is explicitly finite. ClassNP uses the same machine model for one
fixed deterministic verifier on a self-delimiting pair (input,
certificate), with a polynomial certificate-length bound. P_eq_NP
and P_ne_NP are exactly equality and inequality of those classes.
This is not a definition in terms of arbitrary Lean function cost,
one circuit per input, or a promised semantic oracle. The standard
finite stack/Turing machine translations preserve polynomial time:
a tape is represented by two stacks and finite control; a stack
machine is simulated by finitely many tape segments with polynomial
head-movement cost. Cleanup to the specified halt configuration
adds at most polynomial time. These standard model translations
are not yet proved in this workbench.

ThreeSAT uses a fixed unary-count, unary-variable-index CNF bit
encoding, explicit n, valid indices and clauses of width <=3.
Renumber the distinct variables densely for polynomial equivalence
with ordinary binary-literal 3-SAT; parse and translate both ways in
polynomial time. The formal machine-level bridge threeSAT_transfer
exposes, rather than hides, P subset NP, Cook-Levin/3-SAT completeness
and polynomial machine composition as premises. Those reductions
and the machine implementation of the optimized solver are not
kernel-proved by the mathematical projection lemmas.

The desired unconditional assertion remains P_eq_NP or P_ne_NP.
A proof of correctness of a finite decision function is not a
proof of polynomial running time. The next quantitative task is
to acquire the compressed projected *failure interface* using
factored representations and source-derived algebraic cancellation,
and prove a uniform total bit-cost bound for it or a lower bound
on all polynomial decision methods, not just the sparse language.

Reproduce:
    python tests/verify_nonlinear_boundary.py
    cd formal
    lake env lean ../research/graded_wave/NonlinearBoundary.lean

Classical precedents: Boolean quotient-ring data structures
(Brickenstein and Dreyer, PolyBoRi,
https://doi.org/10.1016/j.jsc.2008.02.017);
polynomial calculus degree lower bounds
(Miksa and Nordstrom, https://doi.org/10.1145/3675668);
Davis-Putnam variable elimination and Boolean quantification.
The fixed sparse-generator obstruction does not apply to arbitrary
extension predicates/circuits. Clay's exact open problem:
https://www.claymath.org/millennium/p-vs-np/.

## NB.07 — Integrated compressed support and reciprocal receiver acquisition

Use one shared tagged GF(2) acquisition kernel (src/receiver_span.py).
Its echelon row r carries the XOR tag t of actual independent input rows.
Each elimination adds r to the candidate and t to its tag, preserving
candidate = residual XOR selected original rows. A nonzero residual gives
a new independent actual generator; a zero residual gives a replayable
dependence. Sparse supports and canonical support DAGs supply the same
ordered coordinate interface. The chemistry mixed-product compiler uses
the packed version of the very same kernel; it retains the factor
decomposition of each actual generator and broadcasts its output direction.
This is the common algorithmic operation, not a claim that the SAT
zero receiver and the quantum phase/restoration receiver are identical.

For the ZDD backend a node (x,a,b) denotes a+x*b with later variables in
both children. Zero suppression removes b=0. Uniqueness follows from
unique squarefree support and unique low/high split. The product identity
(a+x*b)(c+x*d)=a*c+x*(a*d+b*c+b*d) uses x*x=x, and restriction returns
a or a+b at that coordinate. The recursive implementation memoizes these
operations; leading monomials and counts do not enumerate the support.
This preserves the earlier exact projection and derivative pivot rules.
The explicit sparse support and canonical DAG are alternate backends;
neither a polynomial rank nor a small final live DAG proves a uniform
bound on total allocated nodes or acquisition time.

Source-local degree-ordered reduction also acquires the entire affine
intersection of the polynomial row span. Transfer those actual equations
by definitional XOR encoding into affine_boundary.py's existing
guarded LP route. The seven-variable duplicated AND example with a
nonlinear-derived zero followed by disjunctive implication refutes at
zero projection/guard-learning budget, while the original affine hull,
root nonlinear span and LP separately remain inconclusive.
The hybrid route checks each decision by source-bound replay.

The integrated local tests passed 98,304 packed/sparse/DAG membership
and original-row tag reconstructions, 3,720 projection comparisons,
1,848 sparse decisions and 720 compressed decision replays. An exact
32-variable antipodal retained projection has 2^32 total logical
monomial occurrences, 94 live DAG nodes, and 114,260 total allocated
nodes in this implementation. This is an exact finite measurement, not
an asymptotic cost theorem; the total allocation is deliberately retained.
The original NB.05 blob references document their earlier dated test,
not the current shared-backend bytes.

Run python tools/project.py run check-receiver-span and
python tools/project.py run check-nonlinear-boundary. The formal file
retains the full decision statement and explicit machine-complexity
target; its new repaired proof status is determined by CI, not by the
Python tests.
