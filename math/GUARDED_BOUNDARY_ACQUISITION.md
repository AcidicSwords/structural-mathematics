# Guarded and affine boundary acquisition (GB / AB)

**Experimental P versus NP continuation, 2026-12-05.** Dependencies:
[conditional boundary](CONDITIONAL_BOUNDARY.md), [graded waves](CONDITIONAL_WAVES.md),
[compositional residuals](COMPOSITIONAL_RESIDUALS.md), [goal-relative consequence](GOAL_CONSEQUENCE.md).
The target is the unrestricted, uniform deterministic polynomial-time decision
problem for 3-SAT, hence P versus NP. The results below do not settle it.
The Python reference was executed locally against the independent tests; the
Lean file contains candidate local proofs, not a claimed checked global theorem.
The complete guarded arithmetic table producer, integer-image closure engine,
polynomial-time LP implementation, and global complexity proof are separate
obligations; none is silently identified with the Python LP receipt checker.

## GB.00 — Exact problem and carrier

An explicit Boolean boundary presentation consists of tables R_i on scopes S_i,
including singletons. Every satisfying assignment restricts to a row in each
table. A signed profile assigns an integer lambda_(i,a) to each admitted row;
table weights sum to one and overlap marginals agree. Write A lambda=b for
these equations. Full overlap consistency may be used; singleton consistency
already suffices for the source LP used below. Pinning a table row means that
table's entire weight vector is the corresponding unit vector. Integral
exclusion deletes a row if its unit pin has no signed integral extension,
then repeats to a fixed point. Each strict step deletes a row; integer-image
membership is polynomial-time via integer normal forms in the bit model.
A true assignment supplies a simultaneous unit profile and survives all
sound extensions and exclusions. Signed profiles are not probabilities.

Uniform boundary acquisition (UBA): from any 3-CNF, construct in deterministic
polynomial time a polynomial-size, sound presentation (including permitted
derived Boolean coordinates) whose integral exclusion closure rejects every
unsatisfiable input. This is equivalent to P=NP: the forward direction runs
the compiler and integer closure; the converse decides the source then
returns respectively the normalized empty-scope singleton relation or an
empty relation on that scope. This converse is an equivalence, not a useful
construction of a source-derived presentation.

## GB.01 — Homogeneous binary exclusion

Let g be a Boolean guard and let q_0,...,q_(L-1) be guarded bits (q_j=0 when
g=0). Include the explicit pair tables (g,q_j) with rows (0,0),(1,0),(1,1)
and singleton overlaps. Assume the signed equations imply

    sum_j 2^j mu(q_j) = C mu(g),   C an integer < 0.

The fixed-point integral exclusion closure forces mu(g)=0. To prove it, put
r=C mod 2 in {0,1}. Pinning active pair row (1,1-r) forces mu(g)=1 and
mu(q_0)=1-r, which violates the identity modulo two. Delete that row.
The two remaining rows give mu(q_0)=r mu(g), even with signed weights.
Subtract and divide by two: the tail has coefficient floor(C/2) on mu(g).
That coefficient remains negative. Induct on L; the empty register gives
0=C' mu(g), C'<0, hence mu(g)=0 over Z. A true guard singleton pin is
impossible. This proof needs at most L pair deletions followed by the guard
exclusion (or earlier inconsistency). It does not suppose mu(g) or the
digit marginals were nonnegative or Boolean.

Lean local target: GuardedBoundary.negative_guard_exclusion formalizes the
whole finite induction at a closed set of signed profiles; RowStable is
the explicitly assumed rule relating the absence of a pin to its deleted
row. It is not a theorem that arbitrary abstract sets of profiles satisfy
RowStable.

## GB.02 — Conditional dual compilation and guard minimization

Given a literal seed G, condition the rational nonnegative relaxation by
D_G lambda=1, where each row of D_G selects the singleton row asserting a
literal. If infeasible, rational Farkas duality gives integer multipliers
y,z after clearing denominators, with

    c=A^T y+D_G^T z >= 0,    C=b^T y+1^T z < 0.

Drop zero entries of z. Let g be the conjunction of the remaining literals.
Define u_x=g AND x by local Boolean gates for each original coordinate x.
For each original table on S_i use a guarded table on g and {u_x:x in S_i}.
Its inactive row is (0,0,...,0); its active rows are (1,a), a in R_i.
The weights of active rows are lambda^g. Normalization and overlaps that
include g give A lambda^g=b mu(g). For each retained conditioning literal,
include the table on (g,u_x) with inactive (0,0) and active (1,v), where
v is its required value. These relations are valid by the definition of g
and give D_G lambda^g=1 mu(g). If opposite literals occur, both restrictions
remain sound and force g inactive. All new tables are sound for a genuine
source solution with the uniquely defined guard and gated coordinates.
The original source need not be assumed satisfiable.

Multiplying the equations gives c^T lambda^g=C mu(g). For each original
table, define guarded cost digits as the binary digits of c_(i,a) on active
rows and all zero on its inactive row. Each digit table has at most |R_i|+1
rows. The marginal identity is exact because it holds rowwise. Sum all
unsigned costs by full adders, including g in their scopes and using the
all-zero inactive row; active rows satisfy u+v+k=s+2k'. Choose a finite
register wide enough for the sum of the per-table maximum costs (at least
one bit, and no overflow). Include pair tables on g and each output digit.
Cancellation of intermediate gate weights gives the GB.01 identity.
GB.01 now excludes g=1 and proves the clause OR_(ell in G) NOT ell. A long
guard or learned clause uses a linear-size conjunction/OR circuit; no
global truth table is constructed.

With a polynomial-time rational LP algorithm, finding such a certificate
and constructing its guarded tables has polynomial bit cost in the explicit
presentation and seed size. Rational basic certificates have polynomial
bit length (determinant bounds); constant-width addition uses polynomial
many gates. The independent Python producer instead uses exact rational
Bland-rule phase I simplex, which terminates but has no claimed worst-case
polynomial pivot bound. It checks both a feasible primal result and an
infeasible dual result exactly. A trial of SymPy simplex returned an invalid
dual on a feasible instance during development; that implementation was
replaced, not trusted.

An inclusion-minimal LP-infeasible subguard is acquired in at most |G|+1 LP
tests: first find a dual and retain nonzero conditioning multipliers, then
try deleting each remaining literal. A failed deletion exhibits a feasible
relaxation, which remains feasible upon further deletions. This is inclusion
minimal for the relaxation, not minimum cardinality and not necessarily
minimal with respect to exact Boolean unsatisfiability.

## GB.03 — Source-generated closure and complete decision

Use one singleton table per original or definitional variable, and each
clause's admitted local rows. Clause width <=3 bounds the table size by 8.
The rational marginal relaxation implies sum of literal-true marginals >=1
on each clause, by summing the rowwise inequality with nonnegative weights.
A longer acquired clause is represented by a chain of exact OR definitions
r=p OR q, encoded as (-p OR r), (-q OR r), (p OR q OR -r), and a unit asserting
the final output. In the relaxation each gate satisfies r<=p+q, r>=p,q,
where symbols now mean literal-true marginals. Thus the chain implies the
same clause inequality. Its Boolean extension is unique for an assignment
to its operands. Each learned clause is source-certified and its extension
does not remove any source model.

Given two retained non-tautological logical clauses A OR x and B OR NOT x,
generate C=A OR B when non-tautological. If no retained subclause subsumes C,
test the guard that falsifies all its literals. The clause inequalities
force x>=1 and 1-x>=1 simultaneously, so the conditional LP is infeasible.
GB.02 yields a subclause of C. Add it and its bounded-width encoding. It is
new, since otherwise C would already have been subsumed. Do not enumerate
assignments to obtain the candidate. Test the root relaxation at each step;
an empty learned clause or unconditional dual certifies UNSAT.

Retained logical clauses use the variables present at entry to this
algorithm, not its later OR auxiliaries. At most 3^n distinct non-tautological
clauses exist over n such variables. Each iteration strictly extends the
retained set. Therefore the unbudgeted algorithm terminates. If no candidate
remains, all non-tautological resolvents are subsumed. To construct a model,
choose each variable in turn without falsifying any retained clause. If
both values would falsify clauses, those clauses have opposite pivot
literals and their resolvent is already falsified by the previous partial
assignment. It cannot be tautological, since a tautology cannot be falsified.
A retained subclause of that resolvent would already have been falsified,
contradiction. Thus a greedy extension always exists; a full assignment
satisfies all source clauses. No backtracking is needed after closure.

Each UNSAT receipt replays against the actual evolving source, reconstructing
all multipliers and extensions. A SAT result carries a model. A budgeted
incomplete run returns UNKNOWN. A fixed palette of p guards can also be
closed in <=p+1 sweeps by retiring each successful seed (a learned
subguard excludes it); this does not assert that any polynomial palette
suffices for unrestricted 3-SAT.

Using a polynomial-time LP backend, the source-generated algorithm's total
bit cost through k learning steps is polynomial in the original description
and k: every retained clause has width at most n, its OR chain is O(n),
and candidate pair enumeration is polynomial in the number of retained
clauses. The unconditional termination bound is exponential, not a
polynomial P=NP proof.

## AB.01 — Exact affine acquisition instead of guard enumeration

A linear XOR chain of n input variables with even output is expressible
using O(n) 3-CNF clauses. Each odd input assignment gives a full inconsistent
guard; every proper subguard extends to an even assignment. The corresponding
conditional local marginal LP is infeasible for each odd full guard, since
fixing its input bits forces the outputs of each XOR gate through the
four forbidden-row clauses, until the final asserted parity conflicts.
Every proper subguard has a true assignment and hence a feasible LP.
There are 2^(n-1) inclusion-minimal LP-infeasible guards on the input
coordinates. Enumerating them is not a viable universal acquisition bound.

Cross that representation boundary by grouping clauses of identical scope
from the actual source, intersecting their allowed rows, and enumerating
every local affine GF(2) equation constant on those rows. For 3-CNF, each
group has at most eight assignments and seven nonzero linear masks. Empty
relations yield 0=1 directly. Each inferred equation is valid for the
original source: for an explicit combined table with rowwise equation
sum_(x in M) a_x=b mod 2, multiply by arbitrary signed row weights, sum,
use normalization and overlap, and reduce modulo two. The same affine
equation holds for singleton marginals mod 2. A combined table is a
sound source-local intersection, not an oracle for global completion.

Perform Gaussian elimination with XOR provenance bitsets of source equation
indices. Every row is independently replayable; a row 0=1 is an exact
signed-integral obstruction. If hidden coordinates are ordered first,
echelon rows with kept pivots form a basis for the row-space intersection
with masks on kept coordinates: any nonzero combination involving a hidden
pivot has an earliest hidden pivot surviving. Every kept assignment satisfying
these retained equations extends through hidden pivots by reverse substitution;
free hidden bits may be set to zero. Thus this is the exact projection of
the affine relaxation, not necessarily the exact projection of the CNF.

For a nonempty local relation R, the equations constant on R define its
affine hull (annihilator of the span of differences from any fixed row).
The compiler compares its cardinality with |R| on that bounded local scope.
If equality holds for every group, the whole CNF is precisely the affine
system: projection is exact and Gaussian elimination decides it and
constructs a witness in polynomial time. If not, the affine solver can
refute but cannot certify satisfiability solely from its hull.

The n-input parity chain projects to one equation on the inputs. Opposite
parities with independently defined auxiliaries give an exact contradiction.
This bypasses the exponential guard family rather than enumerating it.
This is classical affine CSP elimination, used here as source-discovered
receiver projection and as an admission route into GB.

## AB.02 — Transfer new affine consequences into guarded acquisition

If the affine relaxation is consistent but not complete for the Boolean
source, reduce the acquired basis further. Check every new basis equation
against its actual source-equation provenance. Add its definitional XOR
encoding (a direct table/CNF for width <=3; a linear XOR chain for larger
width) to the source. This preserves models on original coordinates.
Then run GB.03 on the enriched source. The verifier reconstructs the same
checked affine enrichment before replaying its dual receipt chain; any SAT
assignment is restricted to the original coordinates and checked there.

A strict mixed separation: impose x XOR a XOR b=0 and a XOR b=0; impose
y=z=0 and x OR y OR z. The local affine system is consistent and yields
x=0 but does not capture the disjunction. The singleton LP on the original
clauses is feasible with x=1, a=b=1/2, y=z=0 (use a distribution supported
on a!=b for the first grouped XOR and a=b for the second). Neither of the
two standalone relaxations refutes the source. Affine cancellation acquires
x=0, and transferring its unit clause into the LP gives infeasibility
without any resolution/guard-search step. The executed regression checks
both failures and the mixed success at budget zero.

Lean local target: GuardedBoundary.weighted_local_transfer and
normalized_local_transfer establish the rowwise linear transfer for
arbitrary weights over a commutative semiring, including ZMod 2. The
Gaussian elimination implementation, global projection and CNF exactness
proofs above are not represented as kernel-checked global theorems.

## Reproduction, scope and next exact obligation

    python tests/verify_guarded_boundary.py
    python tests/verify_affine_boundary.py
    cd formal
    lake env lean ../research/graded_wave/GuardedBoundary.lean

The Python tests compare the complete decision and actual receipts with all
256 subsets of the two-variable unit/binary clause palette, check source
mismatch and corrupted certificates, signed digit edge cases, OR extension,
an incomplete budget, a width-four minimal parity guard, the exact 20-input
parity projection (one equation rather than 524288 guards), separate
opposite-parity chains, and the mixed affine/LP separation. The same Python
blob bytes passed local execution. The environment had no Lean executable
or network access for cloning the workbench, so kernel status remains
pending the integrated CI job. Do not promote the historical ledger.

References/precedents: Farkas duality and rational LP; resolution and
subsumption (https://logic.stanford.edu/intrologic/extras/resolution.html);
failed literal probing (Biere, Jarvisalo, Kiesl, SAT Handbook preprocessing
chapter); cutting planes simulate resolution (Cook, Coullard, Turan 1987;
https://eccc.weizmann.ac.il/report/2003/041/). Affine equation extraction and
Gaussian elimination for affine Boolean CSP are classical. No novelty over
all proof-complexity systems, and no general speedup over modern SAT solvers,
is claimed. Clay's official target remains
https://www.claymath.org/millennium/p-vs-np/.

The exact unresolved implication is a uniform polynomial bound on
acquisition across arbitrary 3-CNF, including the discovery of compact
non-affine composition coordinates that replace exponential families of
logical guards. A bound just on verifier cost, or on the number of affine
basis rows, does not establish that implication. The guarded register
and affine transfer are composable source-bound rules for the next
construction, not substitute problem statements.
