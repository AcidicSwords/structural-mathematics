# Transfer the earlier mathematics through the actual quantum contract

Research continuation, 2 December 2026. This note records a source audit,
elementary exact derivations, and executable finite-field checks. It does not
claim a new accepted submission, a quantum speedup, a completed Lean proof,
or a new general circuit lower bound.

## 1. What the earlier results actually establish

The recovered **Degree_six_circuit_proof.txt**, SHA-256
6f3d299ed2308ba838aa0a601878bedc77d4cd4d5b4964e69939b41b917ce5c2,
contains the written corollary

\[
\Psi_n=\sum_{i,j,k}a_i b_j c_k d_i e_j f_k,
\qquad \operatorname{size}(\Psi_n)
=O_{F,\epsilon}(n^{121/48+\epsilon}).
\]

Its carrier is the **free associative algebra** over a field. Its resources
are addition and ordered multiplication gates, with reusable intermediate
expressions. The same repeated indices occur in positions 1/4, 2/5, and 3/6.
The degree is the length of a word in the input symbols. The derivation uses
a rectangular quartic crossing construction plus ordered pair substitution
and reversal. It improves an inherited exponent 8/3, as well as cubic direct
enumeration. These are polynomial exponent improvements in the stated size
parameter, not an exponential asymptotic improvement.

The proof's most transferable feature is the representation separation:
the coefficient flattening across positions 123 versus 456 is the identity
matrix of size n^3, but a general arithmetic circuit is not confined to a
sum of products across that one cut. Shared work across other cuts can beat
the n^3 rank count without contradicting it. A rank obstruction therefore
has to name the representation it constrains.

The earlier **Research_frontier_report.txt**, SHA-256
757666eb65ed7813ba3119ee1416b9e44a74111ceadae590753fdb1bea4bdf61,
also contains a source-bound fixed-precision witness construction. After
acquisition, it uses O(log q) modular powering to return a compact violating
word and an exact visible valuation at repetition count q. It does not print
the expanded word or its enormous rational value. Its gain is enabled by
that protected-output contract. The compact exponent is not an implementation
of q physical quantum gates.

The NetworkX contribution is independently different. The actual identity
in applications/networkx_laplacian/README.md and the checked
Applications.LaplacianEnergy.energy_drop declaration cancels terms unchanged
by the specified matrix deletion. It reduces the post-construction energy
stage from O(k n^2) to O(n + nnz(L)); k=n gives cubic versus sparse-linear
work. The retained NetScience API medians are 11.778 seconds and 6.168
milliseconds, or 1,909.39×. The whole fresh benchmark process was 25.68×
faster. This is a major measured optimization of a particular implementation,
with exact real-arithmetic semantics and separately measured floating
differences. It is not a general exponential theorem and not the invention
of the established local Laplacian-centrality formula.

### Sources checked during this continuation

The recovered degree-six document was not in the inspected current checkout
or the tracked origin/main file tree. Its attachment is therefore retained
as a separate source, not silently treated as integrated repository code.
Its cited primary upstream pages were opened during this continuation:

- [Khoruzhii, Crossing Decomposition for Subquadratic Noncommutative Circuits](https://lemmata.iol.berlin/crossing-decomposition):
  Eq. (8) states the unequal-alphabet quartic construction, including the
  cost of the linear maps; the page identifies ABCABC as the degree-six
  continuation. The displayed checked statements cover quartic and
  degree-five results. This is not an independent rebuild of the external
  formal development.
- [Amanov, van den Berg and Zuiddam, Multiplying matrices via polynomials](https://arxiv.org/abs/2610.30054):
  the abstract states the arbitrary-field rectangular upper bound used by
  the recovered derivation.

The numerical exponent follows exactly from
Q(5/4,3/4,5/4)=121/48. No new priority or practical circuit-generator claim
is inferred from the availability of those sources.

## 2. Two exact tests prevent an invalid degree-six transfer

### 2.1 Scalar finite-field specialization already has a stronger formula

If the six families take values in a commutative algebra, then

\[
\Psi_n=
\left(\sum_i a_i d_i\right)
\left(\sum_j b_j e_j\right)
\left(\sum_k c_k f_k\right).
\]

This follows by distributivity and commutation, retaining all three shared
indices. It requires O(n) arithmetic operations. Consequently, substituting
the scalar GF(4096) values used in DQI into the noncommutative theorem does
not itself supply a useful 121/48 construction: the scalar specialization
already admits a much cheaper expression. The relevant difficulty is the
actual coefficient tensor and its input-dependent correlations, not the
word length six alone.

### 2.2 Sums of quantum operators are not ordinary quantum gates

Substituting quantum operators preserves the formal algebraic identity, but
changes the implementation question. Matrix multiplication corresponds to
composition; an addition node produces a sum of matrices, generally not a
unitary. For example, I+Z is singular and cannot be applied as a deterministic
unitary on an unknown qubit. An implementation of a sum needs its own
construction, success/amplitude contract, ancillas, and accounting. Merely
counting an arithmetic addition as one physical gate is invalid.

A lawful bridge can instead start with an exact Boolean or finite-field
function, realize its additions and products reversibly, and prove the
required phase/value map and cleanup. That bridge is precisely the missing
resource theorem when invoking arithmetic-circuit results for this contest.
It can be worthwhile, but its finite constants and workspace matter here.

## 3. What contextual degree and prime compression can transfer

docs/DEFINITIONS.md, ContextualDegree.lean, and the underlying
ContextualInteraction.lean distinguish a different meaning of degree.
For a fixed matrix realization, fixed permitted substitutions, and fixed
observation, the order-k mixed differences generate an ideal g_k Z.
Degree at most six modulo m requires m dividing g_7; exact degree six
additionally requires a surviving order-six observation. Over the integers
the corresponding conditions are g_7=0 and g_6 nonzero.

When the hypotheses hold on an m-position substitution cube, all 2^m
observations can be reconstructed from subsets of size at most six. That is
an exponential-to-polynomial reduction in the number of independent switch
positions for fixed degree. It is not obtained just by seeing a syntactic
degree-six monomial somewhere in a circuit. Actual changes, their ordered
contexts, and the protected output must satisfy the annihilation condition.

The DQI full-mask extension instead has Boolean degree twelve in the bits
of the 35-coefficient locator and 35-coefficient numerator: 840 binary
coordinates before contextual restrictions. Degree twelve does not mean a
function of only twelve bits. Even a low-degree expansion in hundreds of
variables can have many terms. The existing twelfth-derivative witness is
for the extension to all monic locators; it does not prove the degree of
every extension on the physically reached code.

For FI.05 and OC.02–03, the primitive equality concerns sets of attainable
shared-probe outputs, XS=XT. The quantifier is crucial: for each probe X a
different representative B_X may supply the matching output. A fixed quantum
replacement needs one implementable transition agreeing on every allowed
coherent input, including entanglement with a reference and all relevant
branch phases. The statement

\[
\forall X\;\exists B_X\quad XA=XB_X
\]

does not imply

\[
\exists B\;\forall X\quad XA=XB.
\]

The context-budget proof in the recovered report makes another obstruction
explicit: for C(A)=A tensor B with rank(B)=q, the least universal input
probe budget for output budget k is min(kq,a,b). A coherent auxiliary can
therefore expose distinctions hidden by a one-probe source replacement.
Likewise, repeating the same A requires its diagonal tensor-power source;
replacing each occurrence independently changes the question.

The all-prime result and the fixed-prime result also have distinct scopes.
For a full a-by-b matrix lattice at a fixed finite residue field, OC.02's
minimum is k max(a,b). For one integral family working at every prime,
OC.07 supplies the lower bound k(a+b-k), with matching a+b-1 attainment
proved in the rank-one case. The quantum field in this investigation has
characteristic two. Its exact source should use that characteristic rather
than pay for an unrequested all-prime guarantee, while still retaining the
shared-source and coherent-context obligations.

## 4. A lawful six-plus-six factorization of the actual DQI receiver

This continuation does produce a direct algebraic bridge using the actual
native mask. Let F=GF(4096), in the organizer basis with modulus 0x1053.
For the monic degree-35 locator D and numerator N of degree at most 34, put

\[
a(t)=t^{34}N(t^{-1}),\qquad b(t)=t^{35}D(t^{-1}).
\]

Thus b(0)=1. The Laurent moments are the coefficients of a/b. Let M_k be
the source-bound native mask coefficients for 0<=k<=4094, and set M_4095=0.
The native scan observation is

\[
\phi_M(D,N)=\operatorname{Tr}_{F/\mathbf F_2}
\sum_{k=0}^{4094}M_k[t^k]\frac{a(t)}{b(t)}.
\]

This is the earlier source-bound scan receiver, including its P30 factor.
It does not assert that this is the whole decoder's original input mask or
that the surrounding gauge repairs disappear.

### Proposition: reuse one six-factor object

Work in R=F[t]/(t^4096), and define c=b^63. Then

\[
\boxed{\quad a/b=a\,c\,c^{64}\quad\text{in }R.\quad}
\]

**Proof.** In characteristic two,

\[
b^{4096}=\sum_j b_j^{4096}t^{4096j}=1\quad\text{in }R,
\]

because b_0=1 and every positive-degree term vanishes. Therefore b is a
unit with inverse b^4095. Since 4095=63+64·63, b^4095=c c^64. Multiplying
by a proves the identity. No squarefree, root-separation, residue, or
invertibility premise beyond b_0=1 is used.

Moreover,

\[
c=b\,b^2\,b^4\,b^8\,b^{16}\,b^{32}
\]

is a polynomial of Boolean degree at most six in the locator coordinates.
The Frobenius map c->c^64 is binary-linear on coefficients and multiplies
polynomial exponents by 64. **Both factors come from the same c.** Treating
them as independently chosen representatives would discard precisely the
correlation the identity exploits.

At the actual dimensions, deg(c)<=2205 and deg(ac)<=2239. Only c_0 through
c_63 can contribute from c^64 modulo t^4096. The scalar can consequently be
written without expanding the full degree-twelve phase as

\[
\phi_M=
\operatorname{Tr}\sum_{j=0}^{63}c_j^{64}
\sum_{i=0}^{\min(2239,4094-64j)}M_{i+64j}(ac)_i.
\]

This is a precise pair of correlated polynomial interfaces and a classical
linear receiver. It is a different representation of the exact same
observation, rather than a new heuristic phase target.

The apparent degree thirteen from a times twelve denominator factors is
absent in the needed coefficients. Selecting a nonconstant contribution
from every denominator Frobenius factor requires t-degree at least
1+2+...+2048=4095. The mask ends at 4094. Every contributing term therefore
contains at most eleven denominator factors and one numerator factor,
giving degree at most twelve, in agreement with the previous derivation.

### What was executed

mask_half_split.py refuses changes to the pinned mask archive, numerator
binding, field implementation, Cartier module, or field-tensor source. It
also refuses a capture different from the recorded 1,536-shot source.
The receipt records the exact hashes. For eight retained native inputs,
eight arbitrary monic inputs, and three degenerate cases, the new expression
agreed with an independent coefficient recurrence on all 4,096 coefficients:
77,824 exact finite-field comparisons. All eight native scan signs matched
their separately retained source signs. These are finite implementation
regressions; the universal assertion is the elementary ring proof above.

## 5. An exhaustive test of one family of axis changes

The raw coefficient tensor has twelve binary index positions. For a balanced
partition L/R of those positions into six each, reshape the coefficients into

\[
H_{u,v}=M_{\operatorname{embed}_L(u)+\operatorname{embed}_R(v)},
\qquad 0<=u,v<64.
\]

Permuting bits within a side only permutes rows or columns. Exchanging sides
transposes the matrix. There are therefore binomial(12,6)/2=462 unordered
balanced choices. Exact elimination over the actual GF(4096) gives:

| Tested coefficient-index representation | Result |
| --- | --- |
| All 462 balanced six/six partitions | Rank 64 in every case |
| Consecutive bit cuts of sizes 1 through 11 | 2,4,8,16,32,64,32,16,8,4,2 |
| Consecutive six/six cut determinant | 1016 = 0x3f8, nonzero |

The receipt includes every balanced partition and determinant, and an exact
inverse certificate for a full-rank witness. The implementation verifies the
inverse by matrix multiplication in the organizer field.

This proves that the **raw mask coefficient tensor** has no rank reduction
below 64 from choosing another balanced partition of those twelve exponent
bits. Equivalently, each such cut needs at least 64 products in an exact
sum-of-separated-field-functions representation of that raw tensor.

It does not bound a complete circuit. It does not test general invertible
affine transforms of the index bits, nonlinear reparameterizations, allowed
syndrome-gauge changes, or restriction/pullback to the correlated locator
source. It also does not bound algorithms which share work across cuts.
The degree-six crossing result is a direct reason to preserve that last
distinction: a high cut rank can coexist with a smaller unrestricted circuit.

## 6. Cost of a concrete uncompetitive construction

The half-factor identity is constructive, but does not make c free. One
ordinary construction is

\[
b^3=b b^2,\quad b^7=b^3 b^4,\quad b^{63}=b^7(b^7)^8.
\]

Using distinct-point interpolation for each polynomial product needs at most
106, 246, and 2,206 field products, respectively: 2,558 in total. The largest
number is below the field size, so these evaluation sets exist. The retained
42-product binary tensor for generic GF(4096) multiplication yields a loose
arithmetic template of 107,436 binary products just for c. This excludes ac,
the receiver, reversible workspace, and cleanup. Constants and shared-factor
structure could reduce that count; it is an upper bound for one explicit
strategy, not a lower bound for all strategies or a measured quantum price.

The previous native forward conversion plus scan has 84,647 static charged
gates before its return. Therefore this unoptimized materialization strategy
does not establish a useful improvement. It would be incorrect to report a
gain merely because the expression contains two degree-six objects.

The narrower useful target is now explicit: compile the terminal contraction
above through the correlated image c=b^63, preserving only the needed
linear forms and their coherent phase, without first constructing all 2,206
coefficients. Retaining a suitable form from the actual preceding trajectory
could change the acquisition cost. A proposed construction must include
that retained form's creation, later phase repair, endpoint restoration,
and the complete circuit's peak width. The source-bound low-rank tests here
rule out a family of simple receiver factorizations while leaving exactly
these shared-source and changed-trajectory possibilities open.

## Reproduce

From a checkout with the pinned competition sources and the recovered native
capture, run:

~~~sh
python mask_half_split.py --repo /path/to/structural-mathematics \
  --capture /path/to/organizer_early.bin --output mask_half_split.json
~~~

No original source, retained portfolio, or historical evidence is modified.
The result is an exact algebraic continuation with a bounded representation
search, not an improved submission.

