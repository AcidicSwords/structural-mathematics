# Independent review of the eight-layer DQI transfer

**Outcome:** the corrected rational transfer certificate passes the independent
algebraic review. The new construction is an exact normal form, not an
implemented or cheaper quantum circuit.

The reviewed producer receipt is **rational_transfer_v2.json**, SHA-256
bc458f0eaaaf3a69509ee4d31ab1d1485d067a41ed188e74421b8fd849df79f9.
The immutable native common-algebra source is pinned to
b720926e6bec665b5804a71d966e867b259893ad350baaaa68718a666a6fb3a1.
The producer script recorded in that receipt is
1171795b8f73a0c8350a85e4bd896fd13d6bea4f2975dbdf4f9e50fc66ee5cb9.

## Independent implementation

The reviewer imports no producer code. It implements binary polynomial
arithmetic and field polynomial operations itself, checks field irreducibility
by trial division, and reconstructs the complete symbolic transfer by
enumerating paths through the eight ordered shears. The producer instead
uses two forward symbolic matrix recurrences.

The review pins the actual source certificate, hashes both input byte streams
before parsing, verifies them again at completion, and refuses to overwrite an
existing receipt. It also checks that its own source is unchanged during the
run. Final evidence is **rational_review_final.json**. The earlier review
receipt and its matching earlier script are retained separately.

The following exact checks passed:

| Obligation | Independent evidence |
| --- | --- |
| GF(4096) coefficient field, modulus 0x185d | 126 monic trial divisors of degrees 1 through 6 rejected |
| Embedded coefficient field inside the 312-dimensional binary quotient | 144 basis products and rank 12 |
| Cyclic degree-26 representation over that field | All 312 binary basis directions independent; degree-26 relation vanishes |
| Thirteen fixed-ring components | All 4,096 possible roots of Q exhausted; exactly the recorded thirteen occur |
| Quadratic fibers | All thirteen quadratics have no field root, totaling 53,248 nonroot checks |
| Full ring decomposition | Product of the thirteen quadratics equals the actual degree-26 modulus |
| Involution | Exact T^4096=T^-1; fixed subalgebra has binary dimension 156, and its T fiber restores 312 |
| Native input maps | All 192 coefficient identities and all eight rank-24 coordinate maps verified |
| Denominators | Every q_i is a unit; the four nonconstant denominators are pairwise coprime |
| Complete ordered transfer | Independent path expansion matches every recorded symbolic numerator term |
| Coefficient dependencies | 36 coefficient slots and exact nonconstant function rank 32 over GF(4096) |
| Bilinear upper construction | 27 interpolation monomials and all 52 input tensor basis pairs checked |

The final numerator has T-degree bounds [[8,7],[9,8]] and monomial counts
[[985,408],[408,169]]. These T-degrees differ from the degree in the sixteen
layer-input coordinates.

## The exact rank-27 statement

For the actual cyclic algebra

\[
R=F[T]/p_F(T),\qquad F=\mathrm{GF}(4096),\quad \deg p_F=26,
\]

the map

\[
F^2\times R\longrightarrow R,\qquad ((a,b),v)\longmapsto(a+bT)v
\]

has F-bilinear rank exactly 27.

**Lower bound.** The slice (a,b)=(1,0) is the identity, so rank is at least
26. A hypothetical 26-term decomposition factors every slice as
U diag(l_1(a,b),...,l_26(a,b)) V, with fixed square matrices U,V.
The identity slice makes both U and V invertible. Every coefficient linear
form has a nonzero kernel vector in F^2; evaluating at that vector makes the
factorization singular. This contradicts invertibility of every nonzero
slice, since p_F has no F-linear factor.

**Upper bound.** The actual cyclic representation permits degree-at-most-25
representatives for v. Multiply by a+bT using 27 distinct field evaluation
points, interpolate the degree-at-most-26 product, and reduce modulo p_F.
All these linear maps are fixed. Applying any fixed unit q_i^-1 afterward
does not change the F-bilinear rank. The independent reviewer constructs and
checks that interpolation map.

The cyclic representation and sufficiently many field points are explicit
upper-bound hypotheses. No-eigenvalue alone is not the polynomial
representation used by this construction. The theorem is not a lower bound
of 27×42 binary Toffolis, and it is not an additive lower bound for a joint
implementation of all eight layers.

## Degree and reversibility

Each shear is invertible, with determinant one. Multiplying its
denominator-cleared matrix by the others in chronological order yields
det(N)=D^2 in the commutative polynomial ring; D is fixed and a unit in the
actual quotient. The normal form therefore preserves the full two-bank
transfer.

The all-alpha monomial in N_00 has coefficient one. After dividing by the
fixed unit D, this gives exact operator Boolean degree eight. Multiplying
the independent first-bank input by one more binary variable gives a
nonzero degree-nine full-map witness. Thus depth at least four follows in
a model with fan-in-two Boolean multiplication and free linear operations.
This is not a general quantum depth or T-depth theorem, nor a lower bound
restricted to the earlier decoder's reached locus.

## Two review findings corrected in the producer

1. **The original numeric order breaker was a toy example.** Setting both
   denominators to one was not a permitted change to the actual first native
   pair. The corrected witness fixes alpha_0=alpha_1=1 and beta_0=beta_1=0.
   The two orders send (1,0) to (1+q_1^-1,1) and (1,1), respectively.
   Their difference is nonzero because q_1 is a unit. The reviewer checks
   the recorded inverse and both output vectors exactly.

2. **The common-frame result needs its endpoint encoding.** The earlier
   source extractor calculates the final native CNOT frame but does not
   serialize it in its algebra certificate. The corrected producer explicitly
   states that a physical emitter must re-extract and include that frame.
   The new algebra receipt by itself is therefore not an emitted replacement
   for the literal native source.

The review also preserves the 136-field-product estimate's conditional scope:
it assumes the numerator coefficients already exist and provides separate
outputs. It excludes producing those coefficients, reversible scheduling,
cleanup, endpoint frames, and peak width.

## Verification limits and rejected mutations

This audit is exact within its finite algebraic carrier and its pinned
source certificate. It does not reprocess the original large native source
window, certify the predecessor source-extraction code in Lean, or run the
whole organizer benchmark. Its source-to-physical interpretation retains
those earlier explicit dependencies.

The accompanying rejection receipt records refusal of a wrong quadratic
root, a nonunit denominator, a modified ordered-transfer coefficient, a
false native order difference, changed source bytes, and overwriting an
existing review receipt. These are integrity checks, not a substitute for
the written universal implications above.

