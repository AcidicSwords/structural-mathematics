# Pull the numerator out of the shared six-factor receiver

This is an exact refinement of the half-factor identity for the recorded
native DQI scan mask. It identifies the remaining nonlinear work more
precisely. It does not supply a circuit producing the new receiver, a complete
replacement, or a charged-cost gain.

Use the same organizer field F=GF(4096), modulus 0x1053, and put

\[
a(t)=\sum_{k=0}^{34}a_k t^k,\quad
b(0)=1,\quad c(t)=b(t)^{63},\quad M_{4095}=0.
\]

All coefficients M_i outside 0 through 4094 are zero. From
a/b=a c c^64 modulo t^4096, interchange the finite coefficient sums to obtain

\[
\boxed{\quad
\phi_M=\operatorname{Tr}\sum_{k=0}^{34}a_k W_k(c),
\qquad
W_k(c)=\sum_{j=0}^{63}c_j^{64}
\sum_{\substack{\ell\ge0\\k+\ell+64j\le4094}}
M_{k+\ell+64j}c_\ell .
\quad}
\]

Thus ac need not be materialized. The receiver consists of 35 field words
depending only on the locator and the fixed classical mask. Both occurrences
of c are the same function of that locator; they are not independent sources.

An equivalent formula, useful for an independent reference, is

\[
W_k=\sum_{m=0}^{4094-k} M_{k+m}[t^m](1/b).
\]

The receiver has Boolean degree at most eleven in the locator bits. A term
using all twelve nonconstant denominator Frobenius factors has polynomial
t-degree at least 1+2+...+2048=4095 and cannot reach any coefficient used here.
Multiplication by a adds at most one more Boolean degree.

There is also an exact smaller boundary:

\[
\boxed{\quad c\bmod t^{64}=b^{-1}\bmod t^{64}.\quad}
\]

Indeed b^64=1 modulo t^64 in characteristic two, so b^63 is its inverse.
This identity preserves the same b, without a separate inverse assumption.

## The terminal observation is Clifford if the receiver is available

Let B_ij=Tr(e_i e_j) in the organizer binary field basis. Then

\[
\operatorname{Tr}(aW)=
\sum_{i,j}a_i B_{ij}W_j\pmod2.
\]

The trace Gram matrix B is fixed and nonsingular. If all a and W words
already coexist in disjoint coherent registers under a valid encoding, a
CNOT change of basis W->BW, twelve pairwise CZ gates per word, and the inverse
basis change implement the phase and restore every input value.

The explicitly checked construction for all 35 words uses:

| Resource | Count |
| --- | ---: |
| CZ | 420 |
| CNOT, including the return basis change | 2,030 |
| CCX, CCZ, T, measurements, or additional helpers | 0 |

This is not a Clifford-gate optimum. The displayed Gram matrix has 23 ones,
so its direct untransformed realization also gives 805 CZ and zero CNOT.
Both descriptions have zero paid nonlinear gates in the relevant model.

**The missing construction is W, not the final scalar readout.** Producing
or retaining these words, making them coexist with a, preserving the lost
information if the locator is re-encoded, returning all required registers,
and the complete circuit's peak width remain obligations. In particular,
nothing here licenses overwriting D by W(D) without proving an appropriate
reversible encoding.

The raw mask's rank-64 cuts therefore do not supply a paid-phase-gate lower
bound. They constrain only their stated separated coefficient representation.

## Executed checks and existing implementation

receiver_pullback.py imports no project arithmetic code. It independently
constructs the organizer field, pins the mask, native coefficient binding,
and 1,536-shot capture, and refuses to overwrite a receipt. The same nineteen
cases used in the half-factor probe gave:

- 665 exact receiver-word comparisons with the independently computed
  inverse-series adjoint.
- 1,216 exact low-inverse coefficient comparisons.
- Equality of the complete field-valued scalar before taking trace.
- Agreement with all eight retained native scan phases.
- Correct trace-dual coordinate mapping and restoration on all 4,096
  one-word field values.
- Correct terminal phase on all 144 bilinear basis pairs.

The universal identities are the finite-sum manipulation and characteristic-two
proofs above. The finite cases check the implementation and coefficient order.

This terminal-readout principle already appears in
observer_compilation/dqi/cartier.py: parity_phase implements fixed quadratic
readings with Z/CZ and CNOTs; adjoint_linear_forms pulls a receiver backward;
squared_form_phase emits its resulting quadratic phases without constructing
a field-product register. The present refinement gives the corresponding
35-word receiver for the recorded full mask in the correlated six-factor
representation. It does not claim the observation-first principle is new.

