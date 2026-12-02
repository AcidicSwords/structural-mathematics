# Why 35 and 12 admit an exact shared coordinate system

The arithmetic relationship is structural in this problem:

\[
35=5\cdot7,\qquad 35\mid(2^{12}-1),\qquad
\operatorname{ord}_5(2)=4,\quad \operatorname{ord}_7(2)=3,
\quad\operatorname{ord}_{35}(2)=12.
\]

Therefore GF(4096), the actual organizer field, is the **smallest binary
extension field containing a primitive 35th root of unity**. Its fifth roots
lie in GF(16), and its seventh roots lie in GF(8). These subfields have coprime
degrees four and three and generate GF(4096). This is a consequence-bearing
link between the numbers; the separate identity `(5+7)/2=6` is not needed to
justify it.

This note supplies a physical CNOT coordinate transform and the exact
locator-dependent feedback that survives in those coordinates. It does not
supply a cheaper complete decoder or a new finite-field FFT theorem.

## 1. The transform and its inverse

Put \(F=\mathrm{GF}(4096)\) with polynomial modulus `0x1053`,
\(\alpha=2\), \(\zeta=\alpha^{117}=2739\), and
\(\lambda_k=\zeta^k\), for \(0\le k<35\). For a polynomial
\(v(X)=\sum_{j=0}^{34}v_jX^j\), define

\[
(\mathcal Fv)_k=v(\lambda_k).
\]

The inverse is

\[
v_j=\sum_{k=0}^{34}\lambda_k^{-j}(\mathcal Fv)_k.
\]

The usual inverse normalization is one: the field element `35*1` equals one
in characteristic two. Distinct roots make the transform invertible. Both
directions are fixed binary-linear operations on the existing 420 bits.

Use the two different Good–Thomas index maps

\[
j=7j_1+5j_2\pmod{35},\qquad
k=21k_1+15k_2\pmod{35}.
\]

Then \(jk=7j_1k_1+5j_2k_2\pmod{35}\). Seven length-five transforms with
root \(\zeta^7\) and five length-seven transforms with root \(\zeta^5\),
together with the input and output permutations, implement the exact
35-point transform. The two axes require no twiddle multiplications. This
is the established prime-factor FFT construction, applied in the actual
finite field. [FLINT's Good–Thomas statement](https://flintlib.org/doc/algorithms/fft/dft-algorithms.html)
gives the general formula over rings.

`field35.py` synthesizes each small transform by binary Gaussian elimination,
including physical swaps for both permutations. The emitted `field35.kmx`
uses **25,487 CNOTs, 420 existing qubits, zero additional qubits, zero
Toffolis, and zero measurements**. It does not need a separate 420-bit output
bank. The inverse is the same gate list in reverse order. These are literal
gate counts, not a claim that Clifford gates have no physical cost or that
this is an optimal CNOT circuit.

## 2. An arbitrary locator becomes diagonal plus one shared feedback

Let

\[
D(X)=X^{35}+\sum_{i=0}^{34}d_iX^i
\]

be any monic locator. No nonzero-constant, squarefree, or split-root premise
is needed in this section. Let \(C_Dv=Xv\bmod D\), and let \(S\) be the
cyclic shift, corresponding to multiplication modulo \(X^{35}+1\). Then

\[
C_D=S+(d+e_0)e_{34}^{T}.
\]

Only the wraparound column changes. In Fourier coordinates
\(z=\mathcal Fv\), the **same scalar**

\[
\tau=\sum_{j=0}^{34}\lambda_jz_j=v_{34}
\]

feeds every coordinate:

\[
\boxed{\quad
z'_k=\lambda_kz_k+D(\lambda_k)\tau.
\quad}
\]

Proof: \(\mathcal F S\mathcal F^{-1}\) is diagonal with entries
\(\lambda_k\); evaluation of \(d+e_0\) at \(\lambda_k\) is
\(D(\lambda_k)\), since \(\lambda_k^{35}=1\). The inverse-transform formula
gives \(v_{34}=\sum_k\lambda_kz_k\), because \(-34=1\pmod{35}\).

This is a fixed frame for every locator, not a quantum-input-dependent
diagonalization. The vector \((D(\lambda_k))_k\) is a fixed invertible affine
encoding of the 35 variable locator coefficients; the monic coefficient is
known. Thus that vector can also replace its original register without adding
a bank. The products \(D(\lambda_k)\tau\), and the coherent schedule that
updates or restores their operands, remain nonlinear work.

The rank-one structure cannot be replaced by independently chosen scalars
at each coordinate. It comes from one shared return value \(\tau\). This is
the same shared-witness discipline used in the repository's return-operator
work, instantiated here over a finite field with exact input and output maps.
No valued-field theorem is imported into this finite-field claim.

Diagonal-plus-rank-one companion representations are established mathematics;
see Dario Bini's [Matrix structures and applications](https://www.numdam.org/item/10.5802/ccirm.20.pdf),
section on polynomial root finding. The contribution here is the explicit
organizer-field frame, emitted reversible coordinate circuit, and source-bound
checks connecting it to the current degree-35 interface.

## 3. Pull the high-degree observation through the representation

For any classical polynomial \(M\) and numerator \(N\) of degree below 35,

\[
[X^{34}](M(X)N(X)\bmod D(X))
=e_{34}^{T}M(C_D)N
=\sum_k\lambda_k\bigl(M(\widehat C_D)\mathcal FN\bigr)_k,
\]

where \(\widehat C_D=\mathcal FC_D\mathcal F^{-1}\). Taking the absolute
field trace supplies the residue phase under the existing source contract in
`../../dqi_research/RESIDUE_OBSERVER.md`.

The left expression need not be expanded into a Boolean polynomial of high
degree. The right expression retains a 35-word vector, a fixed diagonal map,
one shared feedback, and the original classical mask. An addition-chain or
Horner implementation can use this representation. Its actual work must be
priced; the identity alone does not make the mask application cheap.

The current executable tests 41-step polynomial observations on 22 cases,
including eight actual captured numerator/locator pairs. Its independent
coefficient recurrence and spectral recurrence agree in all 31,570 checked
field coordinates and in every terminal observation. The universal result is
the displayed conjugacy and polynomial substitution, not the finite sample.

## 4. The exact boundary and a physical breaker

Dropping the feedback would replace \(D\) by \(X^{35}+1\). This changes a
legal physical example: take roots \(2\mu_{35}\) and
\(D=X^{35}+\alpha^{35}\). They are 35 distinct, nonzero points in the
organizer field. Multiplying \(X^{34}\) by \(X\) gives the constant
\(\alpha^{35}\), whereas cyclic multiplication gives one. The receipt
contains all 35 roots and checks every root exactly. Thus even the promised
split, squarefree error-locator class does not justify deleting the feedback.

There is an exact subclass where it disappears: \(D=X^{35}+1\). More
generally, when error support is a known coset \(a\mu_{35}\), its locations
are already fixed and the syndrome-to-amplitude transform is linear. For
\(j=0,\ldots,34\), put \(w_j=e_j a\zeta^j\). The first 35 syndromes obey

\[
a^{-i}s_i=\sum_j w_j\zeta^{ij},\qquad i=0,\ldots,34.
\]

An inverse DFT recovers \(w\), fixed scaling recovers \(e\), and a fixed
mask phase is a binary linear character. Such a promised-support phase
therefore has a Clifford realization with no nonlinear decoding. Detecting
this subclass on an arbitrary quantum input, managing the complement, and
whether it occurs frequently enough are separate costs; no distributional
speedup is claimed.

## 5. Executed evidence and reproduction

`field35.json` binds the producer, circuit, native numerator frame, mask
archive and capture. The fixed transform is checked on all 420 binary basis
vectors against an independently implemented logarithm-table DFT, and the
inverse on all 420 basis vectors. A removed-gate corruption is rejected. Since
the circuits are binary-linear, these basis checks prove their equality on
all \(2^{420}\) assignments. The feedback identity is polynomial algebra;
the sampled cases also include a zero-constant locator, which makes the
companion singular but does not invalidate the coordinate transform.

The separately implemented `field35_review.py` reads the emitted KMX directly
and binds its findings in `field35_review.json`. It uses carryless convolution
followed by polynomial long reduction, checks every forward and inverse basis
image, checks all 1,225 Good–Thomas index identities, and verifies the companion
identity on 1,260 affine-bilinear field basis cases. The retained review also
runs the emitted circuit in the native Kickmix runtime on all 420 basis inputs
plus 28 zero inputs and verifies their exact return through the reversed gate
list. This validates the physical coordinate-transform artifact; it is not an
official competition-score replay.

From the repository root:

```sh
python competitions/google-verifiable-quantum-circuit-compilation/gemini_boundary_audit/spectral/field35.py \
  --competition competitions/google-verifiable-quantum-circuit-compilation \
  --capture /path/to/organizer_early.bin \
  --receipt /tmp/new-field35.json --circuit /tmp/new-field35.kmx
```

Omit both source arguments for the self-contained algebra and CNOT checks.
No core Lean theorem or historical circuit has changed. A complete cheaper
phase compiler remains open; this certificate identifies a lawful frame and
the precise feedback that any further elimination must preserve.
