# Forney inversion through the even and odd coefficient spaces

## Result and scope

The Gemini attachment contains a valid representation change: a derivative
inverse for a degree-35 locator over the organizer's field can be reconstructed
from a Bezout identity between two polynomials of degree at most17. This note
proves the reconstruction, supplies an independent exact reference, and records
the remaining compilation obligations. It does not report a new quantum
decoder, a Lean proof, a novelty claim, or a measured competition gain.

The algebraic input is a nonconstant separable polynomial
`sigma(z)` over a field of characteristic two. The concrete field here is
`GF(2)[X]/(X^12+X^6+X^4+X+1)`, encoded with modulus `0x1053`.
Polynomial lists are in ascending coefficient order throughout.

The consumer is a decoder that already constructs the locator and requires
`sigma'(z)^(-1) mod sigma(z)`, or its evaluations at locator roots. This is a
different intermediate from the direct receiver construction in
`../../trajectory_compilation/continuation/RECEIVER_PULLBACK.md`; replacing
one with the other requires an explicit source and observation map. In
particular, this identity does not make the current locator-dependent receiver
free to construct.

## Exact theorem

Write the coefficient split as

\[
\sigma(z)=E(z^2)+zO(z^2).
\]

This notation substitutes the indeterminate; it does **not** square the
coefficients. Then

\[
\sigma'(z)=O(z^2).
\]

Suppose `u(y) E(y)+v(y) O(y)=1`, and define

\[
D(z)=z u(z^2)+v(z^2).
\]

The following is an exact polynomial identity, stronger than equality at
sampled roots:

\[
\boxed{D(z)\sigma'(z)+u(z^2)\sigma(z)=1.}
\]

**Proof.** Substitute the definitions. The two terms containing
`z u(z^2) O(z^2)` cancel in characteristic two. The remaining expression is
`u(z^2) E(z^2)+v(z^2) O(z^2)=1`. Hence `D sigma'=1 mod sigma`.

The requisite Bezout identity exists exactly when `gcd(E,O)=1`. If a
nonconstant polynomial `g` divides both halves, then `g(z^2)` divides both
`sigma` and `sigma'`, precluding an inverse. Conversely, the displayed
identity supplies an inverse whenever the halves are coprime. Thus

\[
\gcd(E,O)=1\quad\Longleftrightarrow\quad\gcd(\sigma,\sigma')=1.
\]

Over the finite field used here this is equivalent to squarefreeness. Over an
imperfect field, retain the explicit separability condition
`gcd(sigma,sigma')=1` instead of silently identifying it with factorization
without repeated irreducible factors.

For `deg(sigma)=35`, both halves have degree at most17 and `deg(O)=17`.
If `E` is nonconstant, bounded Bezout coefficients satisfy `deg(u)<17` and
`deg(v)<deg(E)<=17`, hence `deg(D)<=33`. If `E` is a nonzero constant,
choose `u=E^(-1),v=0`, giving `deg(D)=1`; `E=0` is incompatible with
separability at degree35. Thus **every** admissible degree-35 locator has a
derivative inverse of degree at most33. Its nominal degree34 coefficient is
identically zero: the full inverse requires at most34 field coefficients,
not35. Removing that coefficient removes one12-bit word from this particular
materialized value. Peak live qubits of a whole decoder still depend on the
schedule.

More generally, for `n=deg(sigma)>=2`, `deg(D)<=n-2`. For odd `n=2m+1`,
`deg(E)<=m,deg(O)=m` gives the same bounds as above. For even `n=2m`,
`deg(E)=m,deg(O)<=m-1`; bounded Bezout coefficients give
`deg(z u(z^2))<=2m-3` and `deg(v(z^2))<=2m-2`. If `O` is a nonzero
constant, take `u=0,v=O^(-1)`; zero-half cases at `n>=2` cannot be separable.
The degree-one case has a constant inverse and is handled separately.

These coefficient bounds also yield
`D'(z)=u(z^2)` and `(sigma(z) D(z))'=1`.
Splitting and interleaving coefficients use wiring, with no further polynomial
multiplication or reduction. The checker enforces the stronger degree bound
on every accepted case.

This is a true reduction of the degree of the *inversion problem*. It does not
by itself establish the gate count of a reversible implementation of that
problem. Constant factors, live registers, quotient decisions, normalization,
and return to the input state remain material.

## Orientation and the actual Forney observation

For distinct nonzero error locations `a_j` and nonzero values `e_j`, use

\[
\sigma(z)=\prod_j(1+a_jz),\qquad
S_k=\sum_j e_j a_j^{k+1},\quad 0\leq k<70.
\]

Let `S(z)=sum_(k=0)^69 S_k z^k` and
`Omega(z)=(sigma(z) S(z)) mod z^70`. For at most35 errors,
`deg(Omega)<w`. At each locator root `z=a_j^(-1)`,

\[
e_j=\Omega(a_j^{-1})D(a_j^{-1}).
\]

Indeed, the formal generating series is
`S(z)=sum_j e_j a_j/(1+a_j z)` up to the supplied truncation.
At the selected root only the selected term survives after multiplication by
`sigma`; the remaining product is precisely the same product in `sigma'`,
multiplied by `e_j`. This fixes the sometimes ambiguous exponent offset in
Forney formulas.

The weight-zero input has `sigma=1`, all syndromes zero, and phase zero. No
derivative inverse is requested in this case. The inverse routine deliberately
rejects constants and the zero polynomial; the complete phase reference treats
weight zero explicitly. Repeated roots are rejected rather than assigned a
spurious inverse.

## Independent execution

Run from the repository root:

```bash
python competitions/google-verifiable-quantum-circuit-compilation/gemini_boundary_audit/dqi/half_degree_forney.py --output /tmp/half_degree_forney_replay.json
```

The reference imports neither Gemini code nor the native decoder. Its field
arithmetic is carryless polynomial multiplication with reduction by `0x1053`,
not the attachment's exponent/log-table implementation. The receipt binds to
the verifier's exact SHA-256. It checks:

- All4095 nonzero field inverses.
- Three independently generated RS instances at every weight1 through35,
  plus the separate weight-zero phase case.
- Every coefficient of the displayed Bezout certificate and modular inverse.
- Agreement with a direct full-degree Euclidean inverse.
- Every recovered error value,1890 symbols in total, against the generated
  values using the actual zero-based syndrome convention.
- Five sparse and boundary polynomials, including a zero constant term.
- All510 monic binary-coefficient polynomials of degrees1 through8, comparing
  acceptance with a direct `gcd(sigma,sigma')` computation.
- Explicit rejection of a repeated-root polynomial.

For the same deterministic inputs it records the executed reference field
operations and every data-dependent long-division degree path. Products with
zero coefficients are charged, and products used to exponentiate field
inverses are included in the multiplication count. The separate inverse count
is diagnostic and must not be charged a second time. These are classical
arithmetic counts with branches exposed; they are neither fixed quantum gate
counts nor host instruction counts. No conversion such as `42*mults+66*invs`
is licensed by this receipt.

## Frobenius boundary and its lawful crossing

For a **fixed** finite-field representation, both coefficient squaring
`a -> a^2` and coefficient square root `a -> a^2048` are invertible binary
linear maps. Likewise the unreduced polynomial map `P(z) -> P(z)^64` is
binary linear on coefficients with exponent positions spread out. None of
these facts makes reduction modulo a quantum-dependent locator a fixed
linear map.

The checker retains an exact counterexample on admissible split locators

\[
\chi_A=(z+1)(z+2),\qquad\chi_B=(z+1)(z+3).
\]

For inputs `(0,chi_A),(z,chi_A),(0,chi_B),(z,chi_B)`, the joint coefficient
bit strings form an affine parallelogram. The four outputs of
`P^2 mod chi` have nonzero XOR, and the same holds for `P^64 mod chi`.
A fixed CNOT/X transformation has zero XOR on every affine parallelogram.
Thus the joint map cannot be implemented as that fixed linear transformation.
This rules out the specific claimed free reduction, not fast algorithms for
the map. Keeping the unreduced representation, compiling the modulus-dependent
linear action, or changing to root coordinates are lawful alternatives with
different construction and workspace costs.

## Relationship to the attached claims

The first attachment's half-degree Fast-HGCD section (lines1197–1236) executes
an arithmetic cost counter; it does not assemble the derivative inverse or
assert the final Bezout certificate. This reference supplies that missing
check. Its reported29,328 Toffolis therefore remains an uncompiled estimate.

The evaluation/interpolation observation behind the HGCD proposal is valid:
over a sufficiently large field, multiplying polynomials of coefficient
lengths `m,n` takes `m+n-1` scalar products between evaluations at fixed points,
with linear evaluation and interpolation. But the actual cost counter chooses
trimmed degrees, monomials, zero branches, and minimum algorithms from the
input values. A coherent implementation must preserve and erase the decision
information or use an input-independent legal schedule. The claim of a
complete96,226-Toffoli key-equation circuit has not been demonstrated by that
counter.

The dual-polynomial remainder identity in attachment lines36–57 is also
valid and already has an exact root-free bridge in
`../../contextual_compilation/dqi/RESEARCH.md`, Section6. Its proposed173-field-
product modular multiplication is not emitted or independently verified in the
attachment. The terminal trace pairing is Clifford when both words coexist;
charging35 generic field multiplications for that final observation can be
removed, while construction and restoration of those words still need pricing.

A concrete aliasing example identifies what a proposed35-product stage must
do beyond plain evaluation. Fix35 distinct nonzero field points
`p_0,...,p_34`, take `A(z)=product_(i=0)^33 (z+p_i)` and
`B(z)=z+p_34`. Both operands have degree below35. Their product evaluates
to zero at all35 selected points, just as the zero product does, but its
constant coefficient `product_i p_i` is nonzero. Therefore those35 pointwise
products alone cannot determine the low35 product coefficients for arbitrary
operands. This is a counterexample to that fixed-evaluation interpolation
route, **not** a general35-multiplication lower bound. A restricted operand
family, reused information, or another bilinear construction could escape
the example; such a construction needs to be specified and verified.

## Literature status

The coefficient split, Bezout identity, and characteristic-two derivative are
standard algebra; this work claims a verified specialization and interface,
not priority. The orientation of the Forney observation is consistent with
the original research account [The Symmetric Key Equation for Reed–Solomon
Codes and a New Perspective on the Berlekamp–Massey Algorithm](https://www.mdpi.com/2073-8994/11/11/1357)
(2019), which compares reciprocal locator conventions and derives the
corresponding error-value formula. That source is not evidence for the
attachment's quantum resource estimates.
