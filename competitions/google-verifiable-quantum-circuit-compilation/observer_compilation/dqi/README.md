# Cartier phases at the native DQI numerator boundary

This directory contains an actual full-field phase compiler for the two-step
Cartier observations of the 900-qubit decoder's degree-35 numerator and locator.
For each of the four two-bit operator words, it uses **at most 2,856 CCZ gates,
no helper qubits, no measurement, and no polynomial division**. A checked affine
wrapper applies it to the original physical DQI wires. The compiler preserves
all input values, including the sixty wires outside the two polynomial banks.

This is a terminal-observation primitive. It does **not** implement the
competition's complete arbitrary classical mask, replace the native conversion
and scan, or improve the portfolio score. The exact remaining obstacle is given
below, including a proof that a fixed coefficient receiver cannot simply stand
in for an arbitrary physical mask.

## What is executable

- [cartier.py](cartier.py) implements the two division-free value maps, their
  coefficient adjoints, the phase compiler, and the physical affine wrapper.
- [verify_cartier.py](verify_cartier.py) checks the algebra, reconstructs the
  native numerator independently from physical errors, emits the circuits, and
  replays both logical and physical versions with the recovered official
  Kickmix binary.
- [verification.json](verification.json) records the source hashes, exact basis
  checks, operation counts, native trajectories, and rejected mutations.
- [api_boundary_audit.json](api_boundary_audit.json) records the bounded
  rejection checks for invalid outer branches and physical-wire indices that
  would collide with the exact checker's affine-constant tag. These guards do
  not change accepted emitted gate sequences.
- [verify_full_mask.py](verify_full_mask.py) binds the complete actual native
  scan mask to a division-free Boolean polynomial of degree at most 12.
  [Full-mask evidence](full_mask_verification.json) and the reusable
  [actual mask coefficients](native_mask_coefficients.npz) retain that result.

The emitted phase has the precise contract

\[
|D,N\rangle\longmapsto
(-1)^{\operatorname{Tr}\sum_{i=0}^{34}
 \lambda_i[C_b(C_a(N))]_i}|D,N\rangle,
\qquad a,b\in\{0,1\}.
\]

Here \(D\) is monic of degree 35, \(\deg N<35\), both coefficient banks are
arbitrary quantum data over the organizer's GF(4096), and \(\lambda\) is a
specified classical coefficient vector. This phase contract holds even for
singular or repeated-root locators. It does not require either Cartier map to
be reversible as a value transformation. The current emitter specializes to
the supplied classical vector; it does not emit a runtime-variable mask.

The exact gate check propagates every emitted CNOT and X as an affine binary
form. At each phase block it checks that the accessed forms belong to the span
of the specified factors and the affine constant, exhausts that entire span
(dimension at most four), and checks input restoration. This is an all-input
check of each generated phase block. It is combined with exact field-product,
interpolation, and receiver-basis identities. These Python checks and the
written proof are not Lean kernel proofs.

Each of the four logical circuits is also tested on 1,536 actual native
polynomial pairs and 515 arbitrary/singular pairs. A second replay runs each
affine-conjugated circuit on all 900 original physical wires for the same
1,536 native trajectories. The retained receipt has the results and the
single-deleted-CCZ negative controls. The source witness uses a fixed classical
mask and zero outcomes in the **preceding** native decoder; the new phase
primitive itself has no measurement outcomes.

## Exact operator definitions

Work over \(F=\mathbb F_{2^{12}}\) in the organizer basis, modulus `0x1053`.
Every polynomial has a unique decomposition

\[
D=D_0^2+XD_1^2,\qquad N=N_0^2+XN_1^2.
\]

The square includes both the polynomial variable and its coefficients; thus
forming \(N_0\) requires the coefficient square roots \(x\mapsto x^{2048}\).
Define

\[
C_0(N)=N_0D_1+N_1D_0,\qquad
C_1(N)=N_0D_0+XN_1D_1.
\]

Both outputs have degree at most 34. They are the numerators, with denominator
\(D\) retained, of the usual Cartier differential operator applied to
\((N/D)dX\) and \((XN/D)dX\), respectively. Cartier and its residue properties
are classical mathematics, not a new theorem here. See the
[Sage reference definition](https://doc.sagemath.org/html/en/reference/function_fields/sage/rings/function_field/differential.html)
and Kodama's primary paper,
[Residue Free Differentials and the Cartier Operator for Algebraic Function Fields of one Variable](https://doi.org/10.4153/CJM-1972-090-8).

The concrete formula follows without a black-box theorem:

\[
C_0(N)^2=N'D+ND'.
\]

Indeed, \(N'=N_1^2\) and \(D'=D_1^2\); the two copies of
\(XN_1^2D_1^2\) cancel. Dividing by \(D^2\) gives the square root of the
derivative of \(N/D\). Applying the same calculation to \(XN\) gives
\(C_1\); a constant polynomial part contributes no Cartier differential.

If

\[
\frac{N}{D}=\sum_{j\ge0}s_jX^{-j-1},
\]

then the moments of \(C_0(N)/D\) are \(\sqrt{s_{2j}}\), and those of
\(C_1(N)/D\) are \(\sqrt{s_{2j+1}}\). Consequently one moment can be
obtained by reading the binary digits of its index from least to most
significant, applying the corresponding operators, reading coefficient 34,
and undoing the accumulated coefficient Frobenius. `moment_by_bits` implements
this exact fixed-denominator decimation.

## What the native numerator means

The retained boundary is after canonical KMX line **93,045,000** of the
six-anchor file with SHA-256
`3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f`.
The canonical KMX digest is
`5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2`.
The affine map is the existing
[native numerator binding](../../dqi_research/native_numerator_binding.npz).
Both 420-by-420 bank maps have full binary rank. The wrapper checks this and
their emitted linear circuits exactly, so it needs no additional quantum
storage and makes no assumption that q438 or another unused wire is zero.

On the independently checked physical inputs,

\[
N(X)=\sum_{\beta}w_\beta\frac{D(X)}{X+\beta},\qquad
w_\beta=e_\beta\,\beta C_{34}(\beta)^2.
\]

The checker rebuilds every locator from the actual nonzero error positions and
the retained native padding polynomial, then rebuilds the numerator from the
error amplitudes and the fixed \(C_{34}\). All 1,536 source cases pass, covering
47,513 occupied positions; 1,505 cases have nontrivial padding. Their early
900-wire capture is reproduced by the official binary and has digest
`7b5985078112399e5253a942456b5e7b2ec941b85eda0e5e954f088a5c4105c7`.

At a simple root,

\[
\frac{C_0(N)(\beta)}{D'(\beta)}
=\sqrt{\frac{N(\beta)}{D'(\beta)}}.
\]

Thus \(C_0\) takes square roots of the rational residues while leaving the
poles fixed. If the reduced rational function has only simple poles in
GF(4096), then \(C_0^{12}(N)=N\). This remains true when numerator and
denominator have cancellable padding, even repeated padding: it is a statement
about the rational differential. The native physical numerator satisfies this
identity on every one of the 1,536 cases.

This period cannot be applied to an arbitrary dirty numerator. The native
quadratic padding factor \(D=X^2+X+3633\) is irreducible over GF(4096). For
\(N=X\), the checker obtains \(C_0^{12}(N)=X+1\) and
\(C_0^{24}(N)=X\). For the repeated-root denominator \(D=X^2\), it obtains
\(C_0(1)=0\), whereas the canceled simple-pole numerator \(N=X\) is fixed.
These are retained counterexamples to inappropriate global reversibility and
period-12 assumptions.

The earlier native work found \(D'V=P_{30}N\pmod D\) between this numerator
and the scan amplitude bank. **Cartier is not multiplication by
\((D')^{-1}\).** The tempting equation \(D'C_0(N)=N\pmod D\) fails on all
1,536 native cases in this replay. The correct squarefree-chart identities are

\[
\Phi_D C_0=M_{D'},\qquad
C_0=M_{D'}\Phi_D^{-1}M_{D'}^{-1},
\quad \Phi_D:z\mapsto z^2\bmod D.
\]

Accordingly, replacing a quotient-Frobenius tail oracle by a Cartier iteration
without its derivative weights changes the function. Also, the value map
\(C_0\) is a Sylvester map between \((N_0,N_1)\) and
\(N_0D_1+N_1D_0\). It is invertible precisely when
\(\gcd(D_0,D_1)=1\), equivalently when \(D\) is squarefree. A division-free
formula does not supply a cheap in-place reversible implementation by itself.

## The adjoint removes the last value transformation

There are two different pairings; their distinction matters.

For the residue pairing

\[
\langle N,M\rangle_D
=\operatorname{Tr}\bigl([X^{34}](NM\bmod D)\bigr),
\]

the exact identity is
\(\langle C_0(N),M\rangle_D=\langle N,M^2\bmod D\rangle_D\).
It follows from \(C(M^2\omega)=MC(\omega)\) and invariance of the binary
trace under squaring. It holds for repeated-root locators too; no inverse is
used in this identity.

The implemented circuit instead uses the ordinary coefficient pairing.
For a given \(\lambda\), define the field-linear forms

\[
K_i(D)=\sum_{\substack{0\le j\le35\\i+j+b\text{ odd}}}
\lambda_{(i+j+b-1)/2}^{,2}D_j,\qquad D_{35}=1.
\]

Out-of-range \(\lambda\) indices are zero. The elementary trace identity
\(\operatorname{Tr}(\lambda\sqrt{xy})=
\operatorname{Tr}(\lambda^2xy)\) gives

\[
\operatorname{Tr}\sum_i\lambda_i[C_b(Y)]_i
=\operatorname{Tr}\sum_iY_iK_i(D).
\]

The last Cartier value map is therefore replaced by a bilinear phase. The
circuit then contracts through the **first** value map as well.

Write \(D_1=X^{17}+d_1\). For first branch zero,

\[
C_0(N)=X^{17}N_0+H,\qquad
H=N_0d_1+N_1D_0,\quad \deg H\le33.
\]

Interpolate \(H\) at 34 fixed distinct field points. Each point needs two
field products. The monic term is a quadratic binary phase and costs no
Toffolis in the competition model. A pointwise product need not be written to
a register: the existing exact rank-42 field tensor writes it as 42 products
of binary linear forms. After the final receiver is pulled back, each term is
a cubic binary phase

\[
a(N)b(D)(c(D)+\epsilon).
\]

When \(b,c\) are independent, reversible binary elimination puts them on two
distinct original D wires. One CCZ applies the phase, after which the basis
change is reversed. If they are dependent, the phase is zero or quadratic.
No additional wire is used. The bound is therefore
\(34\times2\times42=2856\) CCZ.

For first branch one,

\[
C_1(N)=X^{18}N_1+H,\qquad H=N_0D_0+XN_1d_1,\quad\deg H\le34.
\]

Use the same 34 finite points and the leading coefficient at infinity.
The latter is \(\sqrt{N_{34}D_{34}}\), one extra field product. At finite
point zero the second product vanishes, saving exactly one product. Thus this
branch also uses 68 field-product tensor contractions and at most 2,856 CCZ.
The checker verifies both finite interpolation and this finite-plus-infinity
identity on every coefficient basis vector.

## Why this does not finish the arbitrary-mask observer

At a native root the scan phase is
\(\operatorname{Tr}(\mu_\beta V(\beta))\). With the earlier numerator it is
\(\operatorname{Tr}(\mu_\beta P_{30}(\beta)w_\beta)\).
Thus an interpolated mask polynomial \(M\) must represent the actual
gate-time \(\mu_\beta P_{30}(\beta)\), with the correct treatment of sites
outside the scan and of the surrounding decoder. The equivalent scalar is
\([X^{34}](MN\bmod D)\). Its ordinary coefficient receiver generally depends
on the **quantum** locator \(D\); it is not a precomputed classical vector.

There is a sharp elementary obstruction to that shortcut. Suppose a fixed
classical vector \(\lambda\) made the coefficient observation of
\(C_0^2(N)\) equal \(\operatorname{Tr}\sum_\beta w_\beta M(\beta)\) for
every 35-element subset of nonzero GF(4096) poles and every residue vector.
Then \(M\) must be constant on the nonzero field.

To prove it, hold a pole \(\beta\) fixed and vary the other 34 poles.
Nondegeneracy of the field trace forces
\((\sum_i\lambda_i[D/(X+\beta)]_i)^4=M(\beta)\).
Differences of these monic degree-34 cofactors span all polynomials of degree
at most 33: take 34 distinct auxiliary points and their 34 Lagrange
cofactors, and multiply each cofactor by either of two additional distinct
linear factors. Their differences are nonzero multiples of that Lagrange
basis. Hence every \(\lambda_i\) below index 34 vanishes. The only remaining
receiver yields the constant \(M=\lambda_{34}^4\). For a general two-bit word
\((a,b)\), the corresponding exceptional family is a scalar multiple of
\(X^{a+2b}\), by the decimation identity.

Therefore the next necessary result is a competitive circuit for the
**locator-dependent receiver**, or a reversible schedule for a much larger
portion of the mask-decimation network that composes with these terminal
phases. Expanding all 4,095 field-mask coefficients into independent
12-step paths is not a competitive construction, and this directory makes no
such cost claim. The native forward conversion plus scan contains 84,647
static charged gates before accounting for its return; that opportunity is
still unresolved. The primitive here removes value materialization at a
specific terminal boundary and gives an exact resource ledger for using it.

## A complete degree-12 representation of the actual scan mask

The full-mask reference was also checked against the actual source program.
It reconstructs the gate-time effective masks from the retained local CNOT
frames and the emitted CCZ events, interpolates the 4,095-point field function
\(M(\beta)=\mu_\beta P_{30}(\beta)\), and compares the entire resulting
moment contraction with the XOR of the actual native scan signs. All 1,536
source trajectories agree. The exact event stream has SHA-256
`77f3641786caa607c001cba387e647dbdd786853007d14fe3a96a700673c642c`.
The particular native mask has degree 4,094 and 4,093 nonzero coefficients;
it is not a specially chosen sparse mask.

The verifier independently compares **6,291,456 field moment values**:
all 4,096 moments on all 1,536 native pairs, computed once by rational-series
division and once from the independently supplied physical residues. On one
of those actual native pairs, it additionally expands the division-free
product below and all 4,096 twelve-bit Cartier paths. Every coefficient
agrees. The complete mask coefficient array is retained so a successor can
use this source-bound problem without reconstructing it.

Put

\[
a(t)=t^{34}N(1/t),\quad b(t)=t^{35}D(1/t),\quad b(0)=1.
\]

In characteristic two, \(b(t)^{4096}=b(t^{4096})\), so it is congruent to 1
modulo \(t^{4096}\). Therefore

\[
\frac{a(t)}{b(t)}\equiv
a(t)b(t)^{4095}
=a(t)\prod_{i=0}^{11}b(t)^{2^i}
\pmod {t^{4096}}.
\]

This gives a finite factored representation of every Laurent moment, with no
inverse operation and no root-separation assumption. A coefficient Frobenius
is binary linear. Each product term therefore has Boolean degree at most 13:
one numerator factor and at most twelve denominator factors.

For the **actual physical mask** the bound improves to **12**. Its unique
interpolating polynomial has degree at most 4,094. Choosing a nonconstant term
from every one of the twelve denominator factors has minimum power
\(1+2+\cdots+2048=4095\). Such a term cannot enter any of the required
coefficients 0 through 4,094. At most eleven denominator factors remain,
together with one numerator factor. Trace and the classical mask contraction
do not raise degree. The same bound holds after the affine change from the
840 native bank wires.

For this actual fixed native mask, the all-monic-locator extension has
**exactly degree 12**. The receipt gives a nonzero twelfth Boolean derivative
on the restriction
\(D=X^{35}+dX^{34},\ N=nX^{34}\), where the phase reduces to
\(\operatorname{Tr}(nM(d))\). Varying the eleven bits 1 through 11 of \(d\)
and bit 1 of \(n\) gives derivative 1 on its 4,096-vertex affine cube. This
restriction generally lies outside the physical source locus. It proves the
degree of **this explicit extension**, not a lower bound on all circuits or
all contextually equivalent extensions on valid decoder inputs.

The mask archive contains the **native scan receiver** \(\mu P_{30}\), not
an assertion that the original input mask equals it pointwise. Prefix phases
and gauge repairs elsewhere in the decoder remain separate. A syndrome gauge
can still be analyzed at this boundary: the source's named registers satisfy
\(S_{k-1}=\sum e_\beta\beta^k\), for \(1\le k\le70\). Adding
\(a_k X^{k-1}/C_{34}^2\) to the receiver on the nonzero field changes the
physical scan phase by \(\operatorname{Tr}(a_k S_{k-1})\). The verifier
checks that \(C_{34}\) has no zero on any of the 4,095 nonzero field points.
This is a lawful free-phase gauge if its syndrome repair is supplied at a
boundary where the original syndrome is available; it is not a free change
to an arbitrary formal \((D,N)\) input.

Killing the twelve mask coefficients whose exponent has Hamming weight eleven
does not suffice to prove a global degree drop. Even the restriction
\(b=1+dt\), with all 35 possible numerator monomials \(a=nt^j\), requires
zeroes at the **239 distinct indices** \(k+j\le4094\) with
\(\operatorname{popcount}(k)=11\) and \(0\le j\le34\).
General denominator terms impose further conditions. Thus a projected gauge
test must preserve the distinction between removing one restricted witness,
reducing the degree of this extension, and improving a complete native circuit.

The 239-index necessary condition follows from
\(\operatorname{Tr}(n\sum_k M_{j+k}d^k)\) on the stated restriction.
Nondegeneracy of the trace pairing and the independent numerator bits mean
that joint degree at most eleven would require the field-valued polynomial
in \(d\) to have Boolean degree at most ten. For reduced polynomials of
degree below 4096, the field-valued Boolean functions of degree at most ten
are exactly the span of \(d^k\) with \(\operatorname{popcount}(k)\le10\).
One can see this by expressing the twelve binary coordinates as linearized
field polynomials, expanding their products, and comparing dimensions and
the unique reduced polynomial representation. Thus each shifted coefficient
with exponent weight eleven must vanish; the union over 35 numerator
positions has 239 distinct indices. This remains only a necessary condition.

## Reproduce

Use Python 3.13 with the recovered official Kickmix extension. Its SHA-256 in
the receipt is
`c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e`.
The initial installed distribution reported version 1.0.0 while its module
reported 0.1; that installed build is not the runtime used for the retained
phase-circuit checks. The official binary independently reproduced the
native capture too.

```sh
PYTHONPATH=/path/to/official/runtime/kickmix python3.13 verify_cartier.py \
  --capture /path/to/organizer_early.bin \
  --workdir /path/to/generated-circuits \
  --receipt verification.json

PYTHONPATH=/path/to/official/runtime/kickmix python3.13 verify_full_mask.py \
  --capture /path/to/organizer_early.bin \
  --events /path/to/scan_events.bin \
  --receipt full_mask_verification.json

python3.13 verify_cartier.py --api-only --receipt api_boundary_audit.json
```

The capture format is the existing native verifier's 900 physical rows of
1,536 little-endian packed bits. To recreate it, export the pinned parent to
canonical KMX, use `check_native_width.write_basis_projection` at cut
93,045,000, initialize the logical S registers with
`check_native_physical_roots.physical_data()`, execute that projection, and
read all 900 wires. The verifier refuses a different capture digest. Generated
KMX files are reproducible intermediates, not added to the repository.
The scan events are regenerated by the existing
`check_native_masks.measured_events` function on the same canonical KMX; the
full-mask checker refuses a different event-stream digest.

The work changes only this new directory. The original source releases,
existing portfolio, old inverse-phase adapters, and native decoder remain
unchanged. No score, universal decoder-correctness, or novelty claim is made.
