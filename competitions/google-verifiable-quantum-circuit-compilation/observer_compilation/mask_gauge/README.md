# Exact syndrome-gauge obstruction for the native mask extension

**None of the 70 linear syndrome gauges lowers the Boolean degree of the
retained all-monic-locator residue extension from 12 to 11.** This conclusion
is source-bound and exact. It is not a quantum gate lower bound, a lower bound
on a different extension, or a lower bound restricted to physically reachable
decoder states.

The requested 239-row necessary-condition matrix has rank **68**, while its
augmentation by the actual native receiver has rank **69**. A retained
19-term left-null witness certifies inconsistency. There is an even smaller
obstruction: the twelve unshifted exponent-weight-eleven rows have rank **8**,
their augmented matrix has rank **9**, and an eight-term witness already
certifies inconsistency.

[Executable audit](audit_syndrome_gauge.py) ·
[Exact matrices, source hashes and certificates](syndrome_gauge_audit.json) ·
[Actual receiver and degree-12 extension](../dqi/README.md)

## The actual source and the permitted gauges

The receiver is the stored native scan polynomial \(M\), whose values are
\(M(\beta)=\mu_\beta P_{30}(\beta)\). It comes from the gate-time local
frames and actual CCZ event stream of the pinned 900-qubit decoder. It is not
silently identified with the original physical input mask; existing prefix
and gauge-repair phases elsewhere in the decoder remain separate.

The native numerator has physical residues

\[
w_\beta=e_\beta\,\beta C_{34}(\beta)^2,
\]

and the source syndrome registers satisfy
\(S_{k-1}=\sum_\beta e_\beta\beta^k\), for \(1\le k\le70\).
Consequently the 70 receiver directions are

\[
G_k(X)=\frac{X^{k-1}}{C_{34}(X)^2}
\pmod {X^{4095}-1},\qquad k=1,\ldots,70.
\]

On physical inputs, replacing \(M\) by \(M+\sum a_kG_k\) changes the phase
by \(\operatorname{Tr}\sum a_kS_{k-1}\). Supplying that syndrome phase at an
appropriate original-syndrome boundary restores the original function.
This does not identify the two functions on arbitrary formal \((D,N)\)
registers; the degree audit concerns each gauge's explicitly defined residue
extension on that larger domain.

The audit reads the source \(C_{34}\) and the actual receiver archive, checks
their hashes against the complete native-mask receipt, and uses the organizer
field GF(4096) with binary polynomial modulus `0x1053`. It computes the cyclic
inverse of \(C_{34}^2\), then independently checks the complete identity

\[
C_{34}^2G_1=1\pmod {X^{4095}-1}
\]

using carryless binary multiplication instead of the logarithm-table arithmetic
used for acquisition. That independent check executes 65,520 field products.
All 144 coefficient-basis products also agree between the two field
implementations. Every other gauge column is an exact cyclic shift of \(G_1\).

## Why the projected rows are necessary

For the extension in the DQI directory, set
\(a=t^{34}N(1/t)\), \(b=t^{35}D(1/t)\), and define

\[
\phi_M(D,N)=\operatorname{Tr}
\sum_{i=0}^{4094}M_i[t^i](a/b).
\]

The factored characteristic-two identity proves Boolean degree at most 12 for
every such mask. Restrict to \(b=1+dt\) and \(a=nt^j\), where
\(d,n\in\mathrm{GF}(4096)\), \(0\le j\le34\). Then

\[
\phi_M=\operatorname{Tr}
\left(n\sum_{k=0}^{4094-j}M_{j+k}d^k\right).
\]

The trace pairing is nondegenerate, and \(n\)'s twelve bits are independent.
For this joint function to have degree at most eleven, its field-valued
polynomial in \(d\) must have Boolean degree at most ten. Reduced field
polynomials of that degree are exactly the span of monomials \(d^k\) with
\(\operatorname{popcount}(k)\le10\): expand the binary coordinates as
linearized field polynomials, then use uniqueness of the reduced polynomial
and equality of the two dimensions. Therefore every coefficient \(M_{j+k}\)
with \(\operatorname{popcount}(k)=11\) must vanish.

Taking all 35 numerator positions gives the 239 distinct necessary indices

\[
I=\{k+j\le4094:\operatorname{popcount}(k)=11,\ 0\le j\le34\}.
\]

Let \(G\) be the 239-by-70 matrix of the gauge coefficients on these indices,
and \(m=M|_I\). A gauge passing this necessary condition would solve
\(Ga=m\), since addition and subtraction agree in characteristic two.

The two column dependencies are explicit. The 70 coefficients of
\(C_{34}^2\), and of \(XC_{34}^2\), combine the gauge columns to the
polynomials 1 and \(X\). Both vanish on the selected high coefficient rows.
The measured rank 68 shows these two independent directions span the entire
column kernel of this projection.

## Independently checked contradiction certificates

The 239-row certificate in the receipt has nineteen nonzero coefficients and
satisfies

\[
yG=0\in F^{70},\qquad ym=1.
\]

These 71 dot products are replayed with independent carryless field
multiplication. Thus for every coefficient vector \(a\),
\(y(m+Ga)=1\), so at least one necessary high-degree coefficient survives.

For the smaller twelve-row restriction \(j=0\), the following certificate is
already sufficient. Numbers in the second column are field elements in the
organizer's binary polynomial basis.

| Receiver coefficient index | Witness coefficient |
|---:|---:|
| 2047 | 1684 |
| 3071 | 3558 |
| 3583 | 1226 |
| 3839 | 1168 |
| 3967 | 2094 |
| 4031 | 1813 |
| 4063 | 2020 |
| 4087 | 1015 |

Its dot product with each of the 70 gauge directions is zero, while its dot
product with the actual native receiver is one. Therefore every allowed
syndrome gauge retains a nonzero exponent-weight-eleven coefficient even on
the restriction \(a=n,b=1+dt\). Together with the universal upper bound, every
member of this 70-parameter family of explicit extensions has **exactly
Boolean degree 12**.

The repeated-root restriction used for this argument is generally outside the
physical decoder locus. The result closes this degree-reduction proposal for
the specified extension and gauges. It does not preclude cheaper degree-12
circuits, different source-context extensions, different observers, or gains
from the same gauges under a different cost objective.

## Reproduce

From the repository root:

```sh
python competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/mask_gauge/audit_syndrome_gauge.py
```

The audit needs NumPy and the already retained small source/mask files. It
requires no native runtime, large decoder binary, external download, search,
or stochastic optimization. This bounded replay takes less than a second in
the current environment. The exact result is retained regardless of timing.
