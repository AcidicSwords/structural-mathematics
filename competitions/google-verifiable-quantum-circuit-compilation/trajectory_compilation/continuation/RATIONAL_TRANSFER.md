# One native DQI trajectory as a rational transfer matrix

## New result and scope

The eight-layer native arithmetic window at parent KMX lines 84,553,522 through 85,375,652 has a more specific structure than a generic family of commuting coefficient matrices. After the already certified common CNOT frame, every layer has the form

\[
\ell_i(T)=\frac{\alpha_i+\beta_iT}{q_i(T)},\qquad i=0,\ldots,7,
\]

with two independent GF(4096) coordinates per layer. The four even-indexed denominators are 1. The four odd-indexed denominators are distinct reciprocal quadratics

\[
q_i(T)=T^2+\rho_iT+1.
\]

All denominators are units in the actual coefficient algebra. Clearing their product gives an exact chronological two-bank transfer

\[
\begin{pmatrix}X'\\Y'\end{pmatrix}
=D(T)^{-1}N(T)\begin{pmatrix}X\\Y\end{pmatrix},
\qquad
\deg D=8,
\qquad
\deg N_{ij}\le
\begin{pmatrix}8&7\\9&8\end{pmatrix}_{ij}.
\]

This is a source-bound algebraic representation of the complete window, which contains 9,072 Toffoli gates and 813,059 CNOT gates. It is not a cheaper implemented circuit. No native portfolio bytes or host predicates change.

`rational_transfer.py` and `rational_transfer_v2.json` give the construction and exact receipt. The source extraction was freshly rerun against the retained 822,131-line literal window and reproduced its existing common-algebra certificate byte for byte, SHA-256 `b720926e6bec665b5804a71d966e867b259893ad350baaaa68718a666a6fb3a1`. This repeats the retained extractor; the separate algebraic reviewer uses an independent implementation. The new checker refuses a different certificate digest.

## 1. Carrier and field coordinates

The common coefficient algebra is

\[
R=\mathbb F_2[T]/(p(T)),\qquad \deg p=312.
\]

It is not a field. The retained source analysis gives an embedded field \(F\) of size 4,096 inside \(R\), and the new checker independently establishes its binary dimension, closure, an irreducible degree-12 polynomial basis and the field multiplication table on all 144 basis pairs. Its chosen polynomial modulus is `0x185d`; this is a new coordinate description of the same embedded field, not a claim that it is the organizer's external input basis.

The 312 vectors \(u^jT^k\), for \(0\le j<12\) and \(0\le k<26\), form a binary basis. Thus

\[
R\cong F[T]/(p_F(T)),\qquad \deg p_F=26.
\]

The complete coefficient array of \(p_F\), the field embedding, and every native-to-\((\alpha_i,\beta_i)\) coordinate map are retained. Each of the eight input maps has binary rank 24. This establishes the identity for every assignment to the native layer coefficient bits, preserving the shared coefficients across all data coordinates.

In this field basis the four values of \(\rho_i\), in chronological order, are

| Layer index | \(\rho_i\) |
|---|---:|
| 1 | `0x828` |
| 3 | `0xf36` |
| 5 | `0x23e` |
| 7 | `0x074` |

The checker proves each denominator coprime to \(p_F\), and the four denominators pairwise coprime. Consequently no quantum-input-dependent inverse is hidden in the displayed denominators. Their multiplication and inverse are fixed binary-linear maps on the data banks.

## 2. The reciprocal representation retains its missing coordinate

The source polynomial \(p_F\) is reciprocal. Set

\[
S=T+T^{-1}.
\]

The checker constructs a monic degree-13 polynomial \(Q\) satisfying

\[
p_F(T)=T^{13}Q(T+T^{-1}).
\]

It factors \(Q\) completely over \(F\). Its thirteen distinct roots, in the specified field basis, are

`09c, 36a, 39b, 44e, 59a, 5b0, 60c, 6bc, a33, a7e, b1a, c8f, ef9`.

For every root \(s\), the polynomial \(T^2+sT+1\) is irreducible over \(F\), checked by the characteristic-two trace criterion. The full algebra is therefore

\[
R\cong\prod_{s:Q(s)=0}F[T]/(T^2+sT+1)
\cong\prod_{j=1}^{13}\mathrm{GF}(4096^2).
\]

The source generator satisfies

\[
T^{4096}=T^{-1},\qquad T^2+ST+1=0.
\]

Every element of \(R\) has a unique representation \(A(S)+TB(S)\), where both \(A\) and \(B\) have degree below 13. The checker verifies the 156-dimensional binary base space and the full 312-dimensional space after adding its \(T\)-multiple.

This is a concrete representation change with a clear failure boundary. Keeping only \(S\) would identify the two conjugate roots \(T\) and \(T^{-1}\) of each quadratic and lose information that arbitrary output observations can distinguish. The lawful representation keeps both \(A\) and \(B\). The halved base degree is not a halved quantum width.

The denominator relation becomes

\[
q_i(T)=T(S+\rho_i).
\]

The four \(\rho_i\) are absent from the thirteen roots of \(Q\). This explains, in an explicit coordinate system, why the native fixed denominators are invertible.

The construction of \(Q\) uses the classical Dickson recurrence. In characteristic two, define \(D_0=0\), \(D_1=S\), and \(D_{n+1}=SD_n+D_{n-1}\). Then \(D_n(T+T^{-1})=T^n+T^{-n}\). This identity is established mathematics; the new work here identifies and checks its exact occurrence in the native circuit. See Wang and Yucas, *Dickson Polynomials over Finite Fields*, Introduction, and Bhargava and Zieve, *Factoring Dickson Polynomials over Finite Fields*:

- https://people.math.carleton.ca/~wang/papers/genDickson.pdf
- https://sites.lsa.umich.edu/zieve/wp-content/uploads/sites/822/2026/03/manjul.pdf

## 3. Chronological composition and its proof

In the common two-bank coordinates, even layers update the second bank and odd layers the first:

\[
L(\ell)=\begin{pmatrix}1&0\\\ell&1\end{pmatrix},
\qquad
U(\ell)=\begin{pmatrix}1&\ell\\0&1\end{pmatrix}.
\]

The complete map is

\[
M=U(\ell_7)L(\ell_6)U(\ell_5)L(\ell_4)
U(\ell_3)L(\ell_2)U(\ell_1)L(\ell_0).
\]

For \(r_i=\alpha_i+\beta_iT\), initialize \(N=I\), \(D=1\). At an even layer replace the second row of \(N\) by its sum with \(r_i\) times the first. At an odd layer first multiply all of \(N\) by \(q_i\), then add \(r_i\) times the old second row to the first, and multiply \(D\) by \(q_i\). Induction gives \(N/D=M\) at every prefix.

The numerator degree matrices after each completed pair are

| Layers composed | \(\deg D\) | Numerator degree bounds |
|---:|---:|---|
| 2 | 2 | \(\bigl(\begin{smallmatrix}2&1\\3&2\end{smallmatrix}\bigr)\) |
| 4 | 4 | \(\bigl(\begin{smallmatrix}4&3\\5&4\end{smallmatrix}\bigr)\) |
| 6 | 6 | \(\bigl(\begin{smallmatrix}6&5\\7&6\end{smallmatrix}\bigr)\) |
| 8 | 8 | \(\bigl(\begin{smallmatrix}8&7\\9&8\end{smallmatrix}\bigr)\) |

Every shear has determinant one, so

\[
\det M=1,\qquad\det N=D^2.
\]

The coefficientwise executable proof treats all sixteen field inputs as formal independent variables. A second computation composes the eight source-derived rational operators directly inside \(R\). At every prefix it compares these rational operators with the cleared polynomial form. It checks 1,970 surviving final monomials, and retains all their coefficients. This is an exact polynomial identity, not random trajectories. The source input rank guarantees that the stated field variables are a legitimate invertible coordinate change at the ambient native interface.

The transfer is a continuant-type construction: products of alternating elementary upper and lower matrices are described by second-order continuant recurrences. That is established algebra. The source-specific denominators, basis maps and executable certificate are the contribution here. Primary background is Jordan and Zaytman, *Integral points on varieties defined by matrix factorization into elementary matrices*, arXiv:1901.09433. Its arithmetic existence theorems concern a different carrier and are not imported here; only the elementary polynomial matrix identities are used.

- https://arxiv.org/abs/1901.09433

Commuting scalar coefficients do not make these shears commute. For the actual first native pair, set \(\alpha_0=\alpha_1=1\) and \(\beta_0=\beta_1=0\). Then \(\ell_0=1\), \(\ell_1=q_1(T)^{-1}\). Lower-then-upper maps \((1,0)\) to \((1+q_1^{-1},1)\), while upper-then-lower maps it to \((1,1)\). Their difference \((q_1^{-1},0)\) is nonzero. The checker explicitly evaluates both orders and records the actual inverse denominator in the native quotient-ring basis. The construction preserves order throughout.

**Endpoint frame obligation.** The existing `transfer_probe.py` computes the final native CNOT frame but does not serialize it in its common-algebra receipt. Consequently this receipt alone does not emit the original physical outputs. A physical replacement must retain or extract the entry/exit encoders and decoders, including the final CNOT frame, then include their actual resource and scheduling costs. The normal-form theorem is conditional on those explicit endpoint maps.

The v1 receipt's order example was only an abstract unit-denominator example. The v2 receipt replaces it with the actual first native pair above, adds this endpoint scope, refuses receipt overwrite, and binds the producing script digest. The old receipt remains preserved as prior evidence.

## 4. Degree, dimension and their distinct costs

The transfer coefficients have exact Boolean degree eight on the ambient interface. The complete bank value map has exact degree nine. A short witness is available: choose every \(\beta_i=0\), let \(\alpha_i=x_i\) be one independent binary coordinate, place \(x_8\cdot1\) in the first data bank and zero in the second. The coefficient of \(x_0\cdots x_8\) in the output is the nonzero unit \(D(T)^{-1}\). No lower-degree term can cancel it.

This witness does not establish that the same affine cube is reached by the earlier decoder on legal inputs. A stronger contextual degree reduction would have to use an independently certified reachable-locus relation. It is also not a gate-count lower bound. In an XOR/AND representation it gives the elementary multiplicative-depth lower bound \(\lceil\log_2 9\rceil=4\); it does not prove that a shallow reversible implementation fits the width or reduces charged gates.

There are 36 coefficient slots in the four numerator polynomials. Exact elimination shows that the nonconstant coefficient functions span a 32-dimensional space over \(F\). Retaining a full linearly decoded coefficient feature bank therefore needs 384 qubits. The native window has 60 known clean workspace qubits. Changing to the rational form does not justify silently creating that extra bank or discarding the original layer parameters.

If all numerator coefficients were already available and separate output storage were permitted, evaluation/interpolation would apply its four polynomial entries to two degree-25 data polynomials using at most

\[
34+33+35+34=136
\]

field products. The native window uses \(8\cdot27=216\) field products. This arithmetic comparison omits coefficient construction, reversible scheduling, output storage, restoration and width. It is not an 80-product circuit saving. Since the metric prices quantum width quadratically, materializing the full coefficient bank can easily lose despite fewer arithmetic products.

The inverse transfer uses the same denominator and the same coefficients with the two diagonal entries exchanged, because \(\det N=D^2\) and the characteristic is two. Thus a lawfully retained coefficient representation could serve both forward and inverse applications. Actual sharing additionally requires a source proof that the relevant coefficient functions survive unchanged between those applications, and a complete storage/cleanup schedule. The present certificate does not assert that source-wide lifetime property.

## 5. Each isolated layer is already optimal in its field bilinear model

For each native layer the map

\[
F^2\times R\longrightarrow R,
\qquad ((a,b),v)\longmapsto (a+bT)v/q_i(T)
\]

has field bilinear rank exactly **27**. Here \(\dim_F R=26\), and coefficient/data inputs are independent at the full interface.

For the upper bound, represent \(v\) by a polynomial of degree at most 25. The product with \(a+bT\) has degree at most 26. Its values at 27 distinct points of \(F\) determine it by interpolation. These are 27 field products of one coefficient linear form and one data linear form. Reduction modulo \(p_F\) and multiplication by the fixed inverse denominator are linear maps, so they do not add bilinear products.

For the lower bound, every nonzero pair \((a,b)\) gives an invertible map: the thirteen irreducible quadratics ensure that \(T\) has no eigenvalue in \(F\), and the denominator is a unit. Rank below 26 is impossible even for one invertible specialization. If rank were 26, write the map as

\[
A(a,b)=U\operatorname{diag}(\lambda_1(a,b),\ldots,\lambda_{26}(a,b))V.
\]

The invertible specialization \(A(1,0)\) forces the output vectors and data covectors to be bases, so both \(U\) and \(V\) are invertible and every \(\lambda_j\) is nonzero. Each linear form on the two-dimensional coefficient space has a nonzero kernel vector. At that vector a diagonal entry vanishes, making \(A\) singular, a contradiction.

The rank-26 obstruction was already established in `dqi_research/NATIVE_PENCILS.md`. This continuation supplies an explicit common-chart interpolation construction attaining 27 and clarifies the consequence: a gain from these windows must use a different binary decomposition, a restricted reachable interface, or relations across multiple layers. The result is not a lower bound of 1,134 Toffoli gates, because a binary algorithm need not separate into 27 independent field multiplications. The isolated-layer lower bounds cannot be added to claim whole-trajectory optimality.

## 6. What this makes concrete next

The next useful target is a streaming or reversible encoding of the sixteen input field coordinates that applies the degree-bounded continuant without materializing 32 independent coefficient functions. The other target is to pull a particular downstream phase receiver through this operator and compute only the receiver's demanded coefficient combinations. Both are specific uses of the repository's shared-observation and trajectory contracts.

The exact missing conditions are now explicit: the output of the selected representation must retain both conjugate coordinates when required, the chronology must remain intact, the original coefficient interface must be reconstructible, and the resource count must include retained records and cleanup. Removing this one 9,072-gate window entirely would still not supply the roughly 39,866 mean-gate reduction needed to bridge the dated frontier at unchanged width; a meaningful whole-portfolio improvement must recur elsewhere or reduce width.

## Reproduce

The new checker uses Python's standard library only:

```sh
python rational_transfer.py \
  /path/to/trajectory_compilation/dqi/transfer_probe.json \
  --receipt new_rational_transfer_receipt.json
```

To rebind to the literal native source, first run the existing source extractor:

```sh
python /path/to/trajectory_compilation/dqi/transfer_probe.py \
  /path/to/forward_8_layers.kmx --common-algebra \
  --receipt rebuilt_source.json
```

Its output must reproduce the pinned digest above. The literal window itself is SHA-256 `b152c2324ebe36f7760f19fb9b5da0a2fedb12a68ec2ae4e99e18fc0a49d270b`, inherited from parent KMB `3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f`. No Lean formalization, complete changed quantum circuit, universal decoder correction or new competition score is claimed.
