# Optimal finite-field shared-probe alphabets

For every finite field $F$ of order $q$ and $1\le k\le\min(a,b)$, the checked theorem `FiniteFieldProbes.optimal_alphabet` constructs an injective map from $k$ copies of a degree-$\max(a,b)$ field extension to $a\times b$ matrices over $F$. Its image has dimension $k\max(a,b)$. For every $k\times a$ probe matrix $X$, that image realizes exactly the same outputs $XA$ as all $a\times b$ matrices. The matching lower bound `dimension_lower` applies to every competing subspace, over any field.

## Interpolation and rectangular matrices

`extension_finrank` constructs the extension as the splitting field of $T^{q^d}-T$ for $d>0$. Its roots form the fixed subalgebra of iterated Frobenius and generate the splitting field. Separability and degree give $q^d$ distinct elements. The finite vector-space cardinality formula then gives extension degree $d$.

For $c\in E^k$, the function $L_c(x)=\sum_{j<k}c_jx^{q^j}$ is $F$-linear. A nonzero coefficient gives a nonzero polynomial of degree at most $q^{k-1}$. Vanishing on $k$ independent inputs would produce $q^k$ distinct roots. Thus Moore evaluation is injective and bijective on $E^k$. For dependent inputs, `shared_interpolation` selects a basis of their span and pads coefficients with zeros. A common source operator determines the output tuple and all relations between its rows.

For $a\le b$, `basis_chart_universal` works directly with any supplied basis of a genuine degree-$b$ extension. The rows are the coordinates of $L_c$ on the first $a$ basis elements. `generator_span` identifies the image with the span of the coefficient-basis matrices. A full $k$-row coordinate projection gives the lower bound $kb$. For $b<a$, `transpose_universal` uses the established FI.05 factored trace criterion. Transposition reverses the two factors and preserves the scalar trace image. This yields the lower bound $ka$ and the transposed optimizing construction.

The classical Moore/Gabidulin interpolation theorem and rectangular bound are applied here to the project's common-probe contract. Integral lifting and independent switching require their own hypotheses and proofs. [Gabidulin, 1985](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=967&wshow=paper)

## Checks

Build `SpectralCertificates.FiniteFieldProbes` from `formal` and run `python tests/verify_finite_field_probes.py` at repository root. The tests call the existing generator constructor and independently enumerate complete attainable sets over $\mathbf F_2$ using $T^4+T+1$. All two-row probes on shapes $3\times4$ and $4\times3$ give 64 and 256 set comparisons. Repeated input rows always give repeated outputs. A zero probe attains only zero.

Using the one-probe alphabet on the first two coordinate probes of the $3\times4$ source gives 16 of 256 required outputs. In particular, rows $(1,0,0,0)$ and $(0,0,0,0)$ cannot be prescribed simultaneously. The tests reject a reducible polynomial of the expected degree, an irreducible polynomial of the wrong degree and probe counts outside the allowed range. The Lean theorem covers all finite fields. These finite tests exercise the Python constructor on specific prime-field inputs.
