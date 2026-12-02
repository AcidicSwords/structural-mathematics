# Chemistry: translate the proposal to the actual factorization

**Result:** Gemini's NNLS idea is a legitimate optimization subproblem, but its
promised precision recovery, sparsity and circuit savings do not follow. We
implemented the correct tensor coordinates and checked them on all 414 square
factors of the actual public FeMoCo submission. We also added an exact dyadic
coefficient-covariance certificate for future gauge candidates. This directory
contains no new accepted chemistry submission or score improvement.

## The three indices that must remain distinct

The current source is the `33cf4f887c305dd9…` NPZ in
`../../structure_transport/reference_inputs/chemistry_source.zip`.

| Quantity | Current value | Meaning |
| --- | ---: | --- |
| `N` | 76 | Orbital dimension |
| `R` | 9 | Groups sharing a vector bank |
| `B` | 127 | Vectors in each bank |
| `C` | 46 | Square copies within each group |
| `RC` | 414 | Two-body squares |
| `N+RB` | 1,219 | Addresses in the angle loaders |
| Angle precision | 7 bits | Actual register width and word convention |

In our notation, the data define

\[
 P_{rb}=u_{rb}u_{rb}^{T},\quad
 X_{rc}=\sum_b w_{rbc}P_{rb},\quad
 V=\sum_{r,c}\operatorname{vec}(X_{rc})
                 \operatorname{vec}(X_{rc})^{T}.
\]

These are shared, generally nonorthogonal rank-one projectors. They are not
256 independent orthogonal eigendecomposition frames. Deleting a square copy
changes `RC`; it does not by itself delete any of the `N+RB` vector addresses.
Consequently, Gemini's `T = active leaves - 1` is not the cost of these loaders.

`audit_real_factorization.py` decodes every angle row on the actual tree. The
stored `U` and decoded vectors differ by as much as **0.004278243820592277** in a
coordinate. The decoded words therefore control the implemented tensors. The
prior package's native tests bind these words to the shipped circuits; this
audit independently checks the tensor calculations, not the loader phases.

The host checks coefficient **Frobenius** residuals, including a separate
one-body reconstruction check; it does not certify a 20 mHa many-electron
spectral or energy error. See the [host paper, equations 74–78](https://arxiv.org/html/2610.23832v2#S3.SS3.SSS7).

## Corrections to the proposed theorems

The Rayleigh diagonal projection has the stated Pythagorean norm identity.
Equality is possible. A positive trace deficit does not imply a positive
semidefinite tensor deficit. The retained exact counterexample uses

\[
 W=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
 \widehat W=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
\]

For full vectorizations \(v=(1,1,1,0)\), \(\widehat v=(1,0,0,0)\), the difference
\(E=vv^T-\widehat v\widehat v^T\) has trace 2. Nevertheless,
\((2,-1,-1,0)E(2,-1,-1,0)^T=-4\), while \(e_2^TEe_2=1\). Thus the proposed
interpretation as a coherent spectral ordering is false. This does not dispute
that an empirical Rayleigh refit can worsen an error.

For a fixed square dictionary, nonnegative reweighting is convex and preserves
the sum-of-squares form. It does not guarantee that a coarser angle table becomes
feasible, that a leaf disappears, or that the scored normalization falls.
For example, \(A=I_2\), target \((1,1)\), and penalty
\(\mu(\alpha_1+\alpha_2)^2\) have the unique optimum
\(\alpha_1=\alpha_2=1/(1+2\mu)>0\). Both coefficients survive every finite
positive penalty. In the real competition, reweighting also changes the
absorbed one-body matrix and SOS gap, so a two-body NNLS objective alone is not
the scored optimization problem.

At `N=76`, the proposed ambient dimensions are
\(D=2926\), \(D_2=4,282,201\). The conical Carathéodory support bound is
\(\min(414,D_2)=414\): it guarantees **zero deletions** here. Adding a penalty
coordinate does not repair this lack of leverage. The submitted SO(6) numerical
table has no accompanying data, code or receipts and is not evidence about the
current FeMoCo artifact.

## Keep the Gram formulation, without claiming it as new

Let \(x_i=\operatorname{vec}(X_i)\). For square weights \(\alpha_i\), define

\[
 K_{ij}=(x_i^Tx_j)^2,\quad b_i=x_i^TV_{\mathrm{ref}}x_i.
\]

Then the two-body squared residual is
\(\|V_{\mathrm{ref}}\|_F^2-2b^T\alpha+\alpha^TK\alpha\).
This avoids an explicit symmetric fourth-order design matrix. The host paper
already uses this contraction in equation 80; it is useful infrastructure,
not a new result.

The actual 414-by-414 kernel takes **1,371,168 bytes**. The explicitly proposed
4,282,201-by-414 float64 design would take **14,182,649,712 bytes**. Our square
vectors use a further 19,130,112 bytes. These are representation sizes, not a
measured speedup against the existing host, which already avoids the large
design. Two independent full-data contractions agree to **4.996e-16**.
The kernel's smallest eigenvalue is approximately **1.1901e-4**. This is a
floating diagnostic, not an exact independence or global optimality proof.

Raw target integrals are absent in this checkout. The script therefore does
not invent \(b\), solve a surrogate against its own reconstruction, or claim a
verified precision reduction.

## Exact coefficient covariance is the acceptance object for a gauge move

The NPZ field `H2_I` stores the direct Majorana identity coefficient \(h=w_B\).
The physical square offset is \(o=h-\sum_b w_b\). This convention is explicit in
the public optimizer's `femoco_problem`, `Problem.official`, and output writer.
For a group put \(A=[W;h]\in\mathbb R^{(B+1)\times C}\).
Right multiplication by an orthogonal matrix preserves \(AA^T\); hence it
preserves the two-body tensor, the absorbed one-body correction, and
\(\sum_c o_c^2\) simultaneously. Its column one-norms may change, creating a
lawful normalization search. This gauge search is existing public prior art,
including Jacobi sweeps and smooth/random starts in
[dfthc-refit](https://github.com/manwithacat/vqcc-tools/tree/cd4b30f6806b13096ab0d30946f38c8c9548dfa7/tools/dfthc-refit).
The parent directory's `gauge/` experiment applies it to this exact source.

`covariance_certificate.py` evaluates the difference of the **serialized**
covariances exactly. Binary64 values are converted to common-denominator
integers; matrix multiplication, differences and sum-of-square bounds use
Python integers. Real binary64 is required: float32, extended precision,
complex and integer arrays are refused, rather than silently downcast.

For group covariance difference \(E\), unit vectors give

\[
 \|\Delta V_r\|_F\le B\|E_{WW}\|_F,
 \qquad
 \|\Delta h_{1,r}'\|_F
 \le\sqrt B\|E_{Wh}-E_{WW}\mathbf1\|_2.
\]

The squared-offset change is exactly
\(E_{hh}-2\mathbf1^TE_{Wh}+\mathbf1^TE_{WW}\mathbf1\).
Using the host's SOS expression (equation 57), the total gap perturbation is at
most \(2\sqrt N\|\Delta h_1'\|_F+\tfrac12|\Delta\sum o_c^2|\).
The implementation rounds these bounds outward with integer square roots and
returns rational numerators and denominators. It protects all other fields,
including their dtypes.

The actual-source audit checks source equality, an exact signed permutation,
a changed coefficient, a changed angle word, six invalid dtype/shape cases,
and **16,384 covariance entries** against an independent Fraction rank-update
oracle. This certifies a coefficient perturbation bound under the unit-vector
contract. It does not replace the official raw-integral, eigenvector-matching,
or circuit checks, and it is not a Lean formalization.

## A concrete boundary for importing existing loader planners

We also ran the public recovery modules read-only, with source hashes and
explicit seven-bit arguments. The high-level family API assumes eight bits;
calling it unchanged would analyze a different angle convention.

All 15 actual transition tables have mixed low-monomial rank 15 over GF(2).
For slots 1–14, each incoming word's top bit XOR its next bit carries one of
the five low-address monomials with masks `3,5,6,9,10`, unchanged across the
transition. These are real contextual computation already available to reuse.
In the restricted cached-product model that uses only these promises, the
low-cache floor is 11 for the first slot and 6 for each later slot.

This does **not** prove the actual loaders are optimal. The public symbolic
recovery refuses every current loader because a product control retains other
incoming-word information. Its arbitrary-word model with only the top-bit
promise does not describe this richer chained context. We retain every refusal
and report the actual low-cache gap as `null`.

Nor may the top-bit patterns simply be erased as a harmless gauge choice.
Applying the public canonicalization changes **760 of 1,219** vector
projectors, with a maximum coordinate change **0.9808833**. A proposed
replanner must preserve the actual chained transitions and physical words, or
pay for their changed Hamiltonian and resource effects. That is the relevant
next compilation contract.

## Reproduce

From this directory, using the competition Python environment:

```sh
python audit_real_factorization.py
python covariance_certificate.py candidate_submission.npz --output covariance.json
python audit_loader_context.py --upstream /absolute/path/to/vqcc-tools
```

The last command requires the reviewed public commit
`cd4b30f6806b13096ab0d30946f38c8c9548dfa7`; it checks the imported module hashes
before execution. It copies only the pinned loader assets into a temporary
directory and emits a read-only report. Its upstream code remains separately
licensed Apache-2.0 and is not copied here. Exact source and result bindings are
in `real_factorization_audit.json` and `loader_context_audit.json`.
