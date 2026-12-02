# FeMoCo factorization and resource experiments

The current verified component costs **244,313,545.68936** on the organizer’s chemistry metric. It refits Aaron Flouro’s 33.62172 bundle and removes 121,489 CNOTs. Its score improvement over that source is 4,557.09464 at 405 qubits and 12,872 Toffolis. A clean Linux build reproduced all 16 files byte for byte. [Attribution, fitting method, measured limits and rebuild instructions](AARON_BUNDLE.md)

The newer V4 fixed-H1 fit costs **249,034,677.98899922**, 0.18175 below its public source. The organizer also accepted a physically identical reordering of 608 rows at the original price and a 306-row nonlinear reordering for two additional forward Toffolis. The address study gives exact GF(2) restrictions on reusing the 15 native loaders. [V4 results, code and measured limits](ADDRESS_RELABEL.md)

The organizer’s chemistry verifier accepted the released weights on the published 15 optimized angle loaders. The chemistry cost fell from 249,035,835.81753036 to **249,035,835.68716118**. Both use 405 qubits and 13,108 Toffolis. This 0.13037 reduction is smaller than one displayed portfolio-score digit. The [full local verification receipt](official_local.json) contains the errors, resource counts and circuit-set digest.

The later public version 4 passed at **249,034,678.1707479** with the same priced circuit counts. Its 426 word edits and new square coefficients are the newer comparison point. The reproducible candidates below pin their stated source releases. [Version 4 dataset](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi/versions/4) · [Comparison and rank studies](v4_experiments.json)

The coarse-angle study proves that three rotation bits are necessary and sufficient for a passing FeMoCo component. It includes an exact transfer from seven-bit projectors and a compiler that removes 81.8% of the six-bit reference loader's priced gates at fixed batch size. Its best six-bit chemistry cost is 11.24 billion. Five bits give the lowest cost for that physical construction and compiler at 11.10 billion. [Constructions, experiments and reproduction commands](SIX_BIT.md)

A compact seven-bit experiment reduced one priced transition plane from eight standalone mixed products to two across all 1,219 addresses. It passed the full verifier at a chemistry cost of 271,555,145.08. A second fit changed exactly 215 words in one bit and kept the first 14 loaders. Its native final loader and fitted normalization bring the complete cost to **250,746,544.05**, 0.687% above its seven-bit source. [Paid transition and circuit measurements](SIX_BIT.md#a-priced-transition-with-two-mixed-products) · [Native compiler and receipt](SIX_BIT.md#a-sparse-replacement-inside-the-shared-loader)

## Rebuild the checked component

From this directory, create a new component directory with the standard-library command below. The builder reads the [published loader archive](../structure_transport/outputs/chemistry_candidate.zip), replaces two named arrays with the pinned [weight update](weight_update.npz) and checks the final SHA-256. The other arrays and all 15 loaders come from the published source. The [upstream attribution and license notices](../structure_transport/NOTICE.md) apply to the inputs.

```sh
python materialize.py /path/to/new/dfthcsos
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py /path/to/new/dfthcsos
```

The new `submission.npz` has SHA-256 `5dcc040397c2f2645232591147081eb4732fd75692a41d23455da20f71a9df43`. The complete competition ZIP also requires inverse-square-root and DQI circuits.

## Observable preserved by the update

For group `r`, let `w_r` contain the basis coefficients, `o_r` contain the native identity offsets and `P_r` contain the decoded orbital projectors as rows. The one-body Hamiltonian depends on the weights through the contraction `P_rᵀ w_r o_r`. The energy gap also depends on the squared norms of the offsets. The update keeps each `o_r` and `w_r o_r` fixed to floating-point precision. This gives a search over the two-body error and normalization without changing the one-body Hamiltonian in exact arithmetic.

Write `D` for the initial two-body residual, `K_rs = P_r P_sᵀ` and `Δ_r = w′_r w′_rᵀ − w_r w_rᵀ`. The exact squared Frobenius objective on this family is

```text
||D||² + 2 Σ_r ⟨P_r D P_rᵀ, Δ_r⟩ + Σ_rs ⟨Δ_r, K_rs Δ_s K_sr⟩.
```

The [refit implementation](fit_weights.py) projects normalization descent onto the fixed contractions and the tangent to the residual boundary. It adjusts the step along the residual gradient and checks the nonlinear objective. This is a finite numerical optimization on these data. The protected observation follows from matrix algebra. For fresh experiments with the organizer’s Linux runtime, use the public source parameters with SHA-256 `33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec`. Floating-point solver and BLAS choices can vary the final coefficients. The published weight update pins the checked output.

```sh
OPENBLAS_NUM_THREADS=2 python fit_weights.py --data /host source/dfthcsos/submission.npz new-weights.npz
python rank_bounds.py --data /host source/dfthcsos/submission.npz
```

## How far the rank can fall

Each of the nine public groups **needs exactly 127 orbital atoms** to preserve its own two-body Gram matrix. This applies to both the original geometry and the December 2 version 4. The certificate uses the true seven-bit Givens angles and the submitted binary floating-point weights in exact finite-field arithmetic. It allows arbitrary replacement orbitals and any number of square factors for each group. Moving a contribution between groups or accepting physical error changes the question. [Dictionary proof and approximation margins](SIX_BIT.md#exact-orbital-rank-of-the-public-groups) · [Nonzero determinants for both releases](dictionary_rank.json)

The shifted FeMoCo two-body target is a symmetric matrix on 2,926 unordered orbital pairs. The off-diagonal pair coordinates carry a factor of √2 so the matrix Frobenius norm equals the organizer’s four-index norm. Each of the `R C` factors contributes one positive-semidefinite outer product. Keeping the largest positive eigenvalues gives the best possible Frobenius approximation at each rank. For a prescribed projector span, the residual outside that span adds in quadrature.

| Search space | Largest excluded rank | Minimum error there (Hartree) | Next rank and minimum error |
| --- | ---: | ---: | --- |
| All positive-semidefinite factors | 289 | 0.0201873081093 | 290, 0.0198584258132 |
| Span of the current 1,143 decoded projectors | 303 | 0.0200535639662 | 304, 0.0198407030013 |

These give necessary rank conditions for the 0.020 threshold. Locality of the nine dictionaries, one-body accuracy, normalization and circuit costs impose further constraints. The [rank report](rank_bounds.json) gives eigensystem residuals for the float64 calculation. The original 9 × 46 factorization has 414 factors.

The address compiler naturally splits each index into a bank of 16 and a four-bit column. Removing an entire aligned bank from a dictionary would preserve the low address bits. There are 63 full banks contained in individual two-body dictionaries. For each, projecting the target onto the span of all surviving projectors gives a lower bound on the two-body error for every possible refit of those weights. The smallest among all 63 is 0.02070029 Hartree. Even a single such removal exceeds the threshold with the remaining public projectors. Run `rank_bounds.py` with `--check-aligned-banks` to reproduce the per-group minima.

## Trading precision for a simpler angle table

At the input to each tree rotation, the magnitude of its parent amplitude determines how strongly an angular error moves the decoded orbital. The [angle experiment](simplify_angles.py) rounds odd words upward to the next even word on small-amplitude two-body branches. It retains every one-body word and refits both the two-body factors and identity offsets. The offset contraction fixes a chosen one-body Hamiltonian. Each group then takes the leading positive eigenmodes of the remaining projected two-body residual, subject to that contraction.

With an entering-amplitude threshold of 0.003, this clears the least-significant bits of **1,509 originally live two-body words**. The organizer’s physical evaluation gives errors 0.01999632451 and 0.01999465959 Hartree, gap 3.91489810, and effective normalization 47.46581568. [Physical evaluation receipt](even_words.json)

```sh
OPENBLAS_NUM_THREADS=2 python simplify_angles.py --data /host source/dfthcsos/submission.npz --threshold .003 --output rounded-physics.npz
```

Rounding the same odd words downward changes only the least-significant bit. The 15 original circuits can therefore retain their existing high-bit controls. The [banked correction compiler](compile_even_words.py) factors each changed output plane into functions of the high address bits and the four low address bits. Two terms `H₁L₁ + H₂L₂` need one Toffoli because `(H₁ + L₂)(H₂ + L₁)` differs from their sum by the separate bank function `H₁H₂` and column function `L₁L₂`. Here the additions are XORs. The compiler builds both monomial bases once per changed batch and releases temporary qubits by measurement with phase correction.

| Loader for the downward-rounded table | ANGLE Toffolis per pass | Total Toffolis | Qubits | Chemistry cost |
| --- | ---: | ---: | ---: | ---: |
| Published loaders with a reference QROM correction | 12,392 | 31,284 | 405 | 601,349,999.7374 |
| Published loaders with a banked correction | 5,005 | 16,510 | 405 | 317,359,944.2419 |

The banked candidate passed all 78,016 organizer shots with errors of 0.01999535541 and 0.01999496940 Hartree. The retained entry at the top of this page still costs 249,035,835.6872. [Full banked-circuit receipt](even_down_compiled.json)

```sh
OPENBLAS_NUM_THREADS=2 python simplify_angles.py --data /host source/dfthcsos/submission.npz --mode even-down --threshold .003 --sweeps 115 --output rounded-down.npz
python compile_even_words.py --data /host new/dfthcsos rounded-down.npz banked/dfthcsos
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py banked/dfthcsos
```

`new/dfthcsos` is the component built by `materialize.py` above. Both its 1,219-address source table and all 15 loaders are used. The build checks every loaded word and its reverse traversal before writing the component. The organizer verifier then performs its full independently seeded shot check.

## Sharing a basis between two square factors

Two noncommuting real symmetric matrices can share a nonorthogonal rank-one dictionary when a signed sum `T = sA + tB` is positive definite, with `s,t ∈ {−1,+1}`. Whiten `T` to the identity and diagonalize `T⁻¹ᐟ² (sA) T⁻¹ᐟ²`. In that basis the whitened `tB` has complementary eigenvalues. Multiplication by `T¹ᐟ²` and normalization of each column produce one common set of orbital projectors. Each signed matrix is recovered by applying its own 76 real weights. The original identity offsets can travel with the recovered factors, preserving both Hamiltonians and the energy gap in exact arithmetic.

The [matching and reconstruction experiment](pair_dictionaries.py) finds a definite pencil for every one of 207 disjoint pairs among the source’s 414 matrices. The largest matrix reconstruction error was below `5e-15` in Frobenius norm. The two-body normalization fell from 270.04516421 to 270.03748513. At seven-bit precision the organizer’s preparation and Givens estimate falls from 6,500 to 5,156 Toffolis, while the address table grows from 1,219 to 15,808 vectors. Direct seven-bit rounding gives one-body and two-body errors of 0.53058 and 0.15439 Hartree. The construction supplies a continuous change of representation. Its measured rounded form exceeds the 0.020-Hartree accuracy limits.

```sh
OPENBLAS_NUM_THREADS=2 python pair_dictionaries.py --data /host source/dfthcsos/submission.npz --check-rounded --output paired-continuous.npz
```
