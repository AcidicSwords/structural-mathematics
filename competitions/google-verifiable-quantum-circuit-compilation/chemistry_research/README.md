# FeMoCo factorization and resource experiments

The organizer’s chemistry verifier accepted the released weights on the published 15 optimized angle loaders. The chemistry cost fell from 249,035,835.81753036 to **249,035,835.68716118**. Both use 405 qubits and 13,108 Toffolis. This 0.13037 reduction is smaller than one displayed portfolio-score digit. The [full local verification receipt](official_local.json) contains the errors, resource counts and circuit-set digest.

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

The shifted FeMoCo two-body target is a symmetric matrix on 2,926 unordered orbital pairs. The off-diagonal pair coordinates carry a factor of √2 so the matrix Frobenius norm equals the organizer’s four-index norm. Each of the `R C` factors contributes one positive-semidefinite outer product. Keeping the largest positive eigenvalues gives the best possible Frobenius approximation at each rank. For a prescribed projector span, the residual outside that span adds in quadrature.

| Search space | Largest excluded rank | Minimum error there (Hartree) | Next rank and minimum error |
| --- | ---: | ---: | --- |
| All positive-semidefinite factors | 289 | 0.0201873081093 | 290, 0.0198584258132 |
| Span of the current 1,143 decoded projectors | 303 | 0.0200535639662 | 304, 0.0198407030013 |

These give necessary rank conditions for the 0.020 threshold. Locality of the nine dictionaries, one-body accuracy, normalization and circuit costs impose further constraints. The [rank report](rank_bounds.json) gives eigensystem residuals for the float64 calculation. The original 9 × 46 factorization has 414 factors.

## Trading precision for a simpler angle table

At the input to each tree rotation, the magnitude of its parent amplitude determines how strongly an angular error moves the decoded orbital. The [angle experiment](simplify_angles.py) rounds odd words upward to the next even word on small-amplitude two-body branches. It retains every one-body word and refits both the two-body factors and identity offsets. The offset contraction fixes a chosen one-body Hamiltonian. Each group then takes the leading positive eigenmodes of the remaining projected two-body residual, subject to that contraction.

With an entering-amplitude threshold of 0.003, this clears the least-significant bits of **1,509 originally live two-body words**. The organizer’s physical evaluation gives errors 0.01999632451 and 0.01999465959 Hartree, gap 3.91489810, and effective normalization 47.46581568. [Physical evaluation receipt](even_words.json)

```sh
OPENBLAS_NUM_THREADS=2 python simplify_angles.py --data /host source/dfthcsos/submission.npz --threshold .003 --output rounded-physics.npz
```

The output of this experiment is a physically accepted word table and weights. A lower-cost circuit family that loads this changed table is an open compiler task. Dropping the file beside the published loaders evaluates the words those loaders actually emit.
