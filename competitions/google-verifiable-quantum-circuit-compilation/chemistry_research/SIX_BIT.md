# Six-bit FeMoCo factorization and ANGLE circuits

The organizer accepted a six-bit component on all **192,128** verification shots. It uses 478 qubits, 70,499 Toffolis and an effective normalization of 337.70105. Its chemistry cost is **11,380,026,274.70**. The retained seven-bit component costs **249,035,835.69**. The six-bit result demonstrates how to build a passing coarse representation and how to compile its structure. The competitive component remains the seven-bit one. [Full organizer receipt](six_bit_official.json) · [Measured experiments](six_bit_experiments.json)

The 35.16799 public leader observed on December 2, 2026 corresponds to a conditional chemistry target of about 213.439 million with the other components held at the locally compared costs. On the public `9 × 127 × 46` geometry, six-bit words and batches of five cost 6,200 Toffolis before ANGLE and 400 total qubits under the organizer's resource model. At the published normalization of 46.91054 the forward loader would have to fit within **2,587 Toffolis** to reach that chemistry target. [Organizer’s task and scoring definitions](https://arxiv.org/html/2610.23832v2)

## A physically complete coarse representation

Let `pack(X)` list the lower triangle of a real symmetric matrix and multiply its off-diagonal entries by √2. This preserves the Frobenius inner product. The shifted two-body target becomes a symmetric matrix H acting on 2,926 orbital-pair coordinates. A physical square factor Xₖ contributes `pack(Xₖ) pack(Xₖ)ᵀ` to the two-body reconstruction. Its native offset oₖ contributes oₖ Xₖ to the one-body contraction. The program obtains H and the shifts from the packaged FCIDUMP and the organizer’s loader. [DFTHC/SOS notation and spectrum amplification](https://arxiv.org/html/2502.15882v1)

Prescribe a one-body matrix M, write d = pack(h₀ − M), and let q be the squared norm of all native offsets. An orthogonal change among the copies can put the entire offset into its first coordinate. The first packed factor is then d/√q. The remaining factors must approximate

```text
K = H − ddᵀ/q.
```

Without a dictionary restriction, the exact minimum squared two-body error at m additional factors is the sum of the squares of all negative eigenvalues of K and all positive eigenvalues after its largest m. A factorization of the retained positive eigenvalues attains the bound. The gap g fixes `q = 2[g − γ − Σ(|λᵢ| − λᵢ)]`, where λᵢ are the eigenvalues of M and γ is the organizer's fixed energy constant. The construction uses a diagonal M, so the computational basis gives exact one-body eigenvectors.

For a chosen negative eigenvalue limit τ, the condition K ≥ −τI is equivalent to `dᵀ(H + τI)⁻¹d ≤ q` whenever H + τI is positive definite. Optimizing the diagonal of M gives a convex quadratic with the one-sided penalty `4 Σ max(−λᵢ,0)`. At τ = 0.016 the resulting gap is 22.56829 Hartree. The carrier and 319 remaining positive modes attain a two-body error of **0.01988699727** Hartree. With 318 remaining modes the minimum is 0.02001056 for this particular M and q. [Carrier construction and copy rotations](coarse_basis.py)

The 2,926 projectors onto eᵢ and (eᵢ+eⱼ)/√2, for j < i, span the entire space of real symmetric 76-by-76 matrices. The coefficient of the pair projector is 2Xᵢⱼ and the coefficient of eᵢeᵢᵀ is 2Xᵢᵢ − ΣⱼXᵢⱼ. A star tree prepares these orbitals with angles 0, π/4 and π/2. Their six-bit words are 0, 8 and 16. Forty orthogonal copy-mixing steps lowered the two-body normalization from 3,134.03 to 2,533.81 while preserving the reconstructed Hamiltonians in exact arithmetic.

## How the compiler prices the endpoints

The two nonzero coordinates of each pair determine its complete star-tree word row. After separating the pairs containing site zero and the diagonal entries, partition the other pairs into products of dyadic index intervals. The compiler orders 87 such blocks, including the fixed one-body rows, so every block starts at an address divisible by its size. Within a block every complete word update is the XOR of a function of the first endpoint and a function of the second endpoint. The compiler checks this equality on every table entry, then loads each function under the block's common prefix control. [Circuit builder](compile_pair_basis.py)

| Circuit family | Batch | Forward ANGLE Toffolis | Total Toffolis | Qubits | Chemistry cost |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original six-bit spectral control, ordinary QROM | 15 | 9,289 | 87,514 | 550 | 119,144,087,020 |
| Optimized carrier, ordinary QROM | 15 | 9,289 | 82,905 | 550 | 15,398,408,069 |
| Optimized carrier, separated endpoints | 15 | 1,689 | 67,705 | 550 | 12,575,227,288¹ |
| Optimized carrier, separated endpoints | 3 | 3,086 | 70,499 | 478 | 11,380,026,275 |

¹ The batch-15 structured price multiplies the measured resource counts by the verified normalization. The batch-3 result received the full organizer check. The compiler trial checks every address forward and backward before selecting a batch. At fixed batch 15, separation saves 7,600 priced Toffolis in each pass. The smaller batch wins on total score by reducing persistent word qubits. [Compiler trials and independent reference controls](six_bit_experiments.json) · [Selected full verification](six_bit_official.json)

Run these commands in the organizer runtime with the public `dfthcsos/submission.npz` of SHA-256 `33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec`. Both destinations are new directories. The generated factorization and circuit binaries can be regenerated locally.

```sh
OPENBLAS_NUM_THREADS=2 python coarse_basis.py --data /host source/dfthcsos/submission.npz six-reference
OPENBLAS_NUM_THREADS=2 python compile_pair_basis.py --data /host six-reference six-structured
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py six-structured
```

## What the compact six-bit searches resolved

The organizer trainer optimizes continuous DFTHC parameters. The competition verifier decodes finite words for both Hamiltonians. A public QAT implementation optimizes weights after rounding and freezing the geometry. The experiment here trains the rotation words and weights jointly against the actual shifted two-body Gram matrix. It periodically snaps the words and evaluates the physical error. The listed compact results each use 10,000 GPU steps and a float64 organizer-side decode. [Official training kit](https://www.kaggle.com/datasets/sohier/verifiable-circuit-compilation-starter-kit) · [Public fixed-geometry QAT](https://github.com/MaricelPS/verifiable-quantum-compilation/blob/main/chemistry/src/qat.py) · [Training and float64 check](six_bit_fit.py)

| `9 × 127 × 46` geometry | Integer H2 error | After 180 weight sweeps | Fixed projector-span lower bound |
| --- | ---: | ---: | ---: |
| Published tree, jointly trained | 0.06767452 | 0.06695343 | 0.04352538 |
| New balanced tree, jointly trained | 0.06996943 | 0.06959595 | 0.05210656 |

For a fixed tree and a target orbital, a backward traversal finds the exact closest grid orbital in projective overlap. For child projections a and b, choose the grid rotation closest to atan2(b,a) and pass its overlap to the parent. Each internal child can flip its sign, so choosing its maximum magnitude suffices. The loss `a²+b² − (a cos θ+b sin θ)²` telescopes over a merge tree. A weighted merge search reduced the pretraining H2 error after weight fitting from 0.43282 to 0.34750 for the balanced tree used here. Joint training on the published tree ultimately gave the smaller error. [Tree selection and exact nearest-grid encoding](tree_geometry.py)

An independent integer search on a compact trained state reached 0.06682203. Matching pursuit then considered coarse residual eigenvectors and several thousand correlated perturbations per group. Increasing the number of orbitals per group to 159, 223 and 287 gave measured H2 errors of 0.04900225, 0.03830691 and 0.03173958. The corresponding projector-span floors were 0.02820892, 0.01694639 and 0.00831959. These are bounds for those particular dictionaries. They allow arbitrary square factors inside the full span. The measured fits also obey the per-group rank restriction. [Recorded experiments](six_bit_experiments.json)

```sh
OPENBLAS_NUM_THREADS=2 python six_bit_fit.py prepare --data /host source/dfthcsos/submission.npz train-inputs.npz
python six_bit_fit.py fit train-inputs.npz trained-words.npz --device cuda
OPENBLAS_NUM_THREADS=2 python six_bit_fit.py check --data /host source/dfthcsos/submission.npz trained-words.npz
OPENBLAS_NUM_THREADS=2 python tree_geometry.py --data /host source/dfthcsos/submission.npz --tree balanced --save balanced.npz
```

The training bundle can move from the organizer environment to a machine with PyTorch. To train the alternate tree, pass `--geometry balanced.npz` to the preparation command and select a fresh output path. Floating-point optimizers and GPU libraries can change the final fit.

## An exactly separated bit at the public dimensions

A seven-bit `9 × 127 × 46` component passed all **78,016** organizer shots after forcing the low bit of angle 17 across all 1,143 two-body addresses to equal `h(address >> 4) XOR l(address & 15)`. The other bits of that angle can vary. The fitted word table and weights give one-body error **0.01995231**, two-body error **0.01999642** and effective normalization **47.48320**. The complete corrected family uses 4,437 forward loader Toffolis, 15,374 total Toffolis and 405 qubits. Its actual chemistry cost is **295,652,707.53**, above the retained 249.036 million. [Full organizer receipt](parity_plane_official.json)

To obtain the geometry, fit each binary bank and column indicator by weighted alternating sign updates on the source words. For a constrained bit p, train each angle on the affine sublattice `2z + p`, jointly optimizing integer words and continuous square coefficients. A float64 block refit brought H2 to 0.01995041. Three finite-coordinate sweeps on the one-body rows changed 210 entries and restored H1. Changing the native offset norm at fixed one-body contraction, followed by copy rotations, lowered the effective normalization from 48.50192 to 47.48320. The pinned update encodes small coefficient differences in binary16 and 906 sparse word edits. The generated full component uses float64 coefficients. [Compressed update](parity_plane_update.npz)

The published circuit uses each incoming word's bit 5 XOR bit 6 as workspace. The compiler plants the original value of that predicate in each changed physical word. A tree sign change preserves each orbital projector and its low bit. The compiler checks the new bit-plane law, corrects the word deltas using shared sparse address indicators or bank functions, and checks both traversal directions. The ungauged reference adapters failed the reverse traversal. [Projective transformation](../leaderboard_run/projective_words.py) · [Compiler](compile_parity_plane.py)

The public generator already implements all five low *transition* bits of each regular batch with its existing address features. Its product-output mask has zero entries in these columns. The new *absolute* bit law adds a physical constraint, and the checked circuit pays for its adapter. A direct test on a priced column required `bit1(word[72]) XOR bit1(word[67])` to separate by bank and column. The allowed words form adjacent pairs modulo four. With the other geometry held fixed, 120 unrestricted weight sweeps gave H2 error **0.02042483**, above the physical threshold. [Source notebook and generator](https://www.kaggle.com/code/ozertuu/google-quantum-ai-vqcc-33-40544-sota-apex) · [Compact experiments](six_bit_experiments.json)

```sh
OPENBLAS_NUM_THREADS=2 python compile_parity_plane.py --data /host source/dfthcsos/submission.npz optimized-loaders/dfthcsos parity-component
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py parity-component
```

The `optimized-loaders/dfthcsos` directory contains the 15 published KMB files used by the retained entry. The original public parameter archive supplies the baseline coefficients.

## Exact transfer between angle lattices

For a source word bₜ choose sₜ = 0 on even words and sₜ = ±1 on odd words. Every odd n gives six-bit words (bₜ+n sₜ)/2 modulo 64. On the source tree each orbital coordinate contains at most seven sine or cosine factors. Every entry of its rank-one projector P(n) is therefore a trigonometric polynomial in nπ/64 of degree at most 14. On the 64 odd sample points, discrete Fourier interpolation recovers P(0) exactly. Applied to all 1,143 physical source projectors, the maximum entrywise discrepancy was **2.11 × 10⁻¹⁵**. [Transport implementation](angle_transport.py) · [Numeric verification and interpolation coefficients](six_bit_transport.json)

Local symmetric interpolation approximates the same identity with fewer rows. With a fixed-one-body interior weight refinement, two sampled projectors per source atom gave H2 error 0.12682475. Four gave 0.02108641, six gave **0.01993110**, and eight gave 0.01991522. The six-row weights on the symmetric pairs at distances 1, 3 and 5 are 1.171875, −0.1953125 and 0.0234375. A separate one-body repair with an additional square per group passed the organizer's physical word checks at `9 × 762 × 47`. Its one-body error was 0.01994036, its two-body error was 0.01999700, and its effective normalization was 1,041.79. The full circuit check above belongs to the complete pair basis.

```sh
OPENBLAS_NUM_THREADS=2 python angle_transport.py --data /host source/dfthcsos/submission.npz
```

## Boundaries for cheaper endpoint dictionaries

A compact design can split the orbital coordinates into two sets and use vectors of the form `cos(θᵢⱼ) lᵢ ⊕ sin(θᵢⱼ) rⱼ`. Its internal words depend on separate address fields and the root supplies one mixing angle. If there are a left templates and b right templates per group, the left and right blocks of every physical square have ranks at most a and b. For any positive semidefinite D and rank-s symmetric X, apply `Tr(Z)² ≤ s ||Z||²_F` to Z = D¹ᐟ² X D¹ᐟ² and sum across all physical squares. The resulting linear witness on H, divided by its Frobenius norm, bounds the error of every admissible factorization. A separate singular-value tail bound uses the rows of H on each orbital block. [Witnesses and resource budgets](endpoint_bounds.py) · [Numerical certificates](endpoint_bounds.json)

On the contiguous 38|38 cut, the 8-by-8 endpoint design has H2 error **at least 0.05291**, even with arbitrarily many groups and copies. An alternating-site cut at 32 groups and 12 copies has a row-rank bound of 0.0043, and the congruence search returned zero for that cut. A continuous fit from clustered published square factors reached 0.82032 after 4,500 steps, starting at 2.67725. This run measures one initialization. The absolute resource budget of this shape permits 3,620 forward ANGLE Toffolis at the universal normalization floor and batch five.

For atoms supported on at most two original sites, each atom covers at most one off-diagonal pair coordinate. A nonzero two-body coupling between two different such coordinates requires both coordinates in the same group. Even if a compiler covers the largest target entries first, a passing representation must cover at least **2,528 distinct coordinates and 514,466 unordered pairs of co-occurring coordinates**. Thus 32 groups need at least 180 such atoms per group. For the canonical positive pair basis, the exact map D from packed factors to coefficients also gives `4 λ₂ ≥ ||D Ĥ Dᵀ||₁,entry`. A bounded entrywise witness against the organizer's 0.020 error ball gives **λ₂ ≥ 349.99375** for that basis. These constraints explain why a much cheaper endpoint loader can coexist with a high overall cost.

```sh
OPENBLAS_NUM_THREADS=2 python endpoint_bounds.py --data /host --full source/dfthcsos/submission.npz
```
