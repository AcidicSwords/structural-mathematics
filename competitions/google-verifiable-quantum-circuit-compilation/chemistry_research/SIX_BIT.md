# Six-bit FeMoCo factorization and ANGLE circuits

The organizer accepted six-bit, five-bit and three-bit circuits on **192,128 shots each**. At six bits the best measured batch uses 484 qubits and 68,779 Toffolis, for a chemistry cost of **11,241,742,422.40**. At five bits the same physical construction costs **11,100,206,508.98**. Its large coefficient normalization leaves all three above the seven-bit public-size chemistry, whose December 2 version 4 costs **249,034,678.17**. Three bits are the minimum precision at which any passing factorization can exist. [Full organizer receipts](precision_official.json) · [Version 4 public source](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi/versions/4)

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
| Optimized carrier, separated endpoints | 4 | 2,226 | 68,779 | 484 | 11,241,742,422 |

¹ The batch-15 structured price multiplies the measured resource counts by the verified normalization. Batches three and four received the full organizer check. At fixed batch 15, separation saves 7,600 priced Toffolis in each pass. Searching every supported batch selected four at six bits. [Compiler trials and independent reference controls](six_bit_experiments.json) · [Initial batch-three verification](six_bit_official.json) · [Full width search and verification](precision_official.json)

Run these commands in the organizer runtime with the public `dfthcsos/submission.npz` of SHA-256 `33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec`. Both destinations are new directories. The generated factorization and circuit binaries can be regenerated locally.

```sh
OPENBLAS_NUM_THREADS=2 python coarse_basis.py --data /host source/dfthcsos/submission.npz six-reference
OPENBLAS_NUM_THREADS=2 python compile_pair_basis.py --data /host six-reference six-structured
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py six-structured
```

## Three bits are necessary and sufficient

With at most two word bits, every allowed Givens angle is an integer multiple of π/2. Each rotation is a signed coordinate permutation. Starting from a basis orbital, every tree can therefore produce only signed basis orbitals, so every physical square factor is diagonal. The block of the shifted FeMoCo target with off-diagonal pair indices on **both** axes has Frobenius norm **0.84566085507** Hartree. A diagonal factor contributes zero to this block. The scalar-identity shift terms also vanish there because the packed identity has support only on diagonal pair indices. The verifier’s 0.020 threshold excludes every such factorization, regardless of group, basis or copy count. Using the actual fixed shift strengthens the full diagonal-subspace distance to **1.92987947593** Hartree. [Lower-bound computation and data](precision_bounds.py) · [Numeric bounds](precision_bounds.json)

At three bits the star tree uses words 0, 1 and 2 for 0, π/4 and π/2. The same complete pair basis gives one-body error below 3 × 10⁻¹⁴ and two-body error **0.01988699727**. Its full three-bit receipt gives 283 qubits, 128,525 Toffolis and cost 12,283,056,781.50. This attains the minimum possible word width. [Three-bit acceptance](precision_official.json)

Increasing the width by a power-of-two rescaling of the words leaves these orbitals exactly the same. It changes the organizer’s state-preparation resource estimate and the persistent word space. Across all **311** word-width and batch choices that fit this endpoint compiler and the organizer’s 63-bit limit, five bits and batch four give the smallest qubit–Toffoli product. The full verifier confirms 480 qubits, 68,479 Toffolis and cost **11,100,206,508.98**. The optimum is specific to this factorization and compiler. [All tested widths](precision_bounds.json) · [Full organizer checks](precision_official.json)

```sh
OPENBLAS_NUM_THREADS=2 python precision_bounds.py --data /host source/dfthcsos/submission.npz
OPENBLAS_NUM_THREADS=2 python coarse_basis.py --data /host source/dfthcsos/submission.npz three-reference --bits 3
OPENBLAS_NUM_THREADS=2 python compile_pair_basis.py --data /host three-reference three-structured --batches 2
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py three-structured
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

## A priced transition with two mixed products

A separate `9 × 127 × 46` component passed **78,016** organizer shots with a rank-four rule on **all 1,219 addresses**, including every one-body address. At zero-based angle 72, the second bit of the update from angle 67 follows

```text
transition(bank, column) = h(bank) XOR l(column) XOR parity(H(bank) AND L(column)).
```

Here H and L return four-bit codes, AND operates bitwise and parity sums the bits modulo two. The address bank is the integer address divided by 16 and the column is its remainder. For two interactions, the identity `(a XOR d)(b XOR c) = ab XOR ac XOR bd XOR cd` leaves the desired cross terms ac and bd after pure-bank and pure-column terms enter the two lookup tables. Four interactions therefore use **two mixed Toffolis** once the endpoint functions are available. The compiler checks this identity on the complete table before checking every valid circuit address. [Paid-plane compiler](compile_paid_plane.py) · [Pinned codes and physical parameters](paid_plane_update.npz)

The source plane requires eight such products when factored on its own. The actual public final loader shares 22 word-product terms used by this plane with other outputs. Each of those 22 terms drives at least eight outputs. This explains why the standalone reduction has a smaller effect on the full bill. The checked complete component uses **3,771 forward loader Toffolis, 14,042 total Toffolis and 405 qubits**. At effective normalization **47.75007** it costs **271,555,145.08**. Its one-body and two-body errors are **0.01994362** and **0.01998696** Hartree. The retained public-size chemistry still costs less. [Independent full-verifier receipt](paid_plane_official.json)

The search weighted each starting angular mismatch by the incoming branch amplitude and by its contribution to the physical square factors. It alternated exact code assignments on 77 banks and 16 columns. At rank four, 357 of the original 1,143 two-body transition bits changed in the chosen rule. During training the code allowed two adjacent angle residues out of each period of four, then jointly refit all five final angles and the square coefficients. An independent fit and discrete one-body search enforced the same rule on the first 76 rows. The first 50 words retain their source values on every address. Two-body modifications occur only in the final batch. The earlier one-body batches preserve the public cache predicates. [Weighted relation search](fit_paid_relation.py)

```sh
OPENBLAS_NUM_THREADS=2 python fit_paid_relation.py --data /host source/dfthcsos/submission.npz --angle 72 --bit 1 --rank 4
OPENBLAS_NUM_THREADS=2 python compile_paid_plane.py --data /host source/dfthcsos/submission.npz optimized-loaders/dfthcsos paid-component
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py paid-component
```

## A sparse replacement inside the shared loader

At rank eight the weighted bank/column fit changes just 215 two-body addresses in bit 1 of angle 72. Toggling that bit alone preserves all 76 one-body rows, the other 74 angles and the public cache inputs. On the 1,143 two-body addresses the transition obeys an eight-term binary dot product with independent bank and column biases. Its four paired products apply to that restricted set. The full circuit also has to emit the original first 76 values.

With the integer table fixed, a rank-46 two-body fit reached **0.01990321** Hartree. A joint fit of the coefficients and native offsets recovered the original one-body basis at error **0.01999346**, with two-body error **0.01991946** and gap **4.09579814**. Rescaling the offsets and refitting the square coefficients under the fixed one-body contraction reduced the gap to **3.91494**. A final normalization descent used the directions `Δwᵣ oᵣ = 0` allowed by the measured two-body error boundary. The pinned float32 coefficient differences reconstruct a passing float64 factorization. [Complete measurements](six_bit_experiments.json) · [Pinned update and public feature coefficients](native_plane_update.npz)

The final public loader has 99 cached or directly available features and 123 shared word products. Its cached bank functions span 76 of the 77 bank indicators. After emitting the other 29 output columns, release the eight bank/column bridge qubits. One AND of two remaining features supplies the missing bank direction in a released qubit. A binary factorization of the complete replacement plane then needs seven mixed products. The first 14 loaders keep their published circuits. The updated family adds eight forward Toffolis, taking the full count from 3,304 to **3,312**. The last batch rises from 205 to 213. The complete local verifier accepted **78,016 shots**, **405 qubits**, **13,124 Toffolis**, effective normalization **47.17519577** and chemistry cost **250,746,544.05**. [Native circuit compiler](compile_native_plane.py) · [Official local result](native_plane_official.json)

The compressed update includes the published final-batch bank-generator, bridge and product coefficients. The compiler independently emits their reversible gates and checks every recovered word before writing the component. Goodpjw2008 published the symbolic load circuits and credited the input work in the notebook. [QCC Shorter Chemistry Loaders](https://www.kaggle.com/code/goodpjw2008/qcc-shorter-chemistry-loaders-lb-33-40544) · [Source notices](../structure_transport/NOTICE.md)

```sh
OPENBLAS_NUM_THREADS=2 python compile_native_plane.py --data /host source/dfthcsos/submission.npz optimized-loaders/dfthcsos native-component
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py native-component
```

The direct deletion experiment removed each of the 123 shared products in turn. For each affected output it chose a replacement XOR from the other paid products and the free features. The search enforced every original one-body word and prioritized two-body addresses by their incoming rotation amplitude and physical weight. It evaluated six priority orderings per angle and enumerated combinations of up to 12 binary basis directions per window. The best of the resulting 123 dictionaries came from removing product 98. It changes 1,941 words and has original-weight two-body error 0.12113726 Hartree. The entire projector span gives a lower bound of **0.07365754** Hartree on its two-body error for any weight refit. Every other constructed dictionary had a larger floor. Sixty rank-46 block sweeps on the best case reached 0.09885029. These bounds apply separately to the measured dictionaries. [Reconstruction and projection checker](native_deletion.py) · [Binary refit coefficients for all 123 cases](native_deletion_masks.npz) · [Measured errors](six_bit_experiments.json)

```sh
OPENBLAS_NUM_THREADS=2 python native_deletion.py --data /host source/dfthcsos/submission.npz --product 98 --loaders optimized-loaders/dfthcsos
```

## Exact orbital rank of the public groups

For a group, the 46 symmetric 76-by-76 physical square factors are slices of a tensor `T = Σ_b u_b ⊗ u_b ⊗ w_b`. Restrict the copy index to five integer linear combinations of these slices, giving matrices A₀ through A₄. The exterior flattening sends `x ⊗ v` to `Σ_j A_j x ⊗ (e_j ∧ v)` from ℝ⁷⁶ ⊗ Λ²ℝ⁵ to ℝ⁷⁶ ⊗ Λ³ℝ⁵. Both dimensions are 760. For a single atom its orbital matrix has rank one, and wedging with a nonzero five-vector has rank `choose(4,2) = 6`. A dictionary of B atoms therefore gives matrix rank at most 6B. [Exterior flattenings of tensors, Landsberg and Ottaviani](https://theoryofcomputing.org/articles/v011a011/)

Every entry is algebraic. Treat the submitted weights as the exact dyadic rationals stored in the archive and the rotations as elements of ℚ(ζ₁₂₈). Reducing modulo 65,537 sends ζ₁₂₈ to 13,987, which satisfies `13,987⁶⁴ = −1` in that field. The decoder computes cosine as `(ζʷ + ζ⁻ʷ)/2` and sine as `(ζʷ − ζ⁻ʷ)/(2ζ³²)`. A nonzero determinant after this substitution certifies a nonzero determinant before reduction. All 18 determinants, covering every group in the original source and version 4, are nonzero. Thus each group requires at least `ceil(760/6) = 127` orbital atoms. The published factorization supplies 127. [Exact decoder and elimination](dictionary_rank.py) · [All determinants and slice coefficients](dictionary_rank.json)

The same lower bound holds when the individual group Gram matrix is preserved with a different copy count or different square factors. Its column space equals the span of those factors, so each of the five tested matrices must still lie in the new orbital span. For approximate refits, five orthonormal copy combinations bound the factor-space error from below by the Frobenius norm of the singular-value tail after index 6B, divided by √6. At B = 126, the largest such lower bound among the version 4 groups is only 2.13 × 10⁻⁷. The exact certificate leaves room for numerical approximations. Molecular two-body error is evaluated on the sum of group Grams. [Groupwise perturbation margins](dictionary_rank.json)

There is a complementary restriction when the global orbital set stays fixed and the group assignments can change. The 1,143-by-1,143 Gram matrix of the orbital projectors has nonzero determinant modulo 65,537 in both releases. Its entries are `(uᵢᵀuⱼ)²`. The projectors are therefore linearly independent and the coefficient matrix expressing the full two-body Hamiltonian in this pool is unique. In version 4, at least 72,007 unordered pairs have a certified nonzero coefficient and must occur together in some group. Nine groups of 126 can cover at most 70,875 pairs, including arrangements with repeated atoms. Every original group also has a connected graph of nonzero coefficients. If each atom can occur only once, each connected component must stay together. The original grouping is then physically determined up to permutation at the published group sizes. [Finite-field Gram determinants and pair counts](dictionary_rank.json)

```sh
OPENBLAS_NUM_THREADS=2 python dictionary_rank.py source/dfthcsos/submission.npz
```

## Resource-neutral changes to version 4

Version 4 changes 426 public words, all in angles 15 through 24, and replaces exactly three circuit files. All eight ways of combining the old and new versions of those three files recover reversible word tables at 3,304 forward Toffolis. The six mixed choices alter the cumulative word carried into later batches and have two-body errors above 2.8 Hartree at version 4 weights. A rank-45 block fit on the actual new geometry reached 0.02034876 Hartree after 250 sweeps. A separate greedy search removed physically low-impact projectors across all nine groups. The resulting 124-per-group dictionary had an unrestricted projector-span floor of 0.01943418. At 120 per group the constructed dictionary's floor was 0.02856104. [Version 4 measurements](v4_experiments.json)

Reciprocal copy scaling offers an exact one-body invariance. Multiply square factor xᵢ by √tᵢ and its native offset oᵢ by 1/√tᵢ. Their product is fixed. Keeping the gap additionally requires `Σ oᵢ²/tᵢ = Σ oᵢ²`. With δᵢ = tᵢ − 1 the squared two-body error is the quadratic `||D||² + 2aᵀδ + δᵀBδ`, where aᵢ = xᵢᵀDxᵢ and Bᵢⱼ = (xᵢᵀxⱼ)² in packed matrix coordinates. The gap equality implies `Σ oᵢ²δᵢ ≥ 0` by convexity of the reciprocal. At fixed gap the column normalization has a supporting linear function obtained from the signs of the starting identity coefficients. Minimizing that linear function over the error ellipsoid and half-space bounds the achievable improvement. For version 4 the estimated upper bounds are 0.0000242641 on λ₂ and **10.75 chemistry cost units** at the published gate and qubit counts. [Calculation](copy_scale_bound.py) · [Numerical result](v4_experiments.json)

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
