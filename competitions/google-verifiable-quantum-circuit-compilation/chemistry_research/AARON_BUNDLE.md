# FeMoCo chemistry on Aaron Flouro’s 33.62172 release

The organizer’s full chemistry verifier accepted the fitted component at **244,313,545.68935582** across 78,016 shots with its default empty salt. The public parent cost 244,318,102.78399584. The 4,557.09464 reduction comes from the square coefficients and their native identity offsets. The exact Clifford rewrite also removes 121,489 CNOTs across the 15 loaders. The organizer charges both components 405 qubits and 12,872 Toffolis. [Source dataset](https://www.kaggle.com/datasets/aaronflouro/vqcc-33-62172-bundle) · [Verifier output and per-loader hashes](aaron_experiments.json)

| Quantity | Public parent | Fitted component |
| --- | ---: | ---: |
| Effective normalization | 46.8656444045446 | 46.8647702524679 |
| One-body Frobenius error, Ha | 0.0199999500244 | 0.0199999920004 |
| Two-body Frobenius error, Ha | 0.0199997619422 | 0.0199999993000 |
| Gap, Ha | 3.914899000625 | 3.914898025003 |
| ANGLE Toffolis per pass | 3,225 | 3,225 |
| CNOTs over the ANGLE family | 537,422 | 415,933 |

## Source and attribution

Aaron Flouro’s Apache-2.0 bundle corresponds to Kaggle submission **59261581**, public score **33.62172**. The source archive SHA-256 is `8ad8ecbd7ce0f61abeaaae849d93c7ce86a9a7ac509bf2d6f2321f3eca1a5d01`. Its chemistry parameter SHA-256 is `9868aa694cf6d3145ddeb2a1976e61725595bfbf69957fc1a2d5d1aed2020f2c`. The dataset’s accompanying `NOTICE.txt` credits Flouro’s 69-relation table, the Team ThemBones lineage, and goodpjw2008’s public dead-word block synthesis. Flouro added the piggybacked-hi4, d=3 three-point and progressive loader compilers, the window-invariance search and a native-weight solve. Preserve the original notice and Apache license when redistributing the bundle. The changes here fit two arrays and resynthesize affine operations in the 15 published binaries. [Source and notice](https://www.kaggle.com/datasets/aaronflouro/vqcc-33-62172-bundle)

## Build and verify

From this directory, run the builder on the extracted public `dfthcsos` directory. `--data` names the organizer folder containing `kickmix` and `verifiers`. The builder checks the source and patch hashes, reconstructs the two arrays, proves equivalence for each selected affine rewrite and checks all 16 output hashes. A clean Linux build reproduced the 16 files of the verified candidate byte for byte. [Builder](aaron_refit.py) · [Lossless parameter patch](aaron_refit.npz) · [Build and verifier receipt](aaron_experiments.json)

```sh
python aaron_refit.py --data /host public/dfthcsos fitted/dfthcsos
OPENBLAS_NUM_THREADS=1 PYTHONPATH=/host/kickmix:/host/verifiers \
  python /host/verifiers/dfthcsos/verify.py fitted/dfthcsos
```

The final `submission.npz` SHA-256 is `1e31f586e825a5b489ff681e4a1f1e54de24d98b9a11bc1cb78b102f8ad16adc`. The organizer’s component digest is `8aef8a30f9c39f39b7de4907aababe1a58fad8bb7deac3abc3f515199eaa0635`.

## Fitting the physical factors

Each group has 127 orbital projectors and 45 square factors. Let $P_b=u_bu_b^T$, $X_c=\sum_b w_{bc} P_b$ and $o_c=B_c-\sum_b w_{bc}$, where $B$ is the stored `H2_I`. With $o$ fixed, an update satisfying $\Delta w\,o=0$ preserves the contraction that enters the one-body Hamiltonian and preserves the gap. The code projects the normalization gradient into that subspace, accounting for small native identity coefficients. The two-body residual squared is a quartic along two chosen weight directions. Evaluating its five Gram coefficients makes it cheap to test the size of a cost-reducing step and correct its two-body error. [Pair-space input construction](rank_bounds.py) · [Tangent and quartic optimizer](aaron_fit.py)

At the fixed native offset, the two-body normalization obeys $\lambda_2\geq\|o\|^2/4$ by the triangle inequality on each column. The optimizer reached 268.51011046678946 against the bound 268.5101104551427. The public parent has 268.52045766279497. A second optimization varies the 405 identity amplitudes at fixed two-body factors. It differentiates the matched one-body eigensystem and takes steps on the exact one-body-error and gap surfaces. Numerical searches can land on neighboring feasible parameters across linear algebra libraries. The patch reconstructs the reported candidate exactly. [Native offset optimizer](aaron_offsets.py)

```sh
OPENBLAS_NUM_THREADS=1 python aaron_fit.py --data /host public/dfthcsos/submission.npz weights.npz
OPENBLAS_NUM_THREADS=1 python aaron_offsets.py --data /host weights.npz fitted-parameters.npz
```

## What the paid searches established

* Replaying all 1,219 address rows forwards and backwards recovered **1,246 words** that differ from the reference NPZ, spread over **520 rows**. The largest orbital discrepancy after minimizing over the sign of each row was $3.35\times10^{-16}$. The squared Hamiltonian uses the row projectors. The reference NPZ and actual circuits therefore agree physically to machine precision.
* Source output products span 1,682 direct writes across 15 loaders. For a live split, a projectively equivalent angle has word $w$, $-w$ or either of these plus 64. Subtree inputs with amplitude zero may use any word. For low bit $b>0$, the XOR of adjacent bit planes of $w\mathbin{\mathrm{xor}}(-w)$ equals one only for $v_2(w)=b-1$. Constraining those plane differences across every live address eliminates all single-product deletions from the original feature sets except the last two boot-cache products. The screen fixes the incoming word table and tests the remaining native products as a linear feature basis. A joint change of the incoming representation can change those conditions.
* At fixed seven-bit orbitals, 100 cyclic PSD rank fits per group yielded 19.583 mHa at 45 copies and 20.556 mHa at 44 copies, against a 20 mHa cap. With 44 copies, moving 320 selected seven-bit words and reoptimizing the factors reached **20.531 mHa**. Reducing the preparation cost by the associated 78 Toffolis still requires further physical improvements. The recorded searches give attainable residuals for those trials. [Rank and word-edit measurements](aaron_experiments.json)

## Unpriced sign-gauge construction

Adding 64 to an angle flips the signs of both outgoing subtree amplitudes. On this tree the subset patterns giving every leaf the same final sign form a 32-dimensional binary space. Slot 3 can carry the same extra predicate in each of the 15 five-word windows. All 15 loaders already compute the cubic address function $a_0a_1a_2$. The physical row gauge permits exchanging it for $a_0a_3$ across the sequence. Requiring a boot window that could save one gate forces at least **ten changes** in the sign pattern between successive windows for either eligible boot layout. The bound was obtained by binary parity constraints on every leaf and a switch variable at each window boundary. A two-direction loader still has to decode both cache contexts at those boundaries. This construction has no measured gate saving and the verified component uses the source angle schedule. [Mask profiles, optimal switch counts and scope](aaron_experiments.json)
