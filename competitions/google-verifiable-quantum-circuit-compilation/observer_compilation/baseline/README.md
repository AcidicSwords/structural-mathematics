# Fresh replay of the retained chemistry baseline

The retained v6 chemistry component was rebuilt from the public Flouro
source and the repository's parameter patch, then passed one fresh full
organizer verification. **All 16 rebuilt files are byte-identical to v6.**
The official data, runtime and verifier checks also passed before execution:
17 files match the pinned hashes in the existing v6 and normalization-floor
receipts, including the complete FCIDUMP and fixed shifts.

This is a reproducibility result, not an additional optimization or a new
Kaggle score. Earlier receipts remain unchanged.

| Measurement | Fresh full replay |
| --- | ---: |
| Organizer chemistry cost | **244,313,545.68935588** |
| Effective normalization | 46.864770252467956 |
| Total Toffolis | **12,872** |
| Total priced qubits | **405** |
| Forward ANGLE Toffolis | 3,225 |
| Verified shots | **78,016** |
| Word bits / batch size / loaders | 7 / 5 / 15 |
| Rebuild time | 59.47 seconds |
| Full verifier time | 25.21 seconds |

The retained receipt reported `244313545.68935582`. The fresh floating-point
result differs by `5.960464477539063e-08`, or
`2.4396782670076675e-16` relative. All discrete fields and the organizer
submission digest match exactly. Both one-body and two-body errors remain
below the 20 mHa limit. The receipt records the individual floating metric
differences instead of describing the scores as bit-identical.

The run used the original v6 salt
`structural-mathematics-local-replay-2026-12-02`, the full 64 shots per
address, and no seed override. The organizer therefore derived the
measurement seed from the submission digest and that salt.

## Files and source bindings

- [chemistry_v6_replay.json](chemistry_v6_replay.json) contains the raw
  organizer result, all source/runtime/data/output hashes, absolute input and
  output paths, environment, salt, and comparison with retained evidence.
- [chemistry_v6_replay.py](chemistry_v6_replay.py) verifies the pinned data,
  invokes the existing `aaron_refit.py` builder, checks all output hashes,
  and runs the unmodified organizer verifier.
- The unchanged original baseline is recorded in
  [priced_portfolio_v6.json](../../leaderboard_run/evidence/priced_portfolio_v6.json).

The rebuilt component is at
`/workspace/scratch/281fe25db30b/downloads/rebuilt-v6/dfthcsos`.
Its parameter NPZ hash is
`1e31f586e825a5b489ff681e4a1f1e54de24d98b9a11bc1cb78b102f8ad16adc`.
The organizer submission digest is
`8aef8a30f9c39f39b7de4907aababe1a58fad8bb7deac3abc3f515199eaa0635`.

The complete reference FCIDUMP has 128,128,348 bytes and SHA-256
`e5a48af746fd075026dec9e8f5df2d363802a121e8c53af9a0b984bde695e1bd`.
The fixed-shift NPZ hash is
`7b7facf63fe35a9d9d3d00787ffdb700c863fa845fe4724d7f7c54778151cd87`.
The loaded official Kickmix binary hash is
`c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e`.

## Reproduction

Use a new output directory. The builder refuses to overwrite an existing
component. Python 3.13 is required by this pinned Kickmix binary. The fresh
run used Python 3.13.5, NumPy 2.2.4, SciPy 1.15.3, zlib 1.3.1, and one
OpenBLAS thread.

```bash
OPENBLAS_NUM_THREADS=1 /usr/bin/python3.13 \
  competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/baseline/chemistry_v6_replay.py \
  --data /workspace/scratch/281fe25db30b/downloads/official-data \
  --source /workspace/scratch/281fe25db30b/downloads/flouro/extracted/dfthcsos \
  --destination /tmp/fresh-v6-chemistry \
  --receipt /tmp/fresh-v6-chemistry-replay.json
```

No shot reduction, new circuit change, parameter fitting or leaderboard
submission is performed by this script.
