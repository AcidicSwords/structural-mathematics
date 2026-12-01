# Lean workbench (not yet compiled)

Inherited pinned SC toolchain: Lean v4.19.0 and mathlib tag v4.19.0. `SpectralCertificates/Core.lean` is the inherited uncompiled local starter; `Robust.lean` adds uncompiled local rank-one, potential, threshold and homogenization lemmas. This package intentionally does not assert the full universal theorems in Lean via placeholders or axioms. See `Blueprint.md` for theorem-level formalization sequence and exact mathematical obligations. The original historical project under research/spectral_certificates/formal is unchanged; Gemini's separate v4.12.0 project remains under its source directory.

From this directory, with elan/Lake installed:

```
lake update
lake exe cache get
lake build
```

Store `lake-manifest.json` after successful dependency resolution, the Lean version and mathlib commit, complete build log, and an exact theorem/axiom audit. Do not confuse code without explicit `sorry` with a successful compile. No Lean execution occurred here. This is a starter and formalization blueprint, not the completed formal proof library.
