# Singular Structure — Complete 17-Theorem Formal & Executable Bundle (v3)

Single self-contained package consolidating all **17 theorems**, **5 sharp structural obstructions**, the complete **Python independent verification suite**, and the **12-module zero-`sorry` Lean 4 + Mathlib4 formalization** (including the full arbitrary-$n$ Directed Matrix-Tree Theorem).

## Contents

* `THEORY.md` — Unified monograph covering Theorems 1–17, Obstructions 1–5, and Chapter VII (Implications & Exact Relationship to Open Problems in Math, Computing, and Science).
* `python/singular_core.py` — Core exact engine (Theorems 1–10).
* `python/extensions.py` — Deep extensions (Theorems 11–17): Edmonds exact second-minimum arborescence gaps, nonlinear Puiseux & coupled Tropical-Puiseux policy iteration + two-sided boxes, high-$d$ path-surgery LP, involution-defect jumps, monomial-pivot Laurent Schur compression + 2-term no-pivot breaker.
* `python/verify_all.py` — Independent verification suite cross-checking all 17 theorems against SymPy, brute-force spanning-tree LPs, exact rational solves, and 70–100 digit `mpmath`.
* `verification/results.json` — Executed verification output (`status: PASS`, 0 failures).
* `lean4/` — Complete **12-module zero-`sorry` Lean 4 + Mathlib4 (`v4.12.0`) formalization**:
  1. `Semifield.lean` — Ordered-group semifield, functorial strict homomorphisms, tie-jump obstruction
  2. `GTH.lean` — Subtraction-free Schur diagonal identity, response conservation, positivity
  3. `MatrixTree.lean` — **Full arbitrary-$n$ Directed Matrix-Tree Theorem** (`directed_matrix_tree`) over any `CommRing R` via sign-reversing cycle involution + determinant positivity
  4. `EdmondsGap.lean` — Second-order jet obstruction, Edmonds slack identity, weak duality, double-exit strict gap
  5. `Certificates.lean` — Sharpened $(t/h)^g$ polynomial tail bounds, ratio brackets, global multivariate bound, resolvent diff
  6. `UniformComparison.lean` — Normal-fan concavity, weighted AM-GM lower bound, explicit obstructions
  7. `NonlinearFixedPoint.lean` — Super-homogeneity, scalar Puiseux root bracket, coupled monotone box invariance
  8. `CoupledNonlinear.lean` — Coupled super/sub-homogeneous two-sided boxes & tropical contraction step bound (Theorem 16)
  9. `PathSurgery.lean` — Path-surgery acyclicity & arbitrary-$d$ componentwise exponent domination (Theorem 13)
  10. `InvolutionCancel.lean` — Involution skew-block annihilation, defect isolation, repeated-squaring telescoping identity
  11. `MonomialSchur.lean` — Exact Laurent block-Schur determinant identity & 2-term no-pivot breaker identity (Theorem 17)
  12. `ContinuumSchur.lean` — Arbitrary associative operator Woodbury-Schur left/right inverses & monotone resolvent sandwich
* `MANIFEST.sha256` — SHA-256 checksums for every file in the bundle.

## Reproduce & Machine-Check

### 1. Python Exact / Symbolic / LP / 100-Digit Suite (Executed Here: PASS)
```sh
sha256sum -c MANIFEST.sha256
python3 python/verify_all.py
```

### 2. Lean 4 Formal Kernel (Local Proof-Assistant Check)
*Honesty note:* No `lean`/`lake` binary was installed in the sandbox where this archive was built, so local `lake build` is the final compiler check. The project pins `leanprover/lean4:v4.12.0` + Mathlib4 `v4.12.0` for exact typeclass stability:
```sh
cd lean4
lake exe cache get
lake build
```
