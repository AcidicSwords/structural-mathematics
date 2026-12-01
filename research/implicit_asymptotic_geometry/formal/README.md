# Formal verification status

## What was executed

All `.smt2` files here were run on the installed Z3 4.13.3 shared library and returned `unsat` for their counterexample formulas. They are complete SMT-LIB scripts. The local scripts quantify over arbitrary reals by declaring free real constants and disproving a violation of the relevant premises/conclusion. The 17 `global_rate_*.smt2` scripts encode fixed actual circuits with arbitrary real weights w>=1 and arbitrary hypograph node variables. Unsatisfiability excludes every counterexample direction for that fixed source; it is not a finite collection of sampled rays. The hypograph translation is justified by induction in IG.01. The exact rational flow checker independently establishes optimality using an attained dual direction. It does not call Z3 or trust a floating-point solver. `src/replay.py` replays 27 stored source/query certificates (rate or entropy constant intervals). The source definitions are in the record, so a result cannot be transferred to a changed circuit without rechecking.

```sh
python formal/replay_smt.py
python src/replay.py
```

The Z3 library is trusted here. No separate LFSC/Alethe/Lean proof-object checker was run. The machine-checked local gate inequalities plus the written finite induction are not the same as a kernel-checked proof of that general induction. The global rate SMT scripts certify fixed-source lower gaps; upper sharpness is supplied by the exact dual weight certificate, not by those UNSAT scripts alone.

## What remains written, not fully machine checked

- The general finite-DAG projection completeness proof and LP existence/strong-duality step (IG.01–02).
- Logarithmic AM–GM, entropy perspective concavity, leading-face limit, minimax and compactness exhaustion (IG.03–04).
- The proofs of interval arithmetic, including real analytic series bounds. Their actual exact rational outputs and numerical regression checks passed, but their general implementation soundness has not been certified in a proof assistant.
- The aligned occurrence-pairing proof, complexity reductions, signed support necessity/amplitude argument and Kronecker general proof (IG.05–09), and the full quantified coupling characterization and piecewise-affine geometric selection (IG.10). Local signed multiplication and common-edit identities are machine checked; the global proofs remain written.

Lean, Lake and Mathlib were unavailable in the execution environment, and direct network access for installation was unavailable. No Lean build or theorem-kernel check is claimed. See ROADMAP priority 1 for the exact planned formalization order. The goal is a pinned no-sorry proof development with verified extraction or independent proof replay, not a decorative Lean file that has never been compiled.
