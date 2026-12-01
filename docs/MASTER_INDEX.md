# Master research index

The archive is organized by mathematical carrier and development responsibility, rather than conflating every theory with the engineering framework. Source files retain original wording and proof IDs; this index and `registry.json` are navigation, not replacement mathematical authority.

| Family | Location | Main result | Role |
|---|---|---|---|
| Original CRC/RGM | `archive/CRC_RGM_Complete_Research_Handoff_v0_5r.zip` in full distribution; `docs/ORIGINAL_HANDOFF.md` | Original source, renderer and cumulative grammar-machine engineering | Historical ancestry; three internal ZIP hashes checked, not full source audit |
| AC.01–06, PS.01–04 | `research/reconstructed/AC_and_positive.md` | precision completion, fixed divisor, rational series, GTH leading pairs, uniform positive limits | Reconstructed mathematical bridge; earlier original archives unavailable |
| IG.01–10 | `research/implicit_asymptotic_geometry/math/01_theory.md` | occurrence-flow Newton geometry, entropy, optimal bounds, signed cancellation and hardness | Exact original archive; written proofs, local SMT and exact references |
| GS.01–17 | `research/singular_structure_final_v3/THEORY.md` | Gemini singular structure, second gaps, weighted candidates, multiscale/continuum | Exact original archive; original claims not blanket accepted |
| AU.A/B/C/W/S | `research/singular_structure_audit/README.md` | two implementation defects, alternate factorization, weighted contraction and spectral cluster | Exact original audit source and targeted evidence |
| RR.01–09 | `research/relational_reconstruction/math/THEORY.md` | valued lattice horizon, defect ideals, all-prime collapse, aggregate computation | Exact original archive; core dependency of SC and RS |
| SC.01–10 | `research/spectral_certificates/math/THEORY.md` | critical value, active normal, spectral witnesses, observable lasso, perturbation | Exact original archive; source of inherited reference and starter |
| RS.01–06 | `math/THEORY.md` | exact switching uncertainty graph, sharp robust radius, linear transfer | New research, checked reference; highest priority formalization |
| OR.01–03 | `math/THEORY.md` | global homogeneous reconstruction and source-bound vertex proof | New research, checked reference; fixed alphabet output-sensitive |

### Recommended mathematical order

1. RR.01 → RR.05 → RR.09 → SC.01: fundamental finite invariant lattice.
2. SC.02 → SC.03: critical value, spectral word and exact oracle normal.
3. RS.01 → RS.02 → RS.03 → RS.04 → RS.05: actual uncertainty, port graph, exact worst transient and sharp radius.
4. OR.01 → OR.02 → OR.03: full implicit spectral geometry.
5. Read SC.05–08, RR.02–04/06–08 and AC bridge for arithmetic and observable extensions.
6. Read IG.01–10 independently for positive arithmetic circuit geometry and entropy. Then PS/Gemini/Audit for singular physical and nonlinear applications. Their carriers are not the same as valued matrix products; every transfer must be checked.

### Historical audit constraints

`GS` is an index namespace for Gemini's numbered Theorems 1–17; grouped source sections retain shared proof ranges. `AU` indexes the audit findings. Neither converts a claim to proved status. Mandatory known defects: floating-point path surgery false admission (AU.A), negative exponent dual omission (AU.B), monomial-pivot wall is algorithm-specific (AU.C), involution cancellation is block-specific (AU.B), and uncompiled Lean coverage. Original bytes remain preserved; repair in a successor. The available historical engineering handoff is preserved, but the intermediate consolidated engineering project and renderer releases were not recovered. See `PROOF_STATUS.md`.

### How to navigate

`python tools/catalog.py list` prints IDs and titles. `python tools/catalog.py show OR.03` prints the exact source range. `python tools/catalog.py verify` checks file digests, source ranges, ID uniqueness and registered dependency targets. `docs/dependencies.tsv` distinguishes source-reported dependencies, new proof dependencies and cross-family context links; context does not license a theorem transfer. `formal/Blueprint.md` defines the ordered Lean obligations. `docs/sources.json` binds the exact archived source bytes. The new exact tests and benchmarks are in `evidence/`; historical results remain under the source edition's own directory.

### Finite-rank operator successor

| Family | Location | Main result | Role |
|---|---|---|---|
| FI.01–08 | `math/INTERFACES.md` | Exact return operator algebra, finite-rank compilation, error-count rate/finite budget, probe-rank equivalence, trace detector horizon and semisimple rates | New written proofs, exact reference and source-bound certificates; Lean uncompiled |

Recommended next order: RR.01 / SC.01 → RS.01 → FI.01–02 → FI.03–04 → FI.05–06 → FI.07–08. FI.05 is a general algebraic equivalence rather than a special-purpose perturbation rule. FI.01 retains full operator correlations; FI.04 is a cheaper specialization for entry minima, not a replacement for FI.06's full trace contract.

### Final operator-compression successor

| Family | Location | Main result | Role |
|---|---|---|---|
| OC.01–07 | `math/COMPRESSION.md` | Intrinsic dual chart, exact generator optimum, rank-metric lifting, universal stress alphabets, direct compilation, finite anisotropic hull, decidability boundary, all-prime law | Final written theory, scoped exact checks and serialized certificates; uncompiled Lean |

Read FI.05 → OC.01 → OC.02 → OC.03 first. OC.04–05 cover general full-rank anisotropic lattices with explicit finite search, not a scalable optimizer. OC.06 is a written decidability reduction. OC.07 has a sharp all-prime rank-one optimum and unresolved general-k optimum. These extend the prior theory without modifying its original proof records. The final theorem register and machine formalization ledger contain 85 records. `tools/preflight.py` is the reproducible handoff gate.
