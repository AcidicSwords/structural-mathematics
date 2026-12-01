# Mathematical contract index

The supplied handoff contains 85 records. The separately registered successor adds 10, for 95 indexed records. The active project has 294 named Lean theorems mapped to 39 records. A fresh Lean environment rechecked 1268 compiled library declarations. Four named theorems replay one retained finite certificate directly from JSON.

Each source link opens the versioned written statement and proof. The named Lean links open the checked proofs. Each declaration’s exact elaborated hypotheses, axioms and project dependencies appear in the [proof ledger](workbench_ledger.json). Written dependency and context relationships retain their original labels in the [source dependency table](dependencies.tsv).

10 entries have checked principal mathematical statements under the inputs specified below. “Partial” identifies a local lemma, a subtheorem or a finite instance. “Source only” records a written or historical item with no mapped Lean theorem in this workbench. The immutable release ledger retains its original status. New source records are bound in [the successor registry](successor_registry.json); their prerequisite edges are in [the active dependency table](workbench_dependencies.tsv). [Definitions](DEFINITIONS.md) · [Proof history](PROOF_HISTORY.md)

## IG

### IG.01 · Occurrence-flow representation of implicit Newton polytopes

**Source only.** Formalize the occurrence-flow polytope and both inclusions in its Newton-polytope projection.

[Written statement and proof, lines 11–34](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L11-L34)

### IG.02 · Sharp uniform rate by compact linear programming

**Source only.** Derive the sharp uniform rate from the compact optimization problem with its domain and feasibility hypotheses.

[Written statement and proof, lines 35–74](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L35-L74)
Registered prerequisites include IG.01.

### IG.03 · Entropy retains the finite-scale magnitude discarded by tropicalization

**Source only.** Connect the entropy representation with finite-scale magnitudes at the stated boundary cases.

[Written statement and proof, lines 75–109](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L75-L109)
Registered prerequisites include IG.01.

### IG.04 · Optimal finite-scale constant for a prescribed uniform rate

**Source only.** Prove the optimum and the sharp constant at a prescribed rate from the original positive-circuit semantics.

[Written statement and proof, lines 110–160](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L110-L160)
Registered prerequisites include IG.02, IG.03.

### IG.05 · Tractable comparison of two implicit circuits with aligned topology

**Source only.** Formalize the aligned-topology comparison algorithm and its stated complexity model.

[Written statement and proof, lines 161–179](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L161-L179)
Registered prerequisites include IG.01, IG.02.

### IG.06 · Exact hardness boundary: global implicit comparison is coNP-complete

**Source only.** Prove both the complexity upper bound and the reduction used for hardness.

[Written statement and proof, lines 180–206](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L180-L206)
Registered prerequisites include IG.01, IG.02, IG.05.

### IG.07 · Linear-size lifting of positive rational expressions

**Source only.** Give the lifting construction and prove both semantic preservation and the stated representation-size bound.

[Written statement and proof, lines 207–216](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L207-L216)

### IG.08 · Signed residuals: a complete multivariate limit criterion and a restricted exact cancellation algorithm

**Source only.** State the multivariate signed limit criterion and prove the algorithm only on its specified cancellation class.

[Written statement and proof, lines 217–249](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L217-L249)
Registered prerequisites include IG.02, IG.07.

### IG.09 · Signed cancellation barrier: general valuation is at least as hard as identity testing

**Source only.** Formalize the identity-testing reduction with its input representation and precise output.

[Written statement and proof, lines 250–265](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L250-L265)
Registered prerequisites include IG.08.

### IG.10 · Exact coupling characterization for two fully implicit positive circuits

**Source only.** Prove the two directions of the coupling criterion for fully implicit positive circuits.

[Written statement and proof, lines 266–299](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L266-L299)
Registered prerequisites include IG.01, IG.02, IG.03, IG.04, IG.05, IG.06.

## RR

### RR.01 · Finite intrinsic reconstruction lattice

**Partial.** The strict rank horizon is proved on the generated free local module. Derive that module and its integral action from the original reconstruction input and bind the acquired generators to actual words.

[Written statement and proof, lines 9–16](../research/relational_reconstruction/math/THEORY.md?plain=1#L9-L16)
Checked proofs include [span_invariant](../formal/SpectralCertificates/Core.lean#L14) · [run_mem](../formal/SpectralCertificates/Core.lean#L28) · [run_append](../formal/SpectralCertificates/Horizon.lean#L22) · [layer_mono](../formal/SpectralCertificates/Horizon.lean#L28) · [step_mem](../formal/SpectralCertificates/Horizon.lean#L35) · [top_of_plateau](../formal/SpectralCertificates/Horizon.lean#L45) · [field_horizon](../formal/SpectralCertificates/Horizon.lean#L59) · [local_horizon](../formal/SpectralCertificates/Horizon.lean#L88).

### RR.02 · All contextual interactions are powers of one ideal

**Source only.** Prove the equality of all contextual interaction ideals with the indicated powers.

[Written statement and proof, lines 17–39](../research/relational_reconstruction/math/THEORY.md?plain=1#L17-L39)
Registered prerequisites include RR.01.

### RR.03 · Exact interaction degree and reconstruction

**Source only.** Derive exact interaction degree and reconstruction from the stated ideals, including vanishing cases.

[Written statement and proof, lines 40–56](../research/relational_reconstruction/math/THEORY.md?plain=1#L40-L56)
Registered prerequisites include RR.01, RR.02.

### RR.04 · One integer classifies all prime-relative interaction collapse

**Source only.** Construct the integer invariant and prove its equivalence with collapse for each prime.

[Written statement and proof, lines 57–64](../research/relational_reconstruction/math/THEORY.md?plain=1#L57-L64)
Registered prerequisites include RR.02.

### RR.05 · Exact worst-product valuation slope from a finite lattice horizon

**Source only.** Move from finite lattice acquisition to the universal worst-product valuation slope and prove attainment as stated.

[Written statement and proof, lines 65–108](../research/relational_reconstruction/math/THEORY.md?plain=1#L65-L108)
Registered prerequisites include RR.01, RR.02.

### RR.06 · The entire valuation profile is eventually affine-periodic (finite residue)

**Source only.** Construct the finite residue state evolution and prove the eventual affine-periodicity statement.

[Written statement and proof, lines 109–124](../research/relational_reconstruction/math/THEORY.md?plain=1#L109-L124)
Registered prerequisites include RR.01, RR.05.

### RR.07 · Aggregate the full permutation space through a finite symmetric coefficient chart

**Source only.** Prove that the symmetric coefficient chart aggregates exactly the permutation statistic in the source.

[Written statement and proof, lines 125–145](../research/relational_reconstruction/math/THEORY.md?plain=1#L125-L145)

### RR.08 · Boundaries of reconstruction and complexity

**Source only.** Formalize the stated reconstruction and complexity boundaries with their distinct input models.

[Written statement and proof, lines 146–152](../research/relational_reconstruction/math/THEORY.md?plain=1#L146-L152)
Registered prerequisites include RR.02, RR.03, RR.05, RR.07.

### RR.09 · Joint rate polyhedron and the sharp finite intercept

**Partial.** Derive the joint rate region and attained sharp intercept. The checked convex-combination inequality is one scalar step.

[Written statement and proof, lines 153–177](../research/relational_reconstruction/math/THEORY.md?plain=1#L153-L177)
Registered prerequisites include RR.01, RR.05.
Checked proofs include [convex_bound](../formal/SpectralCertificates/Core.lean#L77).

## SC

### SC.01 · Finite lattice horizon and critical value (inherited RR, restated)

**Partial.** Construct the bounded normalized orbit lattice. Relate the rank horizon to the source critical value, sharp intercept and the real-rate extension.

[Written statement and proof, lines 20–31](../research/spectral_certificates/math/THEORY.md?plain=1#L20-L31)
Checked proofs include [span_invariant](../formal/SpectralCertificates/Core.lean#L14) · [run_mem](../formal/SpectralCertificates/Core.lean#L28) · [dimension_plateau](../formal/SpectralCertificates/Core.lean#L37) · [run_append](../formal/SpectralCertificates/Horizon.lean#L22) · [layer_mono](../formal/SpectralCertificates/Horizon.lean#L28) · [step_mem](../formal/SpectralCertificates/Horizon.lean#L35) · [top_of_plateau](../formal/SpectralCertificates/Horizon.lean#L45) · [field_horizon](../formal/SpectralCertificates/Horizon.lean#L59) · [local_horizon](../formal/SpectralCertificates/Horizon.lean#L88).

### SC.02 · Finite spectral half-spaces and the critical excess function

**Source only.** Prove the short spectral witness and all finite half-space and critical-excess conclusions under the non-Archimedean hypotheses.

[Written statement and proof, lines 32–51](../research/spectral_certificates/math/THEORY.md?plain=1#L32-L51)
Registered prerequisites include SC.01.

### SC.03 · Exact critical value, supporting inequality and attaining-word certificate

**Partial.** Acquire the active supporting inequality and attaining word from the input and prove the exact critical-value certificate.

[Written statement and proof, lines 52–65](../research/spectral_certificates/math/THEORY.md?plain=1#L52-L65)
Registered prerequisites include SC.01, SC.02.
Checked proofs include [inactive_cannot_win](../formal/SpectralCertificates/Core.lean#L60) · [matching_bounds](../formal/SpectralCertificates/Core.lean#L66) · [separates](../formal/SpectralCertificates/Core.lean#L70).

### SC.04 · Trace-only separation and the small-characteristic obstruction

**Source only.** Establish the complete trace-separation criterion and verify its small-characteristic obstruction.

[Written statement and proof, lines 66–75](../research/spectral_certificates/math/THEORY.md?plain=1#L66-L75)
Registered prerequisites include SC.02, SC.03.

### SC.05 · One prime-independent count-graded chart

**Source only.** Construct the count-graded chart and justify prime-independent reuse, including its degree bounds.

[Written statement and proof, lines 76–96](../research/spectral_certificates/math/THEORY.md?plain=1#L76-L96)
Registered prerequisites include SC.02, SC.04.

### SC.06 · Simultaneous integral envelope, exact denominator without factoring

**Source only.** Prove simultaneous integral-envelope acquisition and the exact denominator conclusion.

[Written statement and proof, lines 97–107](../research/spectral_certificates/math/THEORY.md?plain=1#L97-L107)
Registered prerequisites include SC.01.

### SC.07 · Observable rate and sharp finite scalar intercept

**Source only.** Build the observable reduction and derive the attained sharp scalar intercept.

[Written statement and proof, lines 108–117](../research/spectral_certificates/math/THEORY.md?plain=1#L108-L117)
Registered prerequisites include SC.01, SC.02.

### SC.08 · Observable lasso witness and bounded repetition window

**Partial.** Construct the actual observable lasso and prove the bounded repetition window. The checked arithmetic inequality assumes its input estimates.

[Written statement and proof, lines 118–131](../research/spectral_certificates/math/THEORY.md?plain=1#L118-L131)
Registered prerequisites include SC.03, SC.07.
Checked proofs include [block_violation](../formal/SpectralCertificates/Core.lean#L84).

### SC.09 · Exact perturbation transfer and local constancy of the rate region

**Partial.** Derive the valuation comparison premises from actual perturbations, with the threshold and locality hypotheses.

[Written statement and proof, lines 132–149](../research/spectral_certificates/math/THEORY.md?plain=1#L132-L149)
Registered prerequisites include SC.02, SC.03.
Checked proofs include [threshold_conserved](../formal/SpectralCertificates/Core.lean#L96).

### SC.10 · Limits and next research problem

**Source only.** Keep the stated limits and research questions separate from theorems used as premises.

[Written statement and proof, lines 150–153](../research/spectral_certificates/math/THEORY.md?plain=1#L150-L153)
Registered prerequisites include SC.03, SC.09.

## GS

### GS.01 · Theorem 1 (Functorial Reparameterization & Tie-Separation)

**Source only.** Formalize functorial reparameterization and the assumptions used for tie separation.

[Written statement and proof, lines 9–17](../research/singular_structure_final_v3/THEORY.md?plain=1#L9-L17)

### GS.02 · Theorem 2 (Strong-Markov Subtraction-Free Edge Sensitivity)

**Source only.** Derive subtraction-free edge sensitivity from the stated positive-system assumptions.

[Written statement and proof, lines 20–24](../research/singular_structure_final_v3/THEORY.md?plain=1#L20-L24)

### GS.03 · Theorems 3 & 11 (Edmonds Slack Identity & Exact Polynomial-Time Second-Minimum Gaps $g_D, g_N$)

**Partial.** Include the signed-cost qualification and exact dual conditions in AU.B before a global Edmonds proof.

[Written statement and proof, lines 28–37](../research/singular_structure_final_v3/THEORY.md?plain=1#L28-L37)
Checked proofs include [restore_signed_cost](../formal/SpectralCertificates/HistoricalCorrections.lean#L52) · [signed_gap_invariant](../formal/SpectralCertificates/HistoricalCorrections.lean#L58).

### GS.11 · Theorems 3 & 11 (Edmonds Slack Identity & Exact Polynomial-Time Second-Minimum Gaps $g_D, g_N$)

**Partial.** Prove the second-minimum gap and complexity claims, including exact signed-cost handling covered by AU.B.

[Written statement and proof, lines 28–37](../research/singular_structure_final_v3/THEORY.md?plain=1#L28-L37)
Checked proofs include [restore_signed_cost](../formal/SpectralCertificates/HistoricalCorrections.lean#L52) · [signed_gap_invariant](../formal/SpectralCertificates/HistoricalCorrections.lean#L58).

### GS.04 · Theorems 4 & 5 (`LexLead` Reconstruction, Exact $\delta^*$, & Global Constant $C_{\text{global}}$)

**Source only.** Prove lexicographic leading reconstruction, preserving ties and cancellations allowed by the source.

[Written statement and proof, lines 40–45](../research/singular_structure_final_v3/THEORY.md?plain=1#L40-L45)

### GS.05 · Theorems 4 & 5 (`LexLead` Reconstruction, Exact $\delta^*$, & Global Constant $C_{\text{global}}$)

**Source only.** Derive the claimed exponent and global constant from certified leading data.

[Written statement and proof, lines 40–45](../research/singular_structure_final_v3/THEORY.md?plain=1#L40-L45)

### GS.06 · Theorem 6 (Multivariate Conical Finite-Range Wedge Certificate)

**Source only.** Formalize the cone, finite range and all inequalities in the wedge certificate.

[Written statement and proof, lines 46–49](../research/singular_structure_final_v3/THEORY.md?plain=1#L46-L49)

### GS.13 · Theorem 13 (Polynomial-Time $O(n m d)$ Graph Path-Surgery Domination in Arbitrary Dimension $d$)

**Partial.** The exact AU.A counterexample is proved in Lean. An exact feasible-flow checker and a general conditional domination proof remain.

[Written statement and proof, lines 50–56](../research/singular_structure_final_v3/THEORY.md?plain=1#L50-L56)
Checked proofs include [no_path_mass](../formal/SpectralCertificates/HistoricalCorrections.lean#L10) · [pathGain_curve](../formal/SpectralCertificates/HistoricalCorrections.lean#L19) · [pathGain_unbounded](../formal/SpectralCertificates/HistoricalCorrections.lean#L32).

### GS.07 · Theorem 7 (Positive Resolvent Jump)

**Source only.** Derive the positive resolvent jump with its matrix and scaling hypotheses.

[Written statement and proof, lines 59–61](../research/singular_structure_final_v3/THEORY.md?plain=1#L59-L61)

### GS.08 · Theorems 8 & 9 (Two-Sided Unimodular Jumps vs. Repeated-Squaring Exponential Breaker)

**Source only.** Formalize the two-sided unimodular jump statement on the specified representation.

[Written statement and proof, lines 62–64](../research/singular_structure_final_v3/THEORY.md?plain=1#L62-L64)

### GS.09 · Theorems 8 & 9 (Two-Sided Unimodular Jumps vs. Repeated-Squaring Exponential Breaker)

**Source only.** Formalize the repeated-squaring breaker and the exact algorithmic claim it restricts.

[Written statement and proof, lines 62–64](../research/singular_structure_final_v3/THEORY.md?plain=1#L62-L64)

### GS.14 · Theorem 14 (Involution-Defect Isolation)

**Partial.** An explicit off-diagonal invertible example is kernel-checked. Prove the qualified eigenspace-block statement of the source.

[Written statement and proof, lines 65–69](../research/singular_structure_final_v3/THEORY.md?plain=1#L65-L69)
Checked proofs include [involution_breaker](../formal/SpectralCertificates/HistoricalCorrections.lean#L66).

### GS.10 · Theorem 10 (Hahn 4-Level Transseries & Zero-Exponential Global Arrhenius Certificate)

**Source only.** Formalize the transseries ordering and the zero-exponential certificate in its stated scope.

[Written statement and proof, lines 72–74](../research/singular_structure_final_v3/THEORY.md?plain=1#L72-L74)

### GS.12 · Theorem 12 (Nonlinear Positive Puiseux & Coupled Monotone Box Invariance)

**Source only.** Derive the coupled invariant box and nonlinear positive Puiseux bounds.

[Written statement and proof, lines 75–79](../research/singular_structure_final_v3/THEORY.md?plain=1#L75-L79)

### GS.15 · Theorem 15 (Continuum Operator Woodbury-Schur Splitting & Monotone Resolvent Sandwich)

**Source only.** Prove the continuum resolvent sandwich with explicit domain, invertibility and order hypotheses.

[Written statement and proof, lines 80–85](../research/singular_structure_final_v3/THEORY.md?plain=1#L80-L85)

### GS.16 · Theorem 16 (Automatic Coupled Nonlinear Tropical-Puiseux Contraction & Two-Sided Boxes)

**Source only.** Formalize the nonlinear contraction and two-sided box claims, with the weighted extension isolated in AU.W.

[Written statement and proof, lines 88–98](../research/singular_structure_final_v3/THEORY.md?plain=1#L88-L98)

### GS.17 · Theorem 17 (Monomial-Pivot Laurent Schur Compression & Two-Term No-Pivot Obstruction)

**Source only.** Qualify the two-term obstruction by the representation and pivot algorithm. AU.C gives an alternate factorization.

[Written statement and proof, lines 99–105](../research/singular_structure_final_v3/THEORY.md?plain=1#L99-L105)

## AU

### AU.A · exact counterexample to Python path-surgery admission

**Partial.** The exact divergent family for every positive exponent, its unboundedness and the incompatible flow inequalities are proved. The platform-dependent numerical admission was reproduced separately. General exact path-certificate soundness remains to be checked.

[Written statement and proof, lines 17–30](../research/singular_structure_audit/README.md?plain=1#L17-L30)
Checked proofs include [no_path_mass](../formal/SpectralCertificates/HistoricalCorrections.lean#L10) · [pathGain_curve](../formal/SpectralCertificates/HistoricalCorrections.lean#L19) · [pathGain_unbounded](../formal/SpectralCertificates/HistoricalCorrections.lean#L32).

### AU.B · negative exponents and proof coverage

**Partial.** Per-tail cost recovery and pairwise gap invariance are proved. The one-state signed-cost discrepancy is replayed. The complete Edmonds solver and determinant pivot bookkeeping remain to be formalized.

[Written statement and proof, lines 31–44](../research/singular_structure_audit/README.md?plain=1#L31-L44)
Checked proofs include [restore_signed_cost](../formal/SpectralCertificates/HistoricalCorrections.lean#L52) · [signed_gap_invariant](../formal/SpectralCertificates/HistoricalCorrections.lean#L58).

### AU.C · no-monomial-pivot breaker is algorithm-specific

**Partial.** The explicit invertible off-diagonal involution example is proved. The alternate polynomial determinant factorization and its algorithmic scope remain to be formalized.

[Written statement and proof, lines 45–58](../research/singular_structure_audit/README.md?plain=1#L45-L58)
Checked proofs include [involution_breaker](../formal/SpectralCertificates/HistoricalCorrections.lean#L66).

### AU.W · weighted nonlinear dissipation (written proof)

**Source only.** Prove the weighted nonlinear dissipation extension under its positivity and contraction hypotheses.

[Written statement and proof, lines 59–103](../research/singular_structure_audit/README.md?plain=1#L59-L103)

### AU.S · finite-scale spectral cluster certificate (written proof)

**Source only.** Prove the finite-scale spectral cluster certificate with its separation and approximation bounds.

[Written statement and proof, lines 104–136](../research/singular_structure_audit/README.md?plain=1#L104-L136)

## AC

### AC.01 · Compact refinement exclusion

**Source only.** Formalize compact refinement exclusion against the reconstructed statement. Earlier source archive availability is recorded separately.

[Written statement and proof, lines 5–7](../research/reconstructed/AC_and_positive.md?plain=1#L5-L7)

### AC.02 · Integral suffix horizon

**Source only.** Derive the integral suffix horizon for the reconstructed carrier and identify its relation to RR.01.

[Written statement and proof, lines 8–10](../research/reconstructed/AC_and_positive.md?plain=1#L8-L10)

### AC.03 · All-modulus content and widths

**Source only.** Formalize the all-modulus content and width characterizations.

[Written statement and proof, lines 11–13](../research/reconstructed/AC_and_positive.md?plain=1#L11-L13)

### AC.04 · Polynomial fixed divisor

**Source only.** Prove the fixed-divisor characterization including the input polynomial conventions.

[Written statement and proof, lines 14–16](../research/reconstructed/AC_and_positive.md?plain=1#L14-L16)

### AC.05 · Completion classifier for rational scalar recurrence

**Source only.** Formalize the completion criterion for a rational scalar recurrence and both directions of the classifier.

[Written statement and proof, lines 17–19](../research/reconstructed/AC_and_positive.md?plain=1#L17-L19)

### AC.06 · Exact sums and singular germs

**Source only.** Prove exact sums and singular-germ statements for the reconstructed class.

[Written statement and proof, lines 20–22](../research/reconstructed/AC_and_positive.md?plain=1#L20-L22)

## PS

### PS.01 · Leading pairs and subtraction-free singular elimination

**Source only.** Formalize leading pairs and the subtraction-free singular elimination with pivot bookkeeping.

[Written statement and proof, lines 23–25](../research/reconstructed/AC_and_positive.md?plain=1#L23-L25)

### PS.02 · Positive polynomial finite-range certificate

**Source only.** Derive the finite-range certificate for positive polynomials with the explicit constants in the source.

[Written statement and proof, lines 26–28](../research/reconstructed/AC_and_positive.md?plain=1#L26-L28)

### PS.03 · Uniform multivariate comparison

**Source only.** Prove the uniform multivariate comparison including the domain of approaches to the limit.

[Written statement and proof, lines 29–31](../research/reconstructed/AC_and_positive.md?plain=1#L29-L31)

### PS.04 · Directions and limits of representation

**Source only.** Record the direction-dependent conclusions and the scope of the chosen representation.

[Written statement and proof, lines 32–33](../research/reconstructed/AC_and_positive.md?plain=1#L32-L33)

## RS

### RS.01 · Exact linear uncertainty equivalence

**Principal statement checked.** The fixed-word theorem, normalization, bounds transfer and witness replacement are proved for supplied valued-extension data. An executable constructor of the ramified extension and universal certification of the Python routine remain separate implementation tasks.

[Written statement and proof, lines 5–18](../math/THEORY.md?plain=1#L5-L18)
Checked proofs include [tagged_rankOne_minimum](../formal/SpectralCertificates/TaggedSwitching.lean#L197) · [uniform_bounds_between](../formal/SpectralCertificates/TaggedSwitching.lean#L217) · [replace_marked_word](../formal/SpectralCertificates/TaggedSwitching.lean#L256).

### RS.02 · Finite rank-one port graph, exact robust boundedness

**Partial.** Derive attained prefix, suffix and coupling minima from the bounded nominal lattice. Prove the absent-edge cases, both cycle directions and reconstruction of actual witnesses.

[Written statement and proof, lines 19–49](../math/THEORY.md?plain=1#L19-L49)
Registered prerequisites include RS.01, RR.01, SC.01.
Checked proofs include [rankOne_mul_entry](../formal/SpectralCertificates/Robust.lean#L16) · [potential_path](../formal/SpectralCertificates/Robust.lean#L37) · [potential_cycle](../formal/SpectralCertificates/Robust.lean#L49).

### RS.03 · Sharp transient, actual witness, finite port-strength geometry

**Source only.** Prove the least transient, finite shortest-path length bound and actual witness using the complete RS.02 graph theorem.

[Written statement and proof, lines 50–65](../math/THEORY.md?plain=1#L50-L65)
Registered prerequisites include RS.02, SC.01.

### RS.04 · Sharp unrestricted entrywise switching threshold and critical excess

**Partial.** Derive both directions and necessity of the unrestricted entrywise threshold. The inherited scalar comparison is conditional.

[Written statement and proof, lines 66–83](../math/THEORY.md?plain=1#L66-L83)
Registered prerequisites include RS.01, SC.01, SC.02.
Checked proofs include [uniform_threshold](../formal/SpectralCertificates/Robust.lean#L58).

### RS.05 · Optimal dimension-linear uniform perturbation bound for the complete rate region

**Partial.** Derive the dimension-linear global bound, its claimed sharpness and associated prime and rate quantifiers.

[Written statement and proof, lines 84–101](../math/THEORY.md?plain=1#L84-L101)
Registered prerequisites include RS.04, SC.02.
Checked proofs include [uniform_threshold](../formal/SpectralCertificates/Robust.lean#L58).

### RS.06 · Certificate persistence and exact acquisition boundary

**Source only.** Formalize exact source acquisition and the conditions that preserve a certificate after an edit.

[Written statement and proof, lines 102–107](../math/THEORY.md?plain=1#L102-L107)
Registered prerequisites include RS.03, RS.05.

## OR

### OR.01 · Exact homogeneous oracle on a compact domain, including infinity

**Partial.** Derive the homogeneous oracle, including the boundary at scale zero and exact acquisition of supporting data.

[Written statement and proof, lines 108–115](../math/THEORY.md?plain=1#L108-L115)
Registered prerequisites include SC.02, SC.03.
Checked proofs include [homogenize_scalar](../formal/SpectralCertificates/Robust.lean#L63) · [gap_survives](../formal/SpectralCertificates/Robust.lean#L70).

### OR.02 · Output-sensitive global reconstruction for a fixed number of action types

**Partial.** Prove complete global reconstruction, termination and the stated fixed-alphabet output-sensitive bounds.

[Written statement and proof, lines 116–123](../math/THEORY.md?plain=1#L116-L123)
Registered prerequisites include OR.01.
Checked proofs include [convex_bound](../formal/SpectralCertificates/Core.lean#L77).

### OR.03 · Independent full-geometry certificate without trusting the discovery oracle

**Partial.** Prove source-bound checker soundness for the complete polyhedron and boundary certificates.

[Written statement and proof, lines 124–135](../math/THEORY.md?plain=1#L124-L135)
Registered prerequisites include OR.01, OR.02, SC.01, SC.02, SC.03.
Checked proofs include [separates](../formal/SpectralCertificates/Core.lean#L70).

## FI

### FI.01 · Exact operator return algebra (noncommutative elimination)

**Principal statement checked.** Both principal operator-module equations hold for supplied rectangular factors, including infinite alphabets and empty error families. Constructing a minimal common-image basis from raw error inputs and verifying a source compiler are separate tasks.

[Written statement and proof, lines 5–28](../math/INTERFACES.md?plain=1#L5-L28)
Registered prerequisites include RS.01.
Checked proofs include [marked_word_module](../formal/SpectralCertificates/MarkedReturns.lean#L140) · [all_word_module](../formal/SpectralCertificates/MarkedReturns.lean#L147).

### FI.02 · Finite compilation of complete returns and strength-independent reuse

**Source only.** Construct the bounded nominal word lattice and prove the actual finite return compilation, intrinsic rank bound and allowed chart reuse.

[Written statement and proof, lines 29–36](../math/INTERFACES.md?plain=1#L29-L36)
Registered prerequisites include FI.01, SC.01, RR.01.

### FI.03 · Exact error-count spectral reduction and short ambient witnesses

**Source only.** Derive the per-mark spectral reduction and realize the short witness as an actual ambient word.

[Written statement and proof, lines 37–48](../math/INTERFACES.md?plain=1#L37-L48)
Registered prerequisites include FI.01, FI.02, SC.01, SC.02.

### FI.04 · Exact transient and finite error budgets using only endpoint lattices

**Source only.** Prove exact finite-budget endpoints, transient and the passage from marked errors to at-most actual edits.

[Written statement and proof, lines 49–62](../math/INTERFACES.md?plain=1#L49-L62)
Registered prerequisites include FI.01, FI.02, FI.03, SC.01.

### FI.05 · Operator equivalence by probes, congruence, and a shorter context horizon

**Partial.** Finite PID trace and valuation separation now quantify over every intrinsic rank-at-most-k matrix using the checked rectangular factorization, including zero. The shared-probe hull saturates at min(a,b), and entrywise bound transfer requires a nonempty probe type. Other orbit-horizon claims are tracked separately.

[Written statement and proof, lines 63–86](../math/INTERFACES.md?plain=1#L63-L86)
Registered prerequisites include FI.02, SC.01.
[Successor bridge and its remaining obligations](../math/OBSERVATION.md?plain=1#L381-L425).
Checked proofs include [probe_postcompose](../formal/SpectralCertificates/Interfaces.lean#L31) · [product_forward](../formal/SpectralCertificates/Compression.lean#L21) · [product_equiv](../formal/SpectralCertificates/Compression.lean#L36) · [probeEquiv_iff_map_eq](../formal/SpectralCertificates/ProbeModules.lean#L22) · [probeEquiv_span](../formal/SpectralCertificates/ProbeModules.lean#L34) · [probeEquiv_spanProduct](../formal/SpectralCertificates/ProbeModules.lean#L44) · [probeEquiv_sup](../formal/SpectralCertificates/ProbeModules.lean#L51) · [probeEquiv_iSup](../formal/SpectralCertificates/ProbeModules.lean#L60) · [mem_probeHull](../formal/SpectralCertificates/ProbeModules.lean#L73) · [le_probeHull](../formal/SpectralCertificates/ProbeModules.lean#L78) · [probeHull_equiv](../formal/SpectralCertificates/ProbeModules.lean#L82) · [le_probeHull_of_equiv](../formal/SpectralCertificates/ProbeModules.lean#L92) · [probeHull_idem](../formal/SpectralCertificates/ProbeModules.lean#L97) · [probeHull_zeroRows](../formal/SpectralCertificates/ProbeModules.lean#L106) · [mem_span_iff_scalar_images](../formal/SpectralCertificates/ValuedSeparation.lean#L23) · [mem_iff_scalar_images](../formal/SpectralCertificates/ValuedSeparation.lean#L79) · [exists_scalar_separator](../formal/SpectralCertificates/ValuedSeparation.lean#L98) · [eq_iff_scalar_images](../formal/SpectralCertificates/ValuedSeparation.lean#L106) · [exists_matrix_trace](../formal/SpectralCertificates/ValuedSeparation.lean#L140) · [mem_probeHull_iff_scalar_images](../formal/SpectralCertificates/ValuedSeparation.lean#L178) · [mem_probeHull_iff_factored_trace](../formal/SpectralCertificates/ValuedSeparation.lean#L199) · [probeEquiv_iff_factored_trace_images](../formal/SpectralCertificates/ValuedSeparation.lean#L216) · [scalar_image_iff_valuation](../formal/SpectralCertificates/ValuedSeparation.lean#L270) · [mem_iff_valuation_images](../formal/SpectralCertificates/ValuedSeparation.lean#L291) · [mem_iff_additive_images](../formal/SpectralCertificates/ValuedSeparation.lean#L309) · [exists_strict_additive_separator](../formal/SpectralCertificates/ValuedSeparation.lean#L316) · [mem_probeHull_iff_factored_valuation](../formal/SpectralCertificates/ValuedSeparation.lean#L334) · [probeEquiv_iff_factored_valuation_profiles](../formal/SpectralCertificates/ValuedSeparation.lean#L347) · [rank_le_iff_factor](../formal/SpectralCertificates/MatrixRankTests.lean#L18) · [zero_probe_rank_test](../formal/SpectralCertificates/MatrixRankTests.lean#L56) · [mem_probeHull_iff_rank_trace](../formal/SpectralCertificates/MatrixRankTests.lean#L91) · [probeEquiv_iff_rank_trace_images](../formal/SpectralCertificates/MatrixRankTests.lean#L100) · [probeHull_eq_of_full_rank_tests](../formal/SpectralCertificates/MatrixRankTests.lean#L109) · [mem_probeHull_iff_rank_valuation](../formal/SpectralCertificates/MatrixRankTests.lean#L131) · [probeEquiv_iff_rank_valuation_profiles](../formal/SpectralCertificates/MatrixRankTests.lean#L141) · [probeHull_entry_bounds_iff](../formal/SpectralCertificates/MatrixRankTests.lean#L154) · [evaluation_apply](../formal/SpectralCertificates/FiniteFieldProbes.lean#L22) · [natDegree_bound](../formal/SpectralCertificates/FiniteFieldProbes.lean#L44) · [zero_of_vanish](../formal/SpectralCertificates/FiniteFieldProbes.lean#L56) · [moore_bijective](../formal/SpectralCertificates/FiniteFieldProbes.lean#L85) · [interpolation](../formal/SpectralCertificates/FiniteFieldProbes.lean#L99) · [shared_interpolation](../formal/SpectralCertificates/FiniteFieldProbes.lean#L122) · [extension_finrank](../formal/SpectralCertificates/FiniteFieldProbes.lean#L144) · [row_lower](../formal/SpectralCertificates/FiniteFieldProbes.lean#L207) · [transpose_universal](../formal/SpectralCertificates/FiniteFieldProbes.lean#L230) · [dimension_lower](../formal/SpectralCertificates/FiniteFieldProbes.lean#L253) · [basis_chart_universal](../formal/SpectralCertificates/FiniteFieldProbes.lean#L266) · [generator_span](../formal/SpectralCertificates/FiniteFieldProbes.lean#L295) · [optimal_alphabet](../formal/SpectralCertificates/FiniteFieldProbes.lean#L318) · [rank_specialization_le_fraction](../formal/SpectralCertificates/ResidueLifting.lean#L17) · [lift_rank_test](../formal/SpectralCertificates/ResidueLifting.lean#L76) · [normalize_rank_test](../formal/SpectralCertificates/ResidueLifting.lean#L109) · [probeEquiv_full_iff_residue](../formal/SpectralCertificates/ResidueLifting.lean#L185) · [one_witness_all_precisions](../formal/SpectralCertificates/ResidueLifting.lean#L238) · [mod_four_determinant_counterexample](../formal/SpectralCertificates/ResidueLifting.lean#L260) · [coordinates_kernel](../formal/SpectralCertificates/NormalizedDirections.lean#L36) · [coordinates_surjective](../formal/SpectralCertificates/NormalizedDirections.lean#L50) · [exists_normalization](../formal/SpectralCertificates/NormalizedDirections.lean#L74) · [normalization_line_unique](../formal/SpectralCertificates/NormalizedDirections.lean#L121) · [directions_finite](../formal/SpectralCertificates/NormalizedDirections.lean#L139) · [probeEquiv_iff_avoids](../formal/SpectralCertificates/NormalizedDirections.lean#L184) · [lift_subspace](../formal/SpectralCertificates/NormalizedDirections.lean#L254) · [generator_budget_iff](../formal/SpectralCertificates/NormalizedDirections.lean#L269) · [inside_optimum](../formal/SpectralCertificates/NormalizedDirections.lean#L312) · [ambient_residue_counterexample](../formal/SpectralCertificates/NormalizedDirections.lean#L353).

### FI.06 · Correlated trace observations and rank-controlled horizon

**Partial.** Derive the full correlated trace profile, finite horizon and short-word attainment from the rank of the detector. Rectangular trace cycling is checked.

[Written statement and proof, lines 87–98](../math/INTERFACES.md?plain=1#L87-L98)
Registered prerequisites include FI.01, FI.02, FI.04, FI.05.
Checked proofs include [port_trace](../formal/SpectralCertificates/Interfaces.lean#L18).

### FI.07 · Semisimple rate structure and radical transients

**Source only.** Formalize the semisimple factors and radical transients and justify the claimed rate decomposition.

[Written statement and proof, lines 99–104](../math/INTERFACES.md?plain=1#L99-L104)
Registered prerequisites include FI.03, SC.02.

### FI.08 · Correlation breakers, scope and next mathematical target

**Source only.** Formalize the remaining correlation counterexamples, distinguish the hypotheses they refute and scope the research target.

[Written statement and proof, lines 105–112](../math/INTERFACES.md?plain=1#L105-L112)
Registered prerequisites include FI.01, FI.03, FI.04, FI.05, FI.06, FI.07.

## OC

### OC.01 · Normalized dual directions and optimal representative

**Partial.** Finite PID-lattice scalar separation and its valuation form are now checked. Construct the normalized intrinsic coefficient directions and prove the exact inside minimum; ambient residue reduction is not the intrinsic coefficient residue.

[Written statement and proof, lines 5–26](../math/COMPRESSION.md?plain=1#L5-L26)
Registered prerequisites include FI.05.
[Successor bridge and its remaining obligations](../math/OBSERVATION.md?plain=1#L381-L425).
Checked proofs include [rank_le_iff_factor](../formal/SpectralCertificates/MatrixRankTests.lean#L18) · [zero_probe_rank_test](../formal/SpectralCertificates/MatrixRankTests.lean#L56) · [mem_probeHull_iff_rank_trace](../formal/SpectralCertificates/MatrixRankTests.lean#L91) · [probeEquiv_iff_rank_trace_images](../formal/SpectralCertificates/MatrixRankTests.lean#L100) · [probeHull_eq_of_full_rank_tests](../formal/SpectralCertificates/MatrixRankTests.lean#L109) · [mem_probeHull_iff_rank_valuation](../formal/SpectralCertificates/MatrixRankTests.lean#L131) · [probeEquiv_iff_rank_valuation_profiles](../formal/SpectralCertificates/MatrixRankTests.lean#L141) · [probeHull_entry_bounds_iff](../formal/SpectralCertificates/MatrixRankTests.lean#L154) · [coordinates_kernel](../formal/SpectralCertificates/NormalizedDirections.lean#L36) · [coordinates_surjective](../formal/SpectralCertificates/NormalizedDirections.lean#L50) · [exists_normalization](../formal/SpectralCertificates/NormalizedDirections.lean#L74) · [normalization_line_unique](../formal/SpectralCertificates/NormalizedDirections.lean#L121) · [directions_finite](../formal/SpectralCertificates/NormalizedDirections.lean#L139) · [probeEquiv_iff_avoids](../formal/SpectralCertificates/NormalizedDirections.lean#L184) · [lift_subspace](../formal/SpectralCertificates/NormalizedDirections.lean#L254) · [generator_budget_iff](../formal/SpectralCertificates/NormalizedDirections.lean#L269) · [inside_optimum](../formal/SpectralCertificates/NormalizedDirections.lean#L312) · [ambient_residue_counterexample](../formal/SpectralCertificates/NormalizedDirections.lean#L353).

### OC.02 · Sharp universal rectangular compression by rank-metric interpolation

**Partial.** Prove residue lifting, finite-field interpolation and both generator bounds, including transpose symmetry and field construction.

[Written statement and proof, lines 27–44](../math/COMPRESSION.md?plain=1#L27-L44)
Registered prerequisites include FI.05, OC.01.
[Successor bridge and its remaining obligations](../math/OBSERVATION.md?plain=1#L381-L425).
Checked proofs include [rank_le_iff_factor](../formal/SpectralCertificates/MatrixRankTests.lean#L18) · [zero_probe_rank_test](../formal/SpectralCertificates/MatrixRankTests.lean#L56) · [mem_probeHull_iff_rank_trace](../formal/SpectralCertificates/MatrixRankTests.lean#L91) · [probeEquiv_iff_rank_trace_images](../formal/SpectralCertificates/MatrixRankTests.lean#L100) · [probeHull_eq_of_full_rank_tests](../formal/SpectralCertificates/MatrixRankTests.lean#L109) · [mem_probeHull_iff_rank_valuation](../formal/SpectralCertificates/MatrixRankTests.lean#L131) · [probeEquiv_iff_rank_valuation_profiles](../formal/SpectralCertificates/MatrixRankTests.lean#L141) · [probeHull_entry_bounds_iff](../formal/SpectralCertificates/MatrixRankTests.lean#L154) · [evaluation_apply](../formal/SpectralCertificates/FiniteFieldProbes.lean#L22) · [natDegree_bound](../formal/SpectralCertificates/FiniteFieldProbes.lean#L44) · [zero_of_vanish](../formal/SpectralCertificates/FiniteFieldProbes.lean#L56) · [moore_bijective](../formal/SpectralCertificates/FiniteFieldProbes.lean#L85) · [interpolation](../formal/SpectralCertificates/FiniteFieldProbes.lean#L99) · [shared_interpolation](../formal/SpectralCertificates/FiniteFieldProbes.lean#L122) · [extension_finrank](../formal/SpectralCertificates/FiniteFieldProbes.lean#L144) · [row_lower](../formal/SpectralCertificates/FiniteFieldProbes.lean#L207) · [transpose_universal](../formal/SpectralCertificates/FiniteFieldProbes.lean#L230) · [dimension_lower](../formal/SpectralCertificates/FiniteFieldProbes.lean#L253) · [basis_chart_universal](../formal/SpectralCertificates/FiniteFieldProbes.lean#L266) · [generator_span](../formal/SpectralCertificates/FiniteFieldProbes.lean#L295) · [optimal_alphabet](../formal/SpectralCertificates/FiniteFieldProbes.lean#L318) · [rank_specialization_le_fraction](../formal/SpectralCertificates/ResidueLifting.lean#L17) · [lift_rank_test](../formal/SpectralCertificates/ResidueLifting.lean#L76) · [normalize_rank_test](../formal/SpectralCertificates/ResidueLifting.lean#L109) · [probeEquiv_full_iff_residue](../formal/SpectralCertificates/ResidueLifting.lean#L185) · [one_witness_all_precisions](../formal/SpectralCertificates/ResidueLifting.lean#L238) · [mod_four_determinant_counterexample](../formal/SpectralCertificates/ResidueLifting.lean#L260).

### OC.03 · Exact universal stress alphabet and direct contextual compilation

**Partial.** The direct word-chart criterion is checked. Complete the universal stress-alphabet construction and the source-specific independent-uncertainty transfer.

[Written statement and proof, lines 45–54](../math/COMPRESSION.md?plain=1#L45-L54)
Registered prerequisites include FI.05, OC.02, RS.01.
Checked proofs include [product_forward](../formal/SpectralCertificates/Compression.lean#L21) · [product_equiv](../formal/SpectralCertificates/Compression.lean#L36) · [probeEquiv_iSup](../formal/SpectralCertificates/ProbeModules.lean#L60) · [direct_context_of_words](../formal/SpectralCertificates/ProbeModules.lean#L123).

### OC.04 · Finite precision exact acquisition for a general full-rank lattice

**Partial.** One full-rank binary instance is kernel-replayed. Prove the general sandwich, sufficient precision, factorable residue tests and exact lifting.

[Written statement and proof, lines 55–64](../math/COMPRESSION.md?plain=1#L55-L64)
Registered prerequisites include OC.01.
Checked proofs include [fixture_bases](../formal/ReplayCompression.lean#L58) · [fixture_directions](../formal/ReplayCompression.lean#L66) · [fixture_minimum](../formal/ReplayCompression.lean#L89).

### OC.05 · Compute the maximal equivalent module and the unrestricted optimum

**Partial.** The same retained instance verifies its finite hull and optimal row count. Prove the general hull computation and global-versus-inside optimization theorem.

[Written statement and proof, lines 65–74](../math/COMPRESSION.md?plain=1#L65-L74)
Registered prerequisites include FI.05, OC.01, OC.04.
Checked proofs include [fixture_bases](../formal/ReplayCompression.lean#L58) · [fixture_minimum](../formal/ReplayCompression.lean#L89) · [fixture_hull](../formal/ReplayCompression.lean#L109).

### OC.06 · General decidability, and finite versus algorithmically cheap

**Source only.** Formalize the reduction to p-adic decidability with exact quantifiers. A practical quantifier-elimination implementation is separate.

[Written statement and proof, lines 75–83](../math/COMPRESSION.md?plain=1#L75-L83)
Registered prerequisites include OC.01.

### OC.07 · All-prime compression: geometric lower bound and sharp rank-one law

**Partial.** The inherited nonzero polynomial product is checked. Prove the all-prime geometric lower bound and the rank-one upper construction. The general-k optimality question remains open in this project.

[Written statement and proof, lines 84–99](../math/COMPRESSION.md?plain=1#L84-L99)
Registered prerequisites include OC.02, OC.03.
Checked proofs include [nonzero_convolution](../formal/SpectralCertificates/Compression.lean#L52).

## CO

### CO.01 · Contextual equality and the canonical sufficient realization

**Principal statement checked.** The canonical attained-behavior representation, unique surjective factorization from every exact realization, finite-state cardinal bound and finite-realization equivalence are checked. An executable procedure to acquire the behavioral range and a general optimization of program length or runtime are not asserted.

[Written statement and proof, lines 28–86](../math/OBSERVATION.md?plain=1#L28-L86)
Checked proofs include [canonicalFactor_surjective](../formal/SpectralCertificates/ContextualObservation.lean#L100) · [canonicalFactor_unique](../formal/SpectralCertificates/ContextualObservation.lean#L108) · [finite_realization_iff](../formal/SpectralCertificates/ContextualObservation.lean#L140).

### CO.02 · Finite-horizon closure, continuous observations, and completion

**Principal statement checked.** Consecutive-horizon stabilization implies exact all-future agreement, and every finite horizon misses a concrete later binary-stream distinction. The finite-index numerical bound, topological reconstruction and equicontinuity refinements in the written note remain to be formalized.

[Written statement and proof, lines 87–153](../math/OBSERVATION.md?plain=1#L87-L153)
Registered prerequisites include CO.01.
Checked proofs include [plateau_exact](../formal/SpectralCertificates/ContextualObservation.lean#L179) · [no_uniform_stream_horizon](../formal/SpectralCertificates/ContextualObservation.lean#L229).

### CO.03 · Uniform ideal observations from a finite detector span

**Principal statement checked.** Span transfer and uniform future horizons hold under their reviewed hypotheses. For integral matrices over a local PID the workbench constructs their actual detector lattice, restricted action and interpretation. An explicit finite source list enumerates the bounded columns. The mod-8 corpus adapter independently checks a supplied chart.

[Written statement and proof, lines 154–216](../math/OBSERVATION.md?plain=1#L154-L216)
Registered prerequisites include RR.01.
Checked proofs include [uniform_ideal_transfer](../formal/SpectralCertificates/ObservableSpan.lean#L37) · [uniform_future_horizon](../formal/SpectralCertificates/ObservableSpan.lean#L141).

### CO.04 · Exact DVR precision quotients, Smith counts, and a worked system

**Partial.** The source detector lattice and short tagged basis, exact attained quotient and its transition, all-initial-states minimality and exact finite-residue DVR Smith cardinality at every precision are checked. This includes the p-adic two-mode count. Inverse-limit reconstruction remains a separate frontier.

[Written statement and proof, lines 217–339](../math/OBSERVATION.md?plain=1#L217-L339)
Registered prerequisites include CO.01, CO.03.
Checked proofs include [run_eq_product_column](../formal/SpectralCertificates/DetectorLattice.lean#L18) · [lattice_eq_span_columns](../formal/SpectralCertificates/DetectorLattice.lean#L27) · [finite_columns_exact](../formal/SpectralCertificates/DetectorLattice.lean#L57) · [invariant](../formal/SpectralCertificates/DetectorLattice.lean#L69) · [coe_run](../formal/SpectralCertificates/DetectorLattice.lean#L78) · [generated](../formal/SpectralCertificates/DetectorLattice.lean#L85) · [equivariant](../formal/SpectralCertificates/DetectorLattice.lean#L108) · [actual_future_horizon](../formal/SpectralCertificates/DetectorLattice.lean#L116) · [zero_rank_outputs](../formal/SpectralCertificates/DetectorLattice.lean#L127) · [replay_tag](../formal/SpectralCertificates/TaggedDetectors.lean#L19) · [exists_short_basis](../formal/SpectralCertificates/TaggedDetectors.lean#L27) · [tagged_span_certificate](../formal/SpectralCertificates/TaggedDetectors.lean#L56) · [coordinates_iff_future](../formal/SpectralCertificates/PrecisionQuotient.lean#L21) · [encode_surjective](../formal/SpectralCertificates/PrecisionQuotient.lean#L52) · [quotient_eq_iff_future](../formal/SpectralCertificates/PrecisionQuotient.lean#L57) · [coordinates_step](../formal/SpectralCertificates/PrecisionQuotient.lean#L68) · [preserves_overlap](../formal/SpectralCertificates/PrecisionQuotient.lean#L86) · [encode_step](../formal/SpectralCertificates/PrecisionQuotient.lean#L95) · [output_encode](../formal/SpectralCertificates/PrecisionQuotient.lean#L105) · [minimal](../formal/SpectralCertificates/PrecisionQuotient.lean#L113) · [zero_precision](../formal/SpectralCertificates/PrecisionQuotient.lean#L130) · [empty_detector_basis](../formal/SpectralCertificates/PrecisionQuotient.lean#L139) · [chart_preserves_precision](../formal/SpectralCertificates/PrecisionCardinality.lean#L31) · [scaled_mem_power](../formal/SpectralCertificates/PrecisionCardinality.lean#L118) · [chart_exists](../formal/SpectralCertificates/PrecisionCardinality.lean#L152) · [card_image](../formal/SpectralCertificates/PrecisionCardinality.lean#L179) · [finite_image](../formal/SpectralCertificates/PrecisionCardinality.lean#L198) · [full_rank_count](../formal/SpectralCertificates/PrecisionCardinality.lean#L206) · [coordinates_full_rank](../formal/SpectralCertificates/PrecisionCardinality.lean#L219) · [carrier_count_exists](../formal/SpectralCertificates/PrecisionCardinality.lean#L244) · [checked_carrier_count](../formal/SpectralCertificates/PrecisionCardinality.lean#L255) · [anisotropic_count](../formal/SpectralCertificates/PrecisionCardinality.lean#L284) · [padic_anisotropic_count](../formal/SpectralCertificates/PrecisionCardinality.lean#L293).

### CO.05 · Effective finite observations, eventual constancy, and undecidability

**Principal statement checked.** Bounded-evaluator Boolean observations are uniformly primitive recursive, persist once true, and are eventually constant. No computable predicate recognizes the codes whose observations stay false forever, at any fixed input. The general finite-realization extractor obstruction and the Gödel discussion are written consequences and context, not separately kernel-checked theorems here.

[Written statement and proof, lines 340–380](../math/OBSERVATION.md?plain=1#L340-L380)
Registered prerequisites include CO.01, CO.02.
Checked proofs include [boundedObservation_prim](../formal/SpectralCertificates/ObservationBarrier.lean#L26) · [boundedObservation_eventually_constant](../formal/SpectralCertificates/ObservationBarrier.lean#L68) · [not_computable_all_false](../formal/SpectralCertificates/ObservationBarrier.lean#L91).

## RC

### RC.01 · Certified consequence, finite saturation and conservative macro extension

**Principal statement checked.** Semantic soundness, conservative extension, finite saturation and derivability are checked. A finite old-rule trace now yields a checked macro from its own indexed premises.

[Written statement and proof, lines 7–49](../math/RESEARCH_CALCULUS.md?plain=1#L7-L49)
Checked proofs include [semantic_soundness](../formal/SpectralCertificates/ResearchCalculus.lean#L34) · [derived_extension_conservative](../formal/SpectralCertificates/ResearchCalculus.lean#L142) · [decideDerives_correct](../formal/SpectralCertificates/ResearchCalculus.lean#L336).

### RC.02 · Minimal conditional supports, residual queries and revocation

**Principal statement checked.** Minimal-support and residual boundary laws are checked. Replaying a source-bound conservative macro preserves residual answers for the stated fixed calculus. New independent rules require recomputation or a separate transfer proof.

[Written statement and proof, lines 50–108](../math/RESEARCH_CALCULUS.md?plain=1#L50-L108)
Registered prerequisites include RC.01.
Checked proofs include [consequence_supports](../formal/SpectralCertificates/ResearchBoundary.lean#L62) · [antichain_unique](../formal/SpectralCertificates/ResearchBoundary.lean#L95) · [residual_supports_correct](../formal/SpectralCertificates/ResearchBoundary.lean#L158) · [revocation_iff_hits](../formal/SpectralCertificates/ResearchBoundary.lean#L165).

### RC.03 · Exact research boundaries as contextual interfaces

**Principal statement checked.** Normalized residual support equality is exactly contextual equality for the specified finite batch-addition alphabet and fixed monotone consequence predicate. Existing observation equivalence preserves successful-word costs and optimal words for fixed state-independent natural action costs. Acquisition feasibility, changing rules, general uncertain outcomes, and the Python search algorithm are outside these theorems.

[Written statement and proof, lines 109–139](../math/RESEARCH_CALCULUS.md?plain=1#L109-L139)
Registered prerequisites include RC.02, CO.01.
Checked proofs include [future_boundary_characterizes](../formal/SpectralCertificates/ResearchBoundary.lean#L223) · [equivalent_attainable_costs](../formal/SpectralCertificates/ResearchBoundary.lean#L279) · [equivalent_optimal](../formal/SpectralCertificates/ResearchBoundary.lean#L290).

### RC.04 · Finite capability cost planning and symbolic replay

**Partial.** Paid-walk replay is equivalent to the transition relation, with all natural step charges. Global edge-potential checks and a matching feasible walk certify optimality; a closed invariant proves palette-relative unreachability. Serialized five-fact CO.03 planning uses these theorems, including the cost-5 versus cost-8 case. These prices describe the declared model.

[Written statement and proof, lines 140–159](../math/RESEARCH_CALCULUS.md?plain=1#L140-L159)
Registered prerequisites include RC.01, RC.02, RC.03.
Checked proofs include [replay_walk](../formal/SpectralCertificates/ResearchPlanCertificate.lean#L39) · [walk_replay](../formal/SpectralCertificates/ResearchPlanCertificate.lean#L58) · [walk_preserves](../formal/SpectralCertificates/ResearchPlanCertificate.lean#L65) · [unreachable_of_closed](../formal/SpectralCertificates/ResearchPlanCertificate.lean#L79) · [walk_lower_bound](../formal/SpectralCertificates/ResearchPlanCertificate.lean#L114) · [plan_sound](../formal/SpectralCertificates/ResearchPlanCertificate.lean#L363).

### RC.05 · Rule-preserving transfer and research architecture boundaries

**Principal statement checked.** The supported CO.03 corpus rules and checked, source-bound macro replay apply to real parsed inputs. Extensions to other arithmetic carriers and FI interfaces, unrestricted discovery and independent rule refinement require further proofs.

[Written statement and proof, lines 160–206](../math/RESEARCH_CALCULUS.md?plain=1#L160-L206)
Registered prerequisites include RC.01, RC.02, RC.03, FI.05.
Checked proofs include [derivation_transport](../formal/SpectralCertificates/ResearchCalculus.lean#L68) · [independent_witness_breaker](../formal/SpectralCertificates/ResearchBoundary.lean#L250) · [primitive_sound](../formal/SpectralCertificates/CorpusAdmission.lean#L171) · [replay_sound](../formal/SpectralCertificates/CorpusReplay.lean#L112).
