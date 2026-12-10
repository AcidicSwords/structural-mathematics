# Mathematical contract index

The supplied handoff contains 85 records. The separately registered successor adds 37, for 122 indexed records. The active project has 906 named Lean theorems mapped to 58 records. A fresh Lean environment rechecked 4768 compiled library declarations. Four named theorems replay one retained finite certificate directly from JSON.

Each source link opens the versioned written statement and proof. The named Lean links open the checked proofs. Each declaration’s exact elaborated hypotheses, axioms and project dependencies appear in the [proof ledger](workbench_ledger.json). Written dependency and context relationships retain their original labels in the [source dependency table](dependencies.tsv).

38 entries have checked principal mathematical statements under the inputs specified below. “Partial” identifies a local lemma, a subtheorem or a finite instance. “Source only” records a written or historical item with no mapped Lean theorem in this workbench. The immutable release ledger retains its original status. New source records are bound in [the successor registry](successor_registry.json); their prerequisite edges are in [the active dependency table](workbench_dependencies.tsv). [Definitions](DEFINITIONS.md) · [Proof history](PROOF_HISTORY.md)

## IG

### IG.01 · Occurrence-flow representation of implicit Newton polytopes

**Principal statement checked.** Every ordered-slot flow of the original topological circuit obeys the stated conservation laws. Its projection is exactly the expanded Newton polytope, with a compact convex feasible set, faithful n+2b coordinates, an attained directional order and an exact hypograph maximum. Repeated children and signed cancellation have explicit counterexamples. Bounds on the complexity of a specific data-structure implementation are separate.

[Written statement and proof, lines 11–34](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L11-L34)
Checked proofs include [flow_duality](../formal/SpectralCertificates/OccurrenceFlow.lean#L296) · [signed_cancellation](../formal/SpectralCertificates/OccurrenceFlow.lean#L464) · [active_coordinates](../formal/SpectralCertificates/OccurrenceFlow.lean#L800) · [feasible_newton](../formal/SpectralCertificates/OccurrenceFlow.lean#L826) · [repeated_child_flow](../formal/SpectralCertificates/OccurrenceFlow.lean#L833).

### IG.02 · Sharp uniform rate by compact linear programming

**Principal statement checked.** From the actual circuit and numerator, Lean proves the attained primal/dual classification, rational optimal gate and slot masses and rational dual witnesses for nonnegative integer exponents, divergence on infeasibility, the greatest uniform box rate, and uniform vanishing. The finite positive polynomial numerator corollary and characterization by every strictly positive direction are proved. The original numerical producer and polynomial bit bound remain separate.

[Written statement and proof, lines 35–74](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L35-L74)
Registered prerequisites include IG.01.
Checked proofs include [vanishes_iff_positive](../formal/SpectralCertificates/PositiveRate.lean#L302) · [infeasible_diverges](../formal/SpectralCertificates/PositiveRate.lean#L542) · [rational_flow_optimum](../formal/SpectralCertificates/PositiveRate.lean#L909) · [numerator_optimum](../formal/SpectralCertificates/PositiveRate.lean#L1064) · [numerator_positive_directions](../formal/SpectralCertificates/PositiveRate.lean#L1169).

### IG.03 · Entropy retains the finite-scale magnitude discarded by tropicalization

**Principal statement checked.** For the actual positive circuit at every positive input the bit logarithm is the attained maximum of the stated flow entropy plus projected log monomial. The zero-mass extension is continuous and concave, and the floor/split lower certificate is valid. Every direction and positive prefactor has the original complete exposed coefficient as the normalized limit, and its logarithm is attained on the minimum-weight flow face. Exact evaluation of coefficient floors or logarithm intervals by the historical implementation is separate.

[Written statement and proof, lines 75–109](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L75-L109)
Registered prerequisites include IG.01.
Checked proofs include [entropy_variational](../formal/SpectralCertificates/OccurrenceFlow.lean#L1099) · [entropy_floor_certificate](../formal/SpectralCertificates/OccurrenceFlow.lean#L1241) · [exposed_face_entropy](../formal/SpectralCertificates/OccurrenceFlow.lean#L1412).

### IG.04 · Optimal finite-scale constant for a prescribed uniform rate

**Principal statement checked.** The exact least box constant and the logarithmic primal/dual interval are derived from the actual source. Empty faces give unbounded normalized quotients. The complete face has rational inequalities for rational parameters; the original 1+x example at rate √2/2 has an irrational endpoint and admits no finite rational representation of its projection. At nonnegative integer target exponents a nonempty face still contains a rational flow for every real cut. Numerical log interval acquisition and complexity are independent. On the 1+x circuit at rate one, the least bound is one and every actual positive input gives a strictly smaller ratio.

[Written statement and proof, lines 110–160](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L110-L160)
Registered prerequisites include IG.02, IG.03.
Checked proofs include [cusp_rate_and_constant](../formal/SpectralCertificates/OccurrenceFlow.lean#L423) · [optimal_finite_constant](../formal/SpectralCertificates/FiniteScale.lean#L328) · [empty_face_unbounded](../formal/SpectralCertificates/FiniteScale.lean#L364) · [rational_rate_polytope](../formal/SpectralCertificates/FiniteScale.lean#L385) · [irrational_rate_face](../formal/SpectralCertificates/FiniteScale.lean#L558).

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

**Principal statement checked.** From each rational signed circuit Lean constructs a shared positive DAG with at most 6(n+2) nodes whose two nonzero outputs have a nonzero difference. Its order equals the sentinel exactly when the input vanishes. One promised order query decides identity. The exponent and coefficient bit-size bounds are checked for d represented variables. A full bit-cost model is outside this theorem. A nonzero out-of-box input exhibits the failure of unbounded Kronecker substitution.

[Written statement and proof, lines 250–265](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L250-L265)
Registered prerequisites include IG.08.
Checked proofs include [guarded_order_test](../formal/SpectralCertificates/KroneckerIdentity.lean#L129) · [compile_correct](../formal/SpectralCertificates/SignedCircuit.lean#L162) · [reduction_order_test](../formal/SpectralCertificates/SignedCircuit.lean#L304) · [identityTest_correct](../formal/SpectralCertificates/SignedCircuit.lean#L331) · [reduction_bit_bounds](../formal/SpectralCertificates/SignedCircuit.lean#L392).

### IG.10 · Exact coupling characterization for two fully implicit positive circuits

**Principal statement checked.** For any two positive rational circuits in positive dimension and every nonnegative real rate, the original box bound holds exactly when every numerator flow has its own denominator match with the required exponents and entropy. The exact least constant uses a supremum of differences with attained inner maxima. Matching the finite numerator support suffices for geometry. A rational continuous piecewise-affine geometric selection exists even at feasible irrational rates. Explicit counterexamples separate this from entropy interpolation, one common witness, and one arbitrary pair. General acquisition efficiency, a solver for entropy-constrained matches and verification of the historical aligned-topology implementation remain separate.

[Written statement and proof, lines 266–299](../research/implicit_asymptotic_geometry/math/01_theory.md?plain=1#L266-L299)
Registered prerequisites include IG.01, IG.02, IG.03, IG.04, IG.05, IG.06.
Checked proofs include [circuit_bound_iff_coupling](../formal/SpectralCertificates/FiniteScale.lean#L663) · [geometric_coupling_iff](../formal/SpectralCertificates/FiniteScale.lean#L696) · [least_multiplicative_coupling_constant](../formal/SpectralCertificates/FiniteScale.lean#L752) · [rational_support_matching](../formal/SpectralCertificates/FiniteScale.lean#L825) · [piecewise_flow_matching](../formal/SpectralCertificates/FiniteScale.lean#L1035) · [identical_circuit_needs_dependent_flow](../formal/SpectralCertificates/FiniteScale.lean#L1131) · [one_matching_pair_does_not_bound](../formal/SpectralCertificates/FiniteScale.lean#L1170) · [endpoint_entropy_does_not_interpolate](../formal/SpectralCertificates/FiniteScale.lean#L1202).

## RR

### RR.01 · Finite intrinsic reconstruction lattice

**Principal statement checked.** The original integer reachable and suffix lattices and their pairing yield the canonical word realization, universal additive quotient, minimal rational dimension, strict integral horizons, and the product m/gcd(m,sᵢ) cardinality for every positive modulus. The modulus-six example distinguishes all additive profiles from profiles of actually reached words. The source's HNF acquisition and finite-modulus preimage algorithm have separate implementation obligations.

[Written statement and proof, lines 9–16](../research/relational_reconstruction/math/THEORY.md?plain=1#L9-L16)
Checked proofs include [universal_quotient](../formal/SpectralCertificates/HankelRealization.lean#L141) · [pairing_realizes_rows](../formal/SpectralCertificates/HankelRealization.lean#L254) · [integer_matrix_rank](../formal/SpectralCertificates/HankelRealization.lean#L343) · [integer_word_bounds](../formal/SpectralCertificates/HankelRealization.lean#L445) · [modular_hankel_count](../formal/SpectralCertificates/HankelRealization.lean#L628).

### RR.02 · All contextual interactions are powers of one ideal

**Principal statement checked.** The generated order, two-sided contextual ideal, every actual marked power and row recurrence are identified from original relation words. All-modulus observation/gcd equality, attained finite valuations, a source-derived largest Smith offset and bounded-context surviving words are proved. A basis of the actual defect ideal transfers the RR.05 limit to both raw and observed valuations. Performance of the modular row acquisition code remains a separate implementation claim.

[Written statement and proof, lines 17–39](../research/relational_reconstruction/math/THEORY.md?plain=1#L17-L39)
Registered prerequisites include RR.01.
Checked proofs include [contextual_powers](../formal/SpectralCertificates/ContextualInteraction.lean#L163) · [mixed_divisibility](../formal/SpectralCertificates/ContextualInteraction.lean#L312) · [attained_mixed_valuation](../formal/SpectralCertificates/ContextualInteraction.lean#L357) · [suffix_smith_offset](../formal/SpectralCertificates/ContextualInteraction.lean#L460) · [contextual_rate](../formal/SpectralCertificates/ContextualInteraction.lean#L718) · [short_context_witness](../formal/SpectralCertificates/ContextualInteraction.lean#L785).

### RR.03 · Exact interaction degree and reconstruction

**Principal statement checked.** The exact signed coefficient formula, complete degree trichotomy, sharp universal reconstruction from low-cardinality subsets, binomial query count and sorted-run commutator reconstruction are established with lawful source relations. The genuine modular row chain stabilizes by r·Σvₚ(m)≤r⌊log₂m⌋; survival at this bound decides visibility at every order. The sorted-skeleton enumeration bound and HNF or binary-lifting bit complexity are separate obligations.

[Written statement and proof, lines 40–56](../research/relational_reconstruction/math/THEORY.md?plain=1#L40-L56)
Registered prerequisites include RR.01, RR.02.
Checked proofs include [bounded_degree_decision](../formal/SpectralCertificates/ContextualInteraction.lean#L1127) · [mobius_mixed](../formal/SpectralCertificates/ContextualDegree.lean#L245) · [bounded_degree_iff_reconstruction](../formal/SpectralCertificates/ContextualDegree.lean#L351) · [modular_degree_values](../formal/SpectralCertificates/ContextualDegree.lean#L569) · [sorted_run_reconstruction](../formal/SpectralCertificates/ContextualDegree.lean#L814) · [unlisted_swap_changes_observation](../formal/SpectralCertificates/ContextualDegree.lean#L853) · [raw_cube_classification](../formal/SpectralCertificates/InteractionCollapse.lean#L646).

### RR.04 · One integer classifies all prime-relative interaction collapse

**Principal statement checked.** For every finite integral matrix presentation the word series and its listed relations define a basis-independent integer G on the actual Hankel lattice of intrinsic rank r. The prime divisors of G are exactly the primes for which every positive-power Boolean degree is finite, with suppression from order r·e at p^e. Every other prime admits one explicit Smith precision with nonzero top cube coefficients at every order in the original system. G=0 characterizes exact finite degree. Intrinsic rank zero, redundant coordinates and composite moduli are covered.

[Written statement and proof, lines 57–64](../research/relational_reconstruction/math/THEORY.md?plain=1#L57-L64)
Registered prerequisites include RR.02.
Checked proofs include [composite_components](../formal/SpectralCertificates/InteractionCollapse.lean#L317) · [intrinsic_classification](../formal/SpectralCertificates/InteractionCollapse.lean#L341) · [hankel_content_in_basis](../formal/SpectralCertificates/InteractionCollapse.lean#L510) · [raw_hankel_chart](../formal/SpectralCertificates/InteractionCollapse.lean#L552) · [raw_prime_classification](../formal/SpectralCertificates/InteractionCollapse.lean#L586) · [raw_rank_zero](../formal/SpectralCertificates/InteractionCollapse.lean#L615) · [raw_cube_classification](../formal/SpectralCertificates/InteractionCollapse.lean#L646).

### RR.05 · Exact worst-product valuation slope from a finite lattice horizon

**Principal statement checked.** The exact worst-product slope, sharp rational denominator, p-adic joint spectral radius, nilpotent alternative and sharp integral bounds are established. A basis constructed from the actual integer contextual ideal and a source-derived suffix Smith offset give the same observed and intrinsic limit on the reachable observable chart. Acquisition by covolumes and polynomial bit costs of the historical implementation remain open.

[Written statement and proof, lines 65–108](../research/relational_reconstruction/math/THEORY.md?plain=1#L65-L108)
Registered prerequisites include RR.01, RR.02.
Checked proofs include [exact_word_rate](../formal/SpectralCertificates/CriticalRate.lean#L1598) · [nilpotent_profile](../formal/SpectralCertificates/CriticalRate.lean#L1647) · [integral_order_bounds](../formal/SpectralCertificates/CriticalRate.lean#L1723) · [strict_finite_ratios](../formal/SpectralCertificates/CriticalRate.lean#L1761) · [contextual_rate](../formal/SpectralCertificates/ContextualInteraction.lean#L718).

### RR.06 · The entire valuation profile is eventually affine-periodic (finite residue)

**Principal statement checked.** Lean proves the eventual affine law for raw and full-row-rank observed word products at every prime p, including rational sources with signed slope, and for actual mixed-defect gcds in the intrinsic chart. It proves the short integral lattice, finite-residue state bound, sufficient precision, sharp Smith reconstruction cost, and the period-two Jordan example. The counting and transition theorem works over PIDs at nonzero finite-residue primes. End-to-end word-product periodicity over other valued fields and certification of serialized Python HNF traces are outside the checked statements. For the formal Jordan example over every field, the reduced state repeats across P exactly when the field characteristic divides P. In characteristic zero the minimum still has an affine tail with no state repetition.

[Written statement and proof, lines 109–124](../research/relational_reconstruction/math/THEORY.md?plain=1#L109-L124)
Registered prerequisites include RR.01, RR.05.
Checked proofs include [common_period_at_precision](../formal/SpectralCertificates/ValuationProfile.lean#L580) · [affine_periodic](../formal/SpectralCertificates/ValuationProfile.lean#L607) · [binary_jordan_replay](../formal/SpectralCertificates/ValuationProfile.lean#L790) · [contextual_affine_periodic](../formal/SpectralCertificates/ValuationProfile.lean#L1016) · [jordan_state_shift](../formal/SpectralCertificates/FormalMagnitude.lean#L228) · [jordan_raw_order](../formal/SpectralCertificates/FormalMagnitude.lean#L264).

### RR.07 · Aggregate the full permutation space through a finite symmetric coefficient chart

**Principal statement checked.** The full labelled permutation formula, symmetric first-factor recurrence, bounded coefficient table, and exact dense table dimensions are proved. The sparse path formula applies directly to scalar-diagonal triangular inputs, and the m-th observation moment follows at cutoff mD. Integer and modular sums use exact natural factorial quotients. These arithmetic identities do not certify the runtime or bit complexity of SymPy. The original reference accepts nonempty input and checks rationality of tensor factors after lifting.

[Written statement and proof, lines 125–145](../research/relational_reconstruction/math/THEORY.md?plain=1#L125-L145)
Checked proofs include [nilpotent_permutation_chart](../formal/SpectralCertificates/PermutationAverage.lean#L463) · [streamed_permutation_chart](../formal/SpectralCertificates/PermutationAverage.lean#L480) · [modular_permutation_sum](../formal/SpectralCertificates/PermutationAverage.lean#L593) · [scalar_diagonal_chart](../formal/SpectralCertificates/MatrixUnitPaths.lean#L291) · [permutation_moment_chart](../formal/SpectralCertificates/TensorMoments.lean#L178).

### RR.08 · Boundaries of reconstruction and complexity

**Principal statement checked.** The source examples are checked on actual integer words and marked swaps, rank-one graph matrices, formal power series, real evaluations, and succinct signed circuits. Lean proves the counting identities and the oracle transfer. The external #P-completeness theorem and a full machine model for bit-complexity classes are separate. The examples do not decide the open extensions listed at the end of the record.

[Written statement and proof, lines 146–152](../research/relational_reconstruction/math/THEORY.md?plain=1#L146-L152)
Registered prerequisites include RR.02, RR.03, RR.05, RR.07.
Checked proofs include [swap_degree_and_cardinality](../formal/SpectralCertificates/DigitInteractions.lean#L193) · [graph_oracle_transfer](../formal/SpectralCertificates/HamiltonianAggregate.lean#L106) · [rooted_cycle_split_count](../formal/SpectralCertificates/HamiltonianAggregate.lean#L236) · [uniform_order_unbounded_evaluation](../formal/SpectralCertificates/FormalMagnitude.lean#L78) · [identityTest_correct](../formal/SpectralCertificates/SignedCircuit.lean#L331).

### RR.09 · Joint rate polyhedron and the sharp finite intercept

**Principal statement checked.** The real all-word region is convex, downward closed, and has a single finite rational half-space description derived from the actual short-word charts. At each admitted vector the least intercept is attained below length d in positive dimension. For E₁₂,pᵃE₂₁ the exact region is q₁+q₂≤a and C*=max(0,q₁,q₂−a). The Python pivot algorithm, its polynomial bit bound and the corollary for contextual defects are separate.

[Written statement and proof, lines 153–177](../research/relational_reconstruction/math/THEORY.md?plain=1#L153-L177)
Registered prerequisites include RR.01, RR.05.
Checked proofs include [source_vector_region](../formal/SpectralCertificates/CriticalRate.lean#L891) · [sharp_real_intercept](../formal/SpectralCertificates/CriticalRate.lean#L914) · [single_rate_system](../formal/SpectralCertificates/CriticalRate.lean#L1256) · [coupled_rate_contract](../formal/SpectralCertificates/CriticalRate.lean#L1304).

## SC

### SC.01 · Finite lattice horizon and critical value (inherited RR, restated)

**Principal statement checked.** For any finite family of rational square matrices at a prime p, rational chart membership, eventual joint zero at length d, the attained critical shift of denominator at most Dd, the real chart union and the attained short-word intercept are proved directly from source products. A ramified scaling element is constructed and its normalized valuation restricts to the original rational order. The finite bound Dd is sharp. The implementation of pivot acquisition and the spectral-probe theorems have separate obligations.

[Written statement and proof, lines 20–31](../research/spectral_certificates/math/THEORY.md?plain=1#L20-L31)
Checked proofs include [exists_short_basis](../formal/SpectralCertificates/BoundedOrbitLattice.lean#L126) · [bounded_iff_finite](../formal/SpectralCertificates/BoundedOrbitLattice.lean#L198) · [bounded_iff_short_closure](../formal/SpectralCertificates/BoundedOrbitLattice.lean#L253) · [sharp_tagged_intercept](../formal/SpectralCertificates/BoundedOrbitLattice.lean#L350) · [source_critical](../formal/SpectralCertificates/CriticalRate.lean#L628) · [source_vector_region](../formal/SpectralCertificates/CriticalRate.lean#L891) · [sharp_real_intercept](../formal/SpectralCertificates/CriticalRate.lean#L914) · [all_rates_iff_nilpotent](../formal/SpectralCertificates/CriticalRate.lean#L933) · [sharp_denominator_example](../formal/SpectralCertificates/CriticalRate.lean#L968).

### SC.02 · Finite spectral half-spaces and the critical excess function

**Principal statement checked.** The stated real finite halfspaces, the attained critical excess, its simplex slopes, closed affine cells, convexity, and sup-norm Lipschitz bound are proved for the original rational matrix family at every prime. The nilpotent and empty cases are included. The finite inequalities use the manuscript’s characteristic-coefficient definition of the spectral rate. Identifying this quantity with an eigenvalue valuation in an algebraic extension is a separate statement.

[Written statement and proof, lines 32–51](../research/spectral_certificates/math/THEORY.md?plain=1#L32-L51)
Registered prerequisites include SC.01.
Checked proofs include [short_spectral_word](../formal/SpectralCertificates/SpectralWords.lean#L483) · [source_endpoint_chart](../formal/SpectralCertificates/SpectralEndpoint.lean#L301) · [simplex_piece](../formal/SpectralCertificates/SpectralEnvelope.lean#L184) · [active_cell_cover](../formal/SpectralCertificates/SpectralEnvelope.lean#L226) · [convex_excess](../formal/SpectralCertificates/SpectralEnvelope.lean#L252) · [lipschitz_excess](../formal/SpectralCertificates/SpectralEnvelope.lean#L284) · [critical_spectral_attainment](../formal/SpectralCertificates/SpectralEnvelope.lean#L317) · [spectral_halfspaces](../formal/SpectralCertificates/SpectralEnvelope.lean#L402) · [finite_spectral_excess](../formal/SpectralCertificates/SpectralEnvelope.lean#L408) · [empty_spectral_system](../formal/SpectralCertificates/SpectralEnvelope.lean#L414).

### SC.03 · Exact critical value, supporting inequality and attaining-word certificate

**Principal statement checked.** The exact rational critical value, two-value active supporting inequality, lexicographic tie rule, existence of an actual short attaining word, and the independent finite source-tagged basis/word certificate are proved. The kernel checks the half-open bisection bracket, nearest bounded-denominator uniqueness, explicit stopping rule after bracketing, exact decoding and perturbation bit width. The primitive-count counterexample applies at all primes and real queries. The direct Lean reconstruction scans denominators. The reference continued-fraction implementation, decomposition/backend refinement and full polynomial bit-cost analysis are separate obligations.

[Written statement and proof, lines 52–65](../research/spectral_certificates/math/THEORY.md?plain=1#L52-L65)
Registered prerequisites include SC.01, SC.02.
Checked proofs include [critical_spectral_attainment](../formal/SpectralCertificates/SpectralEnvelope.lean#L317) · [supporting_word](../formal/SpectralCertificates/SupportingNormal.lean#L32) · [two_value_normal](../formal/SpectralCertificates/SupportingNormal.lean#L253) · [largest_active_normal](../formal/SpectralCertificates/SupportingNormal.lean#L316) · [checked_critical_certificate](../formal/SpectralCertificates/SupportingNormal.lean#L417) · [perturbation_bit_bounds](../formal/SpectralCertificates/SupportingNormal.lean#L438) · [primitive_failure](../formal/SpectralCertificates/SupportingNormal.lean#L562) · [source_critical_recovery](../formal/SpectralCertificates/CriticalRecovery.lean#L306) · [nearest_iff_endpoint](../formal/SpectralCertificates/CriticalRecovery.lean#L384).

### SC.04 · Trace-only separation and the small-characteristic obstruction

**Principal statement checked.** The large-prime real trace test, its attained excess, the actual exterior-power method, the bounded all-prime trace criteria for zero and rational weights, and correctness and size of the retained-word bases are proved. The pIₚ example gives the exact D+1 lower bound at charge 1+1/D. A refinement proof for the Python pivot implementation and a complete bit-operation cost model remain separate.

[Written statement and proof, lines 66–75](../research/spectral_certificates/math/THEORY.md?plain=1#L66-L75)
Registered prerequisites include SC.02, SC.03.
Checked proofs include [coefficient_trace_sum](../formal/SpectralCertificates/MatrixNewton.lean#L103) · [trace_halfspaces](../formal/SpectralCertificates/LargePrimeTrace.lean#L141) · [real_trace_attainment](../formal/SpectralCertificates/LargePrimeTrace.lean#L154) · [rational_bounded_iff_short_traces](../formal/SpectralCertificates/IntegralTrace.lean#L245) · [bounded_iff_short_traces](../formal/SpectralCertificates/IntegralTrace.lean#L269) · [prime_scalar_first_violation](../formal/SpectralCertificates/IntegralTrace.lean#L298) · [exterior_halfspaces](../formal/SpectralCertificates/ExteriorObservation.lean#L200) · [large_prime_search](../formal/SpectralCertificates/TraceSearch.lean#L302) · [exterior_search](../formal/SpectralCertificates/TraceSearch.lean#L310) · [replayed_cut](../formal/SpectralCertificates/TraceSearch.lean#L333).

### SC.05 · One prime-independent count-graded chart

**Principal statement checked.** The all-prime count chart, the degree-one large-prime chart, the positive exceptional integers and the actual-word modular descent for the original rational coefficient are proved. Each integral basis gives the same trace ideal. Count and layer-rank bounds are exact in their stated form. The runtime, bit complexity and code-level correctness of the specific Python HNF implementation remain open.

[Written statement and proof, lines 76–96](../research/spectral_certificates/math/THEORY.md?plain=1#L76-L96)
Registered prerequisites include SC.02, SC.04.
Checked proofs include [canonical_clearing](../formal/SpectralCertificates/ClearedWords.lean#L26) · [coefficient_recovery](../formal/SpectralCertificates/ClearedWords.lean#L162) · [layer_rec](../formal/SpectralCertificates/GradedLayers.lean#L88) · [spanning_trace_ideal](../formal/SpectralCertificates/GradedLayers.lean#L123) · [unattained_trace_content](../formal/SpectralCertificates/GradedLayers.lean#L228) · [count_layers](../formal/SpectralCertificates/PrimeChart.lean#L102) · [universal_chart](../formal/SpectralCertificates/PrimeChart.lean#L198) · [large_prime_chart](../formal/SpectralCertificates/PrimeChart.lean#L206) · [generic_region](../formal/SpectralCertificates/PrimeChart.lean#L292) · [large_prime_generic_region](../formal/SpectralCertificates/PrimeChart.lean#L301) · [attaining_descent](../formal/SpectralCertificates/PrimeChart.lean#L312) · [free_nilpotent_direction](../formal/SpectralCertificates/PrimeChart.lean#L356).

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

**Principal statement checked.** Actual integer suffix columns generate their whole lattice by lengths below its rank. The proof localizes at every maximal ideal and includes rank zero. The local actual-tag basis is available under the local valuation hypotheses; the explicit family 2e₁, 3e₁, e₂ demonstrates why its global integer counterpart fails.

[Written statement and proof, lines 8–10](../research/reconstructed/AC_and_positive.md?plain=1#L8-L10)
Checked proofs include [integer_word_bounds](../formal/SpectralCertificates/HankelRealization.lean#L445) · [integer_basis_obstruction](../formal/SpectralCertificates/HankelRealization.lean#L486).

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
Checked proofs include [tagged_rankOne_minimum](../formal/SpectralCertificates/TaggedSwitching.lean#L197) · [uniform_bounds_between](../formal/SpectralCertificates/TaggedSwitching.lean#L217) · [replace_marked_word](../formal/SpectralCertificates/TaggedSwitching.lean#L256) · [tagged_word_bounds](../formal/SpectralCertificates/StressAlphabet.lean#L309).

### RS.02 · Finite rank-one port graph, exact robust boundedness

**Principal statement checked.** For physical signed rank-one ports, short actual nominal words acquire the prefix, suffix and coupling data. Boundedness of independently varying perturbations is equivalent to nominal boundedness and no negative cycle. Negative cycles produce augmented trace periods and actual violation on their repeated parent words. The rational rank-two cancellation example rules out an entry-order extension to arbitrary ranks.

[Written statement and proof, lines 19–49](../math/THEORY.md?plain=1#L19-L49)
Registered prerequisites include RS.01, RR.01, SC.01.
Checked proofs include [negative_actual](../formal/SpectralCertificates/RankOneGraph.lean#L943) · [physical_bounded_iff](../formal/SpectralCertificates/RankOneGraph.lean#L1009) · [rank_two_cancellation](../formal/SpectralCertificates/RankOneGraph.lean#L1048).

### RS.03 · Sharp transient, actual witness, finite port-strength geometry

**Principal statement checked.** With acquired source costs and no negative cycle, the rational least intercept is given by the nominal and endpoint-corrected shortest paths. An actual changing variant attains it below (h+1)d letters. The finite potential formulation includes absent edges and zero ports. Real strength geometry, integer optimization and running-time bounds require their own arguments.

[Written statement and proof, lines 50–65](../math/THEORY.md?plain=1#L50-L65)
Registered prerequisites include RS.02, SC.01.
Checked proofs include [actual_epigraph](../formal/SpectralCertificates/RankOneGraph.lean#L688) · [endpoint_formula](../formal/SpectralCertificates/RankOneGraph.lean#L799) · [physical_sharp](../formal/SpectralCertificates/RankOneGraph.lean#L1026).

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

**Principal statement checked.** The finite-affine theorem covers exact perturbation at the zero boundary, all positive scales, globally essential selection and the relation between the real compact box and all finite queries. The normalized-word specialization retains the actual word. Instantiation on spectral matrix data still needs SC.02, essential-word acquisition in SC.03, and an input-derived intercept bound.

[Written statement and proof, lines 108–115](../math/THEORY.md?plain=1#L108-L115)
Registered prerequisites include SC.02, SC.03.
Checked proofs include [homogeneous_oracle](../formal/SpectralCertificates/HomogeneousOracle.lean#L168) · [global_determines_homogeneous](../formal/SpectralCertificates/HomogeneousOracle.lean#L289) · [word_oracle](../formal/SpectralCertificates/HomogeneousOracle.lean#L418).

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

**Partial.** Bounded row orbits over the principal valuation ring have a short actual-word basis, with strict intrinsic-rank bound. Compiling every projected matrix return, proving the r² generator bound on each marked chart and its permitted reuse remain separate obligations.

[Written statement and proof, lines 29–36](../math/INTERFACES.md?plain=1#L29-L36)
Registered prerequisites include FI.01, SC.01, RR.01.
Checked proofs include [finite_free](../formal/SpectralCertificates/BoundedOrbitLattice.lean#L72) · [exists_short_basis](../formal/SpectralCertificates/BoundedOrbitLattice.lean#L126) · [short_pairing_minimum](../formal/SpectralCertificates/BoundedOrbitLattice.lean#L166).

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
Checked proofs include [probe_postcompose](../formal/SpectralCertificates/Interfaces.lean#L31) · [product_forward](../formal/SpectralCertificates/Compression.lean#L21) · [product_equiv](../formal/SpectralCertificates/Compression.lean#L36) · [probeEquiv_iff_map_eq](../formal/SpectralCertificates/ProbeModules.lean#L22) · [probeEquiv_span](../formal/SpectralCertificates/ProbeModules.lean#L34) · [probeEquiv_spanProduct](../formal/SpectralCertificates/ProbeModules.lean#L44) · [probeEquiv_sup](../formal/SpectralCertificates/ProbeModules.lean#L51) · [probeEquiv_iSup](../formal/SpectralCertificates/ProbeModules.lean#L60) · [mem_probeHull](../formal/SpectralCertificates/ProbeModules.lean#L73) · [le_probeHull](../formal/SpectralCertificates/ProbeModules.lean#L78) · [probeHull_equiv](../formal/SpectralCertificates/ProbeModules.lean#L82) · [le_probeHull_of_equiv](../formal/SpectralCertificates/ProbeModules.lean#L92) · [probeHull_idem](../formal/SpectralCertificates/ProbeModules.lean#L97) · [probeHull_zeroRows](../formal/SpectralCertificates/ProbeModules.lean#L106) · [mem_span_iff_scalar_images](../formal/SpectralCertificates/ValuedSeparation.lean#L23) · [mem_iff_scalar_images](../formal/SpectralCertificates/ValuedSeparation.lean#L79) · [exists_scalar_separator](../formal/SpectralCertificates/ValuedSeparation.lean#L98) · [eq_iff_scalar_images](../formal/SpectralCertificates/ValuedSeparation.lean#L106) · [exists_matrix_trace](../formal/SpectralCertificates/ValuedSeparation.lean#L140) · [mem_probeHull_iff_scalar_images](../formal/SpectralCertificates/ValuedSeparation.lean#L178) · [mem_probeHull_iff_factored_trace](../formal/SpectralCertificates/ValuedSeparation.lean#L199) · [probeEquiv_iff_factored_trace_images](../formal/SpectralCertificates/ValuedSeparation.lean#L216) · [scalar_image_iff_valuation](../formal/SpectralCertificates/ValuedSeparation.lean#L270) · [mem_iff_valuation_images](../formal/SpectralCertificates/ValuedSeparation.lean#L291) · [mem_iff_additive_images](../formal/SpectralCertificates/ValuedSeparation.lean#L309) · [exists_strict_additive_separator](../formal/SpectralCertificates/ValuedSeparation.lean#L316) · [mem_probeHull_iff_factored_valuation](../formal/SpectralCertificates/ValuedSeparation.lean#L334) · [probeEquiv_iff_factored_valuation_profiles](../formal/SpectralCertificates/ValuedSeparation.lean#L347) · [rank_le_iff_factor](../formal/SpectralCertificates/MatrixRankTests.lean#L18) · [zero_probe_rank_test](../formal/SpectralCertificates/MatrixRankTests.lean#L56) · [mem_probeHull_iff_rank_trace](../formal/SpectralCertificates/MatrixRankTests.lean#L91) · [probeEquiv_iff_rank_trace_images](../formal/SpectralCertificates/MatrixRankTests.lean#L100) · [probeHull_eq_of_full_rank_tests](../formal/SpectralCertificates/MatrixRankTests.lean#L109) · [mem_probeHull_iff_rank_valuation](../formal/SpectralCertificates/MatrixRankTests.lean#L131) · [probeEquiv_iff_rank_valuation_profiles](../formal/SpectralCertificates/MatrixRankTests.lean#L141) · [probeHull_entry_bounds_iff](../formal/SpectralCertificates/MatrixRankTests.lean#L154) · [evaluation_apply](../formal/SpectralCertificates/FiniteFieldProbes.lean#L22) · [natDegree_bound](../formal/SpectralCertificates/FiniteFieldProbes.lean#L44) · [zero_of_vanish](../formal/SpectralCertificates/FiniteFieldProbes.lean#L56) · [moore_bijective](../formal/SpectralCertificates/FiniteFieldProbes.lean#L85) · [interpolation](../formal/SpectralCertificates/FiniteFieldProbes.lean#L99) · [shared_interpolation](../formal/SpectralCertificates/FiniteFieldProbes.lean#L122) · [extension_finrank](../formal/SpectralCertificates/FiniteFieldProbes.lean#L144) · [row_lower](../formal/SpectralCertificates/FiniteFieldProbes.lean#L207) · [transpose_universal](../formal/SpectralCertificates/FiniteFieldProbes.lean#L230) · [dimension_lower](../formal/SpectralCertificates/FiniteFieldProbes.lean#L253) · [basis_chart_universal](../formal/SpectralCertificates/FiniteFieldProbes.lean#L266) · [generator_span](../formal/SpectralCertificates/FiniteFieldProbes.lean#L295) · [optimal_alphabet](../formal/SpectralCertificates/FiniteFieldProbes.lean#L318) · [rank_specialization_le_fraction](../formal/SpectralCertificates/ResidueLifting.lean#L17) · [lift_rank_test](../formal/SpectralCertificates/ResidueLifting.lean#L76) · [normalize_rank_test](../formal/SpectralCertificates/ResidueLifting.lean#L109) · [probeEquiv_full_iff_residue](../formal/SpectralCertificates/ResidueLifting.lean#L185) · [one_witness_all_precisions](../formal/SpectralCertificates/ResidueLifting.lean#L238) · [mod_four_determinant_counterexample](../formal/SpectralCertificates/ResidueLifting.lean#L260) · [coordinates_kernel](../formal/SpectralCertificates/NormalizedDirections.lean#L36) · [coordinates_surjective](../formal/SpectralCertificates/NormalizedDirections.lean#L50) · [exists_normalization](../formal/SpectralCertificates/NormalizedDirections.lean#L74) · [normalization_line_unique](../formal/SpectralCertificates/NormalizedDirections.lean#L121) · [directions_finite](../formal/SpectralCertificates/NormalizedDirections.lean#L139) · [probeEquiv_iff_avoids](../formal/SpectralCertificates/NormalizedDirections.lean#L184) · [lift_subspace](../formal/SpectralCertificates/NormalizedDirections.lean#L254) · [generator_budget_iff](../formal/SpectralCertificates/NormalizedDirections.lean#L269) · [inside_optimum](../formal/SpectralCertificates/NormalizedDirections.lean#L312) · [ambient_residue_counterexample](../formal/SpectralCertificates/NormalizedDirections.lean#L353) · [reduce_universal](../formal/SpectralCertificates/StressAlphabet.lean#L39) · [rejects_larger_probe](../formal/SpectralCertificates/StressAlphabet.lean#L77) · [word_probe](../formal/SpectralCertificates/StressAlphabet.lean#L158) · [language_spans](../formal/SpectralCertificates/StressAlphabet.lean#L167) · [word_rank_trace](../formal/SpectralCertificates/StressAlphabet.lean#L177) · [alphabet_sound](../formal/SpectralCertificates/CompilerAlphabet.lean#L241) · [accepted_uncertainty](../formal/SpectralCertificates/CompilerCertificate.lean#L246).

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

**Principal statement checked.** For inside representatives of a finite free source the intrinsic normalized directions, annihilator avoidance, lifting and sharp generator budget are checked. A complete acquired direction chart or a justified maximal probe hull is a further obligation for unrestricted input.

[Written statement and proof, lines 5–26](../math/COMPRESSION.md?plain=1#L5-L26)
Registered prerequisites include FI.05.
[Successor bridge and its remaining obligations](../math/OBSERVATION.md?plain=1#L381-L425).
Checked proofs include [probeEquiv_iff_avoids](../formal/SpectralCertificates/NormalizedDirections.lean#L184) · [inside_optimum](../formal/SpectralCertificates/NormalizedDirections.lean#L312).

### OC.02 · Sharp universal rectangular compression by rank-metric interpolation

**Principal statement checked.** The rectangular finite-field interpolation space, matching dimension lower bound, factored residue lifting and exact integral full-lattice generator bound are checked at each admitted probe width. The same witness works at every positive precision under the valuation-ring hypotheses.

[Written statement and proof, lines 27–44](../math/COMPRESSION.md?plain=1#L27-L44)
Registered prerequisites include FI.05, OC.01.
[Successor bridge and its remaining obligations](../math/OBSERVATION.md?plain=1#L381-L425).
Checked proofs include [optimal_alphabet](../formal/SpectralCertificates/FiniteFieldProbes.lean#L318) · [probeEquiv_full_iff_residue](../formal/SpectralCertificates/ResidueLifting.lean#L185) · [one_witness_all_precisions](../formal/SpectralCertificates/ResidueLifting.lean#L238) · [generator_lower](../formal/SpectralCertificates/StressAlphabet.lean#L63) · [optimal_lifted_alphabet](../formal/SpectralCertificates/StressAlphabet.lean#L111) · [alphabet_sound](../formal/SpectralCertificates/CompilerAlphabet.lean#L241).

### OC.03 · Exact universal stress alphabet and direct contextual compilation

**Principal statement checked.** Full integral rectangular alphabets have the sharp generator budget; independent signed-normalized parent words admit finite variants attaining the full entry-valuation minimum. Reusing one fixed unknown at multiple positions has a checked counterexample. General structured uncertainty requires its own complete witness.

[Written statement and proof, lines 45–54](../math/COMPRESSION.md?plain=1#L45-L54)
Registered prerequisites include FI.05, OC.02, RS.01.
Checked proofs include [word_probe](../formal/SpectralCertificates/StressAlphabet.lean#L158) · [tagged_stress_minimum](../formal/SpectralCertificates/StressAlphabet.lean#L257) · [optimal_tagged_stress](../formal/SpectralCertificates/StressAlphabet.lean#L338).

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
Checked proofs include [canonicalFactor_surjective](../formal/SpectralCertificates/ContextualObservation.lean#L100) · [canonicalFactor_unique](../formal/SpectralCertificates/ContextualObservation.lean#L108) · [finite_realization_iff](../formal/SpectralCertificates/ContextualObservation.lean#L140) · [minimal](../formal/SpectralCertificates/PrecisionQuotient.lean#L113).

### CO.02 · Finite-horizon closure, continuous observations, and completion

**Principal statement checked.** The finite-index bound N−r₀, finite-alphabet converse, uniform sensitivity equivalence, compatible observation completion, shortest-word pseudoultrametric and convergence characterization are checked for the stated carriers. The proofs give explicit binary-stream, discontinuous-threshold and half-open doubling counterexamples. A stable full-context model or an effective method for discovering all classes requires its own hypotheses.

[Written statement and proof, lines 87–153](../math/OBSERVATION.md?plain=1#L87-L153)
Registered prerequisites include CO.01.
Checked proofs include [plateau_exact](../formal/SpectralCertificates/ContextualObservation.lean#L179) · [no_uniform_stream_horizon](../formal/SpectralCertificates/ContextualObservation.lean#L229) · [compact_observation_quotient](../formal/SpectralCertificates/PrecisionCompletion.lean#L168) · [half_open_circle_boundary](../formal/SpectralCertificates/PrecisionCompletion.lean#L260) · [finite_index_horizon](../formal/SpectralCertificates/PrecisionCompletion.lean#L355) · [contextual_reconstruction](../formal/SpectralCertificates/PrecisionCompletion.lean#L466) · [finite_behavior_iff_margin](../formal/SpectralCertificates/PrecisionCompletion.lean#L510) · [first_distinguishing_word](../formal/SpectralCertificates/PrecisionCompletion.lean#L617).

### CO.03 · Uniform ideal observations from a finite detector span

**Principal statement checked.** The source lattice, strict intrinsic horizon, actual short tags, parsed mod-eight source and general finite rational certificate replay are checked. Accepted certificates preserve every chronological protected output over the rationals and at the supplied finite prime-power precision.

[Written statement and proof, lines 154–216](../math/OBSERVATION.md?plain=1#L154-L216)
Registered prerequisites include RR.01.
Checked proofs include [uniform_ideal_transfer](../formal/SpectralCertificates/ObservableSpan.lean#L37) · [uniform_future_horizon](../formal/SpectralCertificates/ObservableSpan.lean#L141) · [actual_future_horizon](../formal/SpectralCertificates/DetectorLattice.lean#L116) · [exists_short_basis](../formal/SpectralCertificates/TaggedDetectors.lean#L27) · [accepted_canonical](../formal/SpectralCertificates/CompilerCertificate.lean#L239).

### CO.04 · Exact DVR precision quotients, Smith counts, and a worked system

**Principal statement checked.** The attained observation quotient is minimal over all initial states. Its finite-residue Smith count holds at every precision. Over a complete DVR, the actual image, including nonsaturated examples, is linearly isomorphic to its full precision tower and every original action commutes with bonding. The executable constructor has the separate finite rational input domain documented in the compiler release.

[Written statement and proof, lines 217–339](../math/OBSERVATION.md?plain=1#L217-L339)
Registered prerequisites include CO.01, CO.03.
Checked proofs include [quotient_eq_iff_future](../formal/SpectralCertificates/PrecisionQuotient.lean#L57) · [carrier_count_exists](../formal/SpectralCertificates/PrecisionCardinality.lean#L244) · [checked_carrier_count](../formal/SpectralCertificates/PrecisionCardinality.lean#L255) · [accepted_count](../formal/SpectralCertificates/CompilerCertificate.lean#L292) · [accepted_observation_classes](../formal/SpectralCertificates/CompilerCertificate.lean#L314) · [reconstruct_image](../formal/SpectralCertificates/PrecisionCompletion.lean#L85) · [bond_step](../formal/SpectralCertificates/PrecisionCompletion.lean#L97).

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

## SI

### SI.01 · Sufficient interfaces, source acquisition, and completion

**Source only.** Written synthesis of typed source, continuation, precision, and attainment contracts. No new universal acquisition algorithm or complexity classification is claimed.

[Written statement and proof, lines 7–83](../math/OPERATOR_CLOSED_INTERFACES.md?plain=1#L7-L83)
Registered prerequisites include CO.01, CO.04, CO.05.

### SI.02 · Certified recurrences and acquisition of the unexplained factor

**Source only.** Written residual-annihilator and source-horizon proofs, exact rational implementation, and arithmetic-tower examples. Eight auxiliary Std-only Lean theorems are freshly replayed separately in applications/sufficient_interfaces/evidence/lean_receipt.json; the polynomial gcd and source matrix algorithm are not formalized by those eight theorems.

[Written statement and proof, lines 84–484](../math/OPERATOR_CLOSED_INTERFACES.md?plain=1#L84-L484)
Registered prerequisites include CO.02, CO.04, RR.01, FI.02.

### SI.03 · Open-system closure, memory, physical metrics, and phase correction

**Source only.** Written finite-dimensional Schur, derivative-metric, feedback, and phase-amplitude proofs with exact symbolic checks. Biophysical systems are stated models, not empirical validation. Uniform center-error control requires a small acquired correction and decoder/port bounds.

[Written statement and proof, lines 485–1028](../math/OPERATOR_CLOSED_INTERFACES.md?plain=1#L485-L1028)
Registered prerequisites include CO.01, FI.01.

### SI.04 · Paired excursions, positivity, and prime-power distinguishability

**Source only.** Exact three-block elimination and fixed-block positive transparency theorem, written and symbolically checked. Prime-power examples measure lost distinctions; they do not acquire an unknown factor for free. Real Gram positivity is not transferred to finite fields.

[Written statement and proof, lines 1029–1194](../math/OPERATOR_CLOSED_INTERFACES.md?plain=1#L1029-L1194)
Registered prerequisites include SI.03, CO.04.

### SI.05 · Nonlinear Gaussian interfaces and source-local quartic defects

**Source only.** Written Gaussian/Pfaffian closure, rank invariance, four-leg residual, and conditional bounded-defect expansion. Exact source tests are executed. Polynomial counting requires the supplied local signatures and admissible planar contraction grammar; no general small-defect guarantee or new Lean proof is claimed.

[Written statement and proof, lines 1195–1421](../math/OPERATOR_CLOSED_INTERFACES.md?plain=1#L1195-L1421)
Registered prerequisites include CO.01, FI.01.

### SI.06 · Arithmetic coercivity, optimal faces, and shared cut witnesses

**Source only.** Written PSD-face and integer-parity completion certificates with an exact source-edge-list checker. Structured graph optima are certified without assignment enumeration. No efficient certificate acquisition or sign-completion guarantee for general MAX-CUT is claimed.

[Written statement and proof, lines 1422–1668](../math/OPERATOR_CLOSED_INTERFACES.md?plain=1#L1422-L1668)
Registered prerequisites include CO.01, CO.04, RC.05.

### SI.07 · Joint experiments, lawful replacement and proof transfer

**Source only.** Profile factorization, shared-fiber tests and cost attainment. Written synthesis, not an algorithm for acquiring all observations.

[Written statement and proof, lines 5–32](../math/JOINT_EXPERIMENTS.md?plain=1#L5-L32)
Registered prerequisites include SI.01, SI.03.

### SI.08 · Composite-ring acquisition, scalar focusing and ordered witnesses

**Source only.** Written joint ideal and aligned finite focusing theorems with exact modular examples. Five auxiliary Lean theorems cover generated combination, regular cancellation and adaptive search. No uniform probe supply or general factoring guarantee.

[Written statement and proof, lines 34–256](../math/JOINT_EXPERIMENTS.md?plain=1#L34-L256)
Registered prerequisites include SI.02, SI.04, SI.07, RR.01.

### SI.09 · Cubic phase counting, optimal linear fibers and constructive acquisition

**Source only.** Written common-subspace formula, vertex cover identity, two deterministic acquisition algorithms and exact counts. Five auxiliary Lean theorems for Boolean phase elimination and collision logic. No general polynomial time bound.

[Written statement and proof, lines 258–328](../math/JOINT_EXPERIMENTS.md?plain=1#L258-L328)
Registered prerequisites include SI.05, SI.07, SI.08.

### SI.10 · Full two-loop SU(2) response and common interval certificates

**Source only.** Written analytic spectral proof including all angular channels and the infinite tail. Seven exact rational endpoint checks on the specified compact model. No continuum mass gap or Lean spectral proof claimed.

[Written statement and proof, lines 330–415](../math/JOINT_EXPERIMENTS.md?plain=1#L330-L415)
Registered prerequisites include SI.03, SI.04, SI.07.

### SI.11 · Stochastic Collatz: strict records, sharp gate and shallow hazards

**Source only.** Written record elimination and ballot bounds with exact source checks. Ten Lean lemmas on cleared pivots and centered paths. The shallow hazard divergence problem stays open.

[Written statement and proof, lines 417–628](../math/JOINT_EXPERIMENTS.md?plain=1#L417-L628)
Registered prerequisites include SI.03, SI.07.

### SI.12 · Santa price obstructions and a two-gate quantum classification

**Source only.** Written cost, sign-grammar and local optimality proofs, 48 source blocks and actual Santa fixtures. Six Lean theorems on consistency and lifting. No new whole-portfolio score.

[Written statement and proof, lines 630–929](../math/JOINT_EXPERIMENTS.md?plain=1#L630-L929)
Registered prerequisites include SI.05, SI.06, SI.07, SI.09.

### SI.13 · Finite decision and infinite ambiguity

**Source only.** Compact separation and quotient proofs in writing. Seven Lean theorems on adaptive binary decisions, transport and fixed points.

[Written statement and proof, lines 5–69](../math/FINITE_OBSERVATIONS_AND_LIMITS.md?plain=1#L5-L69)
Registered prerequisites include SI.01, SI.07, SI.12.

### SI.14 · Precision thresholds for integer laws and modular returns

**Source only.** Optimal precision and higher-order factor examples. Four Lean statements on valuation guard and ambiguity. No general factoring time bound.

[Written statement and proof, lines 71–203](../math/FINITE_OBSERVATIONS_AND_LIMITS.md?plain=1#L71-L203)
Registered prerequisites include SI.02, SI.08, SI.13.

### SI.15 · SAT, zero energy and local barriers

**Source only.** Written rounding, mean-field obstruction, recovery and affine cover lower bound with exact parity checks. No unrestricted complexity conclusion.

[Written statement and proof, lines 205–251](../math/FINITE_OBSERVATIONS_AND_LIMITS.md?plain=1#L205-L251)
Registered prerequisites include SI.06, SI.09, SI.13.

### SI.16 · Recovering hidden equations and multipliers

**Source only.** Written signed system and cubic Pfaffian recovery with five Lean lemmas on branch logic and transitivity.

[Written statement and proof, lines 253–403](../math/FINITE_OBSERVATIONS_AND_LIMITS.md?plain=1#L253-L403)
Registered prerequisites include SI.09, SI.15.

### SI.17 · Polynomial counting with arbitrary affine terms and missing relations

**Source only.** Written polynomial counting proof, fixed-field extension and missing-relation bound. Three Lean theorems certify the numerical inequality given dimension bounds. Only binary algorithms implemented.

[Written statement and proof, lines 405–499](../math/FINITE_OBSERVATIONS_AND_LIMITS.md?plain=1#L405-L499)
Registered prerequisites include SI.13, SI.16.

### SI.18 · Two link orientations and the Wilson transfer gap

**Source only.** Four-dimensional strong-coupling Wilson lattice transfer, written analysis and three Lean arithmetic bounds. No continuum result.

[Written statement and proof, lines 501–581](../math/FINITE_OBSERVATIONS_AND_LIMITS.md?plain=1#L501-L581)
Registered prerequisites include SI.03, SI.10, SI.13.

### SI.19 · Compatible escape flows and the integer limit

**Source only.** Exact stochastic variational formula, port test and deterministic bounded-correction exclusion. Seven Lean lemmas on finite tables and energy identities. Neither Collatz question resolved.

[Written statement and proof, lines 583–754](../math/FINITE_OBSERVATIONS_AND_LIMITS.md?plain=1#L583-L754)
Registered prerequisites include SI.11, SI.13.

### SI.20 · Finite determination of infinite quadratic families

**Source only.** Finite records, preservation of zero sets and affine targets, delayed contradiction and conditional counting for infinite index types. No uniform stopping oracle.

[Written statement and proof, lines 7–45](../math/VERIFIED_STRUCTURED_COUNTING.md?plain=1#L7-L45)
Registered prerequisites include SI.01, SI.13, SI.17.

### SI.21 · Certified recovery, obstruction and the counting tree

**Source only.** Finite row recognition and a dual witness of failure in a supplied frame. Exact structural count bounds from the original source. Frame discovery and bit complexity remain separate.

[Written statement and proof, lines 47–168](../math/VERIFIED_STRUCTURED_COUNTING.md?plain=1#L47-L168)
Registered prerequisites include SI.13, SI.16, SI.17, SI.20.

### SI.22 · Optimal affine partitions of three blocks

**Source only.** Lean verifies the exact minimum 2t for disjoint affine partitions, the 766-witness count and a mixed 24-bit instance with certified optimum 16. No priority claim.

[Written statement and proof, lines 170–222](../math/VERIFIED_STRUCTURED_COUNTING.md?plain=1#L170-L222)
Registered prerequisites include SI.17, SI.21.

### SI.23 · When multiplication replaces partitioning

**Source only.** Exchange criterion, product and XOR transport, diagonal discrepancy and exponential lower bound even for overlapping affine covers. No general SAT complexity conclusion.

[Written statement and proof, lines 224–263](../math/VERIFIED_STRUCTURED_COUNTING.md?plain=1#L224-L263)
Registered prerequisites include SI.15, SI.21, SI.22.

### SI.24 · Executable quadratic counting and circuit witnesses

**Source only.** Exact executable solver, exponential upper and lower examples and a separate structural bound. Machine costs are outside the kernel claims.

[Written statement and proof, lines 265–299](../math/VERIFIED_STRUCTURED_COUNTING.md?plain=1#L265-L299)
Registered prerequisites include SI.17, SI.21, SI.22, SI.23.

### SI.25 · Quadratic graphs and the exact MAX-3-SAT price

**Source only.** Exact affine cost via common isotropic dimension. Clause reduction, amplification, numerical recovery and its endpoint. Complexity consequences use standard finite encodings.

[Written statement and proof, lines 301–343](../math/VERIFIED_STRUCTURED_COUNTING.md?plain=1#L301-L343)
Registered prerequisites include SI.20, SI.22, SI.23, SI.24.

### SI.26 · A sharp joint error threshold

**Source only.** Strict quarter threshold for arbitrary edge-product graphs. No claim of a polynomial acquisition algorithm or that the endpoint is sharp on clause graphs.

[Written statement and proof, lines 345–385](../math/VERIFIED_STRUCTURED_COUNTING.md?plain=1#L345-L385)
Registered prerequisites include SI.25.

### SI.27 · Clause search and the cost of choosing

**Source only.** Executable SAT witness recovery by dominance, width examples, conditional coarse scores, sharp retention and a restricted query lower bound. P versus NP remains unresolved.

[Written statement and proof, lines 387–445](../math/VERIFIED_STRUCTURED_COUNTING.md?plain=1#L387-L445)
Registered prerequisites include SI.01, SI.06, SI.23, SI.24, SI.25, SI.26.
