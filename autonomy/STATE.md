# Autonomous campaign checkpoint

## Current position

20 of 20 required tasks have current evidence. The compiler release is complete. Subsequent research addresses the original source mathematics in the checkpoints below.

Work on `research/operator-observation` starts from public main at `40b196ca7e1fddf12b9b2406ef10e874c71c9b49`, which contains the required baseline `92c5680ffe010ec4654631b7dacca86b510c63b1`. The release verifier checked all 166 original files. The pinned Lean, Mathlib and SymPy versions are unchanged.

## Verified results

- **research_calculus_kernel**. Established the abstract conditional-rule kernel, semantic soundness/completeness, cut, conservative macro extension, forward rule transport and finite-support decision theorem. [Record](records/research_calculus_kernel.json)
- **research_conditional_boundary**. Established exact minimal-support boundaries, residual and revocation laws, actual Horn specialization, contextual characterization and fixed-action-cost transfer. [Record](records/research_conditional_boundary.json)
- **research_planning_reference**. Implemented and exercised the finite symbolic planner, exact support reference and independent source-bound plan replay. [Record](records/research_planning_reference.json)
- **research_corpus_bridge**. Proved sound admission of two CO.03 rules from the actual serialized source, common detector chart and mathematically checked premises over ZMod 8. For the retained source, every pair agrees on every future protected output exactly when its x and 4y coordinates agree. [Record](records/research_corpus_bridge.json)
- **research_macro_generation**. Generated and replayed an observed two-step macro from its four declared assumptions. Proved conservative extension and the residual-support law for checked macros, and applied the serialized trace to the parsed CO.03 source. [Record](records/research_macro_generation.json)
- **research_planner_soundness**. Established replay in both directions against paid walks, proved their semantic preservation and a global lower bound through potential_path, and connected feasible, minimum and unreachability verdicts to the actual serialized observation request. [Record](records/research_planner_soundness.json)
- **obs_lattice**. Constructed the actual integral span of all source-word columns, its restricted dynamics, generation, finite search window, and equivariant interpretation. Derived its strict-rank horizon at every ideal, including rank zero. [Record](records/obs_lattice.json)
- **obs_tagged_basis**. Selected a basis of exactly the intrinsic rank from bounded chronological source tags and proved a two-sided seed and closure criterion for the span of submitted tags. [Record](records/obs_tagged_basis.json)
- **obs_precision_quotient**. Identified all protected futures at each ideal with equality in the attained image quotient and proved reduced transitions, output, surjectivity, and minimality over all initial states. [Record](records/obs_precision_quotient.json)
- **obs_smith_count**. Proved the exact Smith cardinality of the attained observation quotient at every natural precision, including zero rank and zero precision. A checked rectangular matrix chart yields the same count. [Record](records/obs_smith_count.json)
- **op_rank_factorization**. Proved that rank at most k is exactly rectangular factorization through k rows, including zero and padded factors. Converted finite PID trace and valuation separation to intrinsic rank tests and established hull saturation at the smaller matrix dimension. [Record](records/op_rank_factorization.json)
- **op_normalized_directions**. Proved the intrinsic normalized-direction criterion, its projective invariance, and the exact minimum generator budget inside a finite free source. [Record](records/op_normalized_directions.json)
- **op_residue_lifting**. Proved the residue annihilator criterion for full integral matrix uncertainty and supplied one common operator witness across all positive precisions. [Record](records/op_residue_lifting.json)
- **op_optimal_alphabet**. Constructed an optimal shared-probe alphabet over every finite field and proved the matching dimension lower bound, including rectangular shapes and dependent probe rows. [Record](records/op_optimal_alphabet.json)
- **op_stress_transfer**. Lifted the optimal rectangular field alphabet to the full integral uncertainty lattice and proved a matching generator bound. For normalized square systems, one finite variant attains the full affine worst entry valuation on every fixed parent word. [Record](records/op_stress_transfer.json)
- **compiler_reference**. Built an exact candidate constructor on finite prime-integral rational matrices. It selects actual source tags, checks integral closure, exports invertible Smith changes, and constructs rectangular linearized-polynomial alphabets. [Record](records/compiler_reference.json)
- **compiler_checker**. Implemented source-bound Lean replay of rational matrix certificates, finite-precision all-word observations, actual state counts, ground queries and independently chosen rectangular affine uncertainty at every precision. [Record](records/compiler_checker.json)
- **compiler_integration**. Joined exact construction, source-bound certificate replay, compact Smith-coordinate execution and a second checked replay of the submitted state, word and output. [Record](records/compiler_integration.json)
- **lifecycle_benchmarks**. Measured construction, kernel replay, retained queries, richer probes, invalid certificates and repairs on the exact same inputs. Retained two-mode execution was faster on the measured batch, while the rectangular observation was slower; the analytic unrestricted-entry RS.04 method was fastest on the square workload. [Record](records/lifecycle_benchmarks.json)
- **campaign_release**. Released the checked compiler for explicit prime-integral rational observation systems and optional independent rectangular full-matrix uncertainty, with reproducible construction, source-bound replay, exact arithmetic, scoped counterexamples and workload measurements. [Record](records/campaign_release.json)

## Evidence and continuation

The release gate ran from an independent checkout with its own project build and pinned dependencies. Both examples were replayed there, including a state with coordinate 1/3. The evidence binds accepted soundness statements, a global price lower bound, the supported finite arithmetic domain, and the all-initial-states image. Optional completion, spectral, graph and geometry obligations retain their own frontier status.

The integrated gate ran `python tools/check_workbench.py --regressions --log-dir check-logs`. [Full gate](../verification/compiler-release/run.log) · [Declaration ledger](../docs/workbench_ledger.json)

The required campaign is closed at its declared arithmetic and observation scope. Subsequent entries track the mathematical frontiers.

Run `python tools/research.py check` and `python tools/research.py next` for the live task and its criteria.

## Mathematical checkpoints

**2026-12-01 · Prove bounded orbit lattices and sharp short-word valuation witnesses.** Characterized bounded chronological row orbits by finite generation and finite short-word closure. Derived a source-word basis, full rank for identity seeds and the sharp attainable intercept at every fixed accepted signed rational rate. The original order and signed integer exponents survive a valuation-preserving embedding. The principal valuation ring, positive value of the clearing unit and positive dimension where a witness is promised are explicit. Finiteness of the alphabet is needed for the finite closure test. The variable critical shift and real-rate characterization remain open. The full regression gate passed with 1828 library declarations replayed. [Lean proof](../formal/SpectralCertificates/BoundedOrbitLattice.lean)

**2026-12-01 · Prove exact signed rank-one graph bounds and source-word counterexamples.** Proved that actual independently varying rank-one perturbations are bounded exactly when the nominal system is bounded and the acquired port graph has no negative cycle. Derived the least intercept, endpoint inequalities, short attaining variants and a repeated negative-cycle witness. The signed coupling of actual nominal words determines each edge. Factors and strengths belong to their physical parent letters. Independent occurrence choices realize the short variants. Identically zero couplings have infinite weight; the theorem allows zero ports. The rational rank-two square-zero matrix tests the boundary beyond rank one. The full regression gate passed with 1969 library declarations replayed. [Lean proof](../formal/SpectralCertificates/RankOneGraph.lean)
