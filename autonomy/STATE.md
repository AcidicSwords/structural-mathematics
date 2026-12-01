# Autonomous campaign checkpoint

## Current position

11 of 20 required tasks have current evidence. The latest verified task is `obs_precision_quotient`. The next task is `op_residue_lifting`.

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
- **op_rank_factorization**. Proved that rank at most k is exactly rectangular factorization through k rows, including zero and padded factors. Converted finite PID trace and valuation separation to intrinsic rank tests and established hull saturation at the smaller matrix dimension. [Record](records/op_rank_factorization.json)
- **op_optimal_alphabet**. Constructed an optimal shared-probe alphabet over every finite field and proved the matching dimension lower bound, including rectangular shapes and dependent probe rows. [Record](records/op_optimal_alphabet.json)

## Evidence and continuation

The carrier is the actual image modulo its intersection with coordinatewise ideal precision. The universal statement covers precision zero and the empty detector basis. A single fixed initial state has its own reachable image.

The integrated gate ran `python tools/check_workbench.py --regressions --log-dir check-logs`. [Full gate](../verification/precision-quotient/run.log) · [Declaration ledger](../docs/workbench_ledger.json)

Derive the Smith cardinality for the actual quotient and preserve source and uncertainty bindings in the executable checker.

Run `python tools/research.py check` and `python tools/research.py next` for the live task and its criteria. The four optional frontiers remain separately scheduled.
