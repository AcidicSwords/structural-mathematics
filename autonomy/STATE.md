# Autonomous campaign checkpoint

## Current position

7 of 20 required tasks have current evidence. The latest verified task is `obs_lattice`. The next task is `op_rank_factorization`.

Work on `research/operator-observation` starts from public main at `40b196ca7e1fddf12b9b2406ef10e874c71c9b49`, which contains the required baseline `92c5680ffe010ec4654631b7dacca86b510c63b1`. The release verifier checked all 166 original files. The pinned Lean, Mathlib and SymPy versions are unchanged.

## Verified results

- **research_calculus_kernel**. Established the abstract conditional-rule kernel, semantic soundness/completeness, cut, conservative macro extension, forward rule transport and finite-support decision theorem. [Record](records/research_calculus_kernel.json)
- **research_conditional_boundary**. Established exact minimal-support boundaries, residual and revocation laws, actual Horn specialization, contextual characterization and fixed-action-cost transfer. [Record](records/research_conditional_boundary.json)
- **research_planning_reference**. Implemented and exercised the finite symbolic planner, exact support reference and independent source-bound plan replay. [Record](records/research_planning_reference.json)
- **research_corpus_bridge**. Proved sound admission of two CO.03 rules from the actual serialized source, common detector chart and mathematically checked premises over ZMod 8. For the retained source, every pair agrees on every future protected output exactly when its x and 4y coordinates agree. [Record](records/research_corpus_bridge.json)
- **research_macro_generation**. Generated and replayed an observed two-step macro from its four declared assumptions. Proved conservative extension and the residual-support law for checked macros, and applied the serialized trace to the parsed CO.03 source. [Record](records/research_macro_generation.json)
- **research_planner_soundness**. Established replay in both directions against paid walks, proved their semantic preservation and a global lower bound through potential_path, and connected feasible, minimum and unreachability verdicts to the actual serialized observation request. [Record](records/research_planner_soundness.json)
- **obs_lattice**. Constructed the actual integral span of all source-word columns, its restricted dynamics, generation, finite search window, and equivariant interpretation. Derived its strict-rank horizon at every ideal, including rank zero. [Record](records/obs_lattice.json)

## Evidence and continuation

Local PID hypotheses give finite generation and freeness of the submodule of the finite ambient module. Infinite alphabets retain the mathematical length bound; exhaustive acquisition requires the explicitly supplied finite action and output lists.

The integrated gate ran `python tools/check_workbench.py --regressions --log-dir check-logs`. [Full gate](../verification/detector-lattice/run.log) · [Reviewed types and axioms](../verification/detector-lattice/axioms.log) · [Declaration ledger](../docs/workbench_ledger.json)

Use the live queue to connect rank-bounded trace functionals to shared matrix factors and to acquire short tagged detector bases.

Run `python tools/research.py check` and `python tools/research.py next` for the live task and its criteria. The four optional frontiers remain separately scheduled.
