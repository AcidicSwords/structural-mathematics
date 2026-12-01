# Autonomous campaign checkpoint

## Current position

5 of 20 required tasks have current evidence. The latest verified task is `research_macro_generation`. The next task is `research_planner_soundness`.

Work on `research/operator-observation` starts from public main at `40b196ca7e1fddf12b9b2406ef10e874c71c9b49`, which contains the required baseline `92c5680ffe010ec4654631b7dacca86b510c63b1`. The release verifier checked all 166 original files. The pinned Lean, Mathlib and SymPy versions are unchanged.

## Verified results

- **research_calculus_kernel**. Established the abstract conditional-rule kernel, semantic soundness/completeness, cut, conservative macro extension, forward rule transport and finite-support decision theorem. [Record](records/research_calculus_kernel.json)
- **research_conditional_boundary**. Established exact minimal-support boundaries, residual and revocation laws, actual Horn specialization, contextual characterization and fixed-action-cost transfer. [Record](records/research_conditional_boundary.json)
- **research_planning_reference**. Implemented and exercised the finite symbolic planner, exact support reference and independent source-bound plan replay. [Record](records/research_planning_reference.json)
- **research_corpus_bridge**. Proved sound admission of two CO.03 rules from the actual serialized source, common detector chart and mathematically checked premises over ZMod 8. For the retained source, every pair agrees on every future protected output exactly when its x and 4y coordinates agree. [Record](records/research_corpus_bridge.json)
- **research_macro_generation**. Generated and replayed an observed two-step macro from its four declared assumptions. Proved conservative extension and the residual-support law for checked macros, and applied the serialized trace to the parsed CO.03 source. [Record](records/research_macro_generation.json)

## Evidence and continuation

The macro has a derivation in the original palette from its own hypotheses. Ground use rechecks the parsed source and common chart. Across all 16 optional-input subsets, retained queries used 16 premise-set tests against 36; unrestricted search inspections increased from four to six. Conservation of derivability alone provides no cost guarantee.

The integrated gate ran `python tools/check_workbench.py --regressions --log-dir check-logs`. [Full gate](../verification/research-macros/run.log) · [Reviewed types and axioms](../verification/research-macros/axioms.log) · [Declaration ledger](../docs/workbench_ledger.json)

Connect paid plan replay to the admitted corpus. Certify optimality by a checked lower bound over every enabled transition, including zero-cost, unreachable and feasible nonoptimal cases.

Run `python tools/research.py check` and `python tools/research.py next` for the live task and its criteria. The four optional frontiers remain separately scheduled.
