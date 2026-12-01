# Autonomous campaign checkpoint

## Current position

4 of 20 required tasks have current evidence. The latest verified task is `research_corpus_bridge`. The next task is `research_macro_generation`.

Work on `research/operator-observation` starts from public main at `40b196ca7e1fddf12b9b2406ef10e874c71c9b49`, which contains the required baseline `92c5680ffe010ec4654631b7dacca86b510c63b1`. The release verifier checked all 166 original files. The pinned Lean, Mathlib and SymPy versions are unchanged.

## Verified results

- **research_calculus_kernel**. Established the abstract conditional-rule kernel, semantic soundness/completeness, cut, conservative macro extension, forward rule transport and finite-support decision theorem. [Record](records/research_calculus_kernel.json)
- **research_conditional_boundary**. Established exact minimal-support boundaries, residual and revocation laws, actual Horn specialization, contextual characterization and fixed-action-cost transfer. [Record](records/research_conditional_boundary.json)
- **research_planning_reference**. Implemented and exercised the finite symbolic planner, exact support reference and independent source-bound plan replay. [Record](records/research_planning_reference.json)
- **research_corpus_bridge**. Proved sound admission of two CO.03 rules from the actual serialized source, common detector chart and mathematically checked premises over ZMod 8. For the retained source, every pair agrees on every future protected output exactly when its x and 4y coordinates agree. [Record](records/research_corpus_bridge.json)

## Evidence and continuation

Both matrix pullbacks, the protected row, generation and ground coordinate equality are checked on the parsed data at the zero ideal. The all-pairs proof uses the same parsed witness. Twelve kernel rejection cases cover forged or incomplete rules, stronger consumers, changed sources and incompatible witnesses. A freshly verified hidden-coordinate change succeeds. The finite fixture count and the general DVR campaign remain distinct.

The integrated gate ran `python tools/check_workbench.py --regressions --log-dir check-logs`. [Full gate](../verification/corpus-admission/run.log) · [Reviewed types and axioms](../verification/corpus-admission/axioms.log) · [Declaration ledger](../docs/workbench_ledger.json)

Use the admitted prefix and horizon rules to generate a macro from its own declared premises. Verify its expansion in the original palette and measure the cost of retaining it.

Run `python tools/research.py check` and `python tools/research.py next` for the live task and its criteria. The four optional frontiers remain separately scheduled.
