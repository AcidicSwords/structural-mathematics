# Current SAT compiler contracts

This scoped continuation registry follows SI.27 without changing the immutable
release registry or reclassifying its historical proof coverage. Its full
declaration inventory, source hashes and hypotheses are in
[THEOREM_INDEX.json](../applications/sat_compiler/THEOREM_INDEX.json).

| Contract | Preserved consequence and hypotheses | Evidence |
|---|---|---|
| SAT.01 | Matching and exact boundary checkpoint; ownership, looplessness, clique partition, shared witnesses, and true lift weights retained | [Checkpoint report](../applications/sat_compiler/CHECKPOINT_MATCHING_BOUNDARY.md) |
| SAT.02 | Hall separators and checked ordinary clauses; all candidate coverage and positive demand pins checked; arbitrary same-witness goals preserved | SymbolicHall, HallCubes, HallControls |
| SAT.03 | Sound accumulated learning and explicit global coverage; finite progress; parameter DPLL and complete tree reader are separate executable algorithms | HallLearning and hall_learning.py |
| SAT.04 | Exchange, twin and pure elimination; explicit reconstruction, repair-closed goals, no revival, exact conditional twin weights and cumulative source scans | Six boundary modules and parameter_elimination.py |
| SAT.05 | Pin-profile dominance, fiber injection, equal-profile bijection; target safety and every exterior atom retained; exterior-invariant goals | PinProfile and PinProfileControls |
| SAT.06 | Source-derived prefix transition, legality, equality congruence and simulation under every common future choice | PrefixProfile |
| SAT.07 | Direct weighted profile acquisition and existence frontier; exact merge and dominance-pruning interfaces remain distinct | [Current report](../applications/sat_compiler/CURRENT_RESEARCH.md), finite reference and mutation checks |
| SAT.08 | Complete valid-CNF construction and full-incidence component composition with all materialized acquisition/search costs charged | compiler_frontier.py, written algorithm proof, replay receipts |

The current complete source has 3,210 audited endpoints, including 157 new
endpoints in 13 modules. See the [executed whole-source receipt](../applications/sat_compiler/evidence/current/consolidation_receipt.json)
and [exact new theorem signatures](../applications/sat_compiler/evidence/current/signatures.log).

SAT.07–08 use the kernel-checked semantic laws, but no kernel proof of the full
Python interpreter or its bit-machine runtime is claimed. Their implementation
validation and written cost theorem are separately recorded. The resulting
algorithm is complete for every translated CNF. Its total cost is polynomial
in the input and its materialized state/search trace; a universal polynomial
bound on that trace is not established.

Dependencies: SI.27 -> SAT.01; SAT.01 -> SAT.02, SAT.04, SAT.05;
SAT.02 -> SAT.03; SAT.05 -> SAT.06; SAT.06 -> SAT.07;
SAT.01, SAT.04, SAT.07 -> SAT.08. The preceding source contracts remain
accessible through [the historical contract index](CONTRACTS.md).
