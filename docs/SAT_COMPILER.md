# Current SAT compiler contracts

This scoped registry follows SI.27 without changing immutable release bytes
or reclassifying historical proof coverage. Exact declarations, hypotheses,
source hashes and module dependencies are in
[THEOREM_INDEX.json](../applications/sat_compiler/THEOREM_INDEX.json).

| Contract | Protected consequence and hypotheses | Evidence |
|---|---|---|
| SAT.01 | Matching and exact boundary checkpoint; ownership, looplessness, clique partition, shared witnesses, actual lift weights | Matching/boundary checkpoint |
| SAT.02 | Hall separators and source consequence clauses; every candidate and demand pin checked | SymbolicHall, HallCubes, HallControls |
| SAT.03 | Accumulated learning and complete coverage; finite progress without a polynomial iteration claim | HallLearning, explicit DPLL/readers |
| SAT.04 | Exchange/twin/pure elimination; repair-closed receivers, no revival, conditional weights, source scans | Earlier boundary modules |
| SAT.05 | Completed-profile fiber injection and equal-profile bijection; exterior preservation and safety | PinProfile, PinProfileControls |
| SAT.06 | Source prefix transitions, legality, equality congruence and common-suffix simulation | PrefixProfile |
| SAT.07 | Weighted profile acquisition and earlier existence frontier remain distinct | Hall/profile checkpoint |
| SAT.08 | Complete occurrence/profile route and full-incidence composition | Earlier compiler/report and replay |
| SAT.09 | Source-complete minimal guards, canonical all-suffix availability, exact transitions and covered-row omission | GuardAlgebra, GuardSource |
| SAT.10 | Joint injective resource/reservation allocation; empty-guard immunity, future inclusion and semantic chain composition | ResourceRemapping, ResourceControls |
| SAT.11 | Actual implication edges, constructed exact materialized closure, canonical model, binary SAT criterion, finite schedules | BinaryImplication, BinaryAcquisition, BinaryControls |
| SAT.12 | Exponential lower bound for the specified same-suffix/subset signature representation | ContinuationSignatures; occurrence adapter separately written/tested |
| SAT.13 | Exact P=NP equivalence with one actual machine and complete polynomial-budget traces | AcquisitionBudget; universal budget remains a hypothesis |
| SAT.14 | Binary-source/default resource composition with acquisition, checking, hash and reconstruction work charged | Current report, implementation and cost review |
| SAT.15 | Exact binary Cook-machine/checking-relation clocks; solver quantifiers precede all inputs; one-tick pointwise control | MachineQuantifiers and machine audit |
| SAT.16 | Specifically requested transport exists iff source SAT; finite output code and exact binary output length | WitnessTransportAcquisition |
| SAT.17 | Exact shared-assignment conjunction, separate existence readout, additive growth and explicit total charge; true-padded schedule covers every CNF | BalancedClosureGrowth, BalancedCNFComposition |

The complete source has **3,478 audited endpoints**, adding 54 in four
modules, and 66 semantic false controls. The preceding 3,424-endpoint
resource/guard checkpoint is preserved. See the
[executed receipt](../applications/sat_compiler/evidence/current/consolidation_receipt.json),
[exact signatures](../applications/sat_compiler/evidence/current/signatures.log),
and [current report](../applications/sat_compiler/CURRENT_RESEARCH.md).

SAT.09–11 are mathematical source/representation theorems, including a
constructed binary reachability table. SAT.12 is representation-specific.
SAT.13 retains the actual-machine and global-budget quantifiers. SAT.14 and
Python bit costs have written proofs and executable checks, without a
kernel proof of the whole Python interpreter. SAT.15 is a faithful reformulation
of the binary target, not a resolution or an arbitrary-alphabet coding theorem.
SAT.16 proves source semantics and output length, not a physical transducer time
bound. SAT.17 proves a conditional charged-composition theorem: uniform finite
encodings, source acquisition, efficient exact readout, all overhead and actual
machine realization must still be supplied for unrestricted SAT. No universal
polynomial SAT algorithm or unrestricted superpolynomial lower bound is asserted.

Dependencies: SI.27 -> SAT.01, SAT.11, SAT.13; SAT.01 -> SAT.02, SAT.04,
SAT.05, SAT.09; SAT.02 -> SAT.03; SAT.05 -> SAT.06; SAT.06 -> SAT.07;
SAT.01, SAT.04, SAT.07 -> SAT.08; SAT.09 -> SAT.10; SAT.10 -> SAT.12;
SAT.01, SAT.04, SAT.08, SAT.09, SAT.10, SAT.11 -> SAT.14.
SI.27, SAT.13 -> SAT.15; SI.27 -> SAT.16, SAT.17.
The earlier source contracts remain in [the historical index](CONTRACTS.md).
