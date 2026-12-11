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

| SAT.18 | Simultaneous symmetric exchange from actual finite matchings; arbitrary antipodal boundary obstruction above two terminals; Mathlib matching equivalence | MatchingFanout, MatchingFanoutGraph |
| SAT.19 | Correct dual contraction; common invertible basis preserving both pins is monomial; exact hypotheses retained | PinnedBasisObstruction |
| SAT.20 | Exact signed EQ4/OR/wire gadgets; nonzero sum implies matching; nonnegative symmetric support equivalence; actual cancellation witness | SignedMatchingEscape, SignedClauseGadgets, SignedMatchingSoundness |
| SAT.21 | Source-CNF unsatisfiability iff a supplied succinct history obeys every actual transition of a fixed rejector; complete decoding and polynomial description length | SuccinctTraceValidity |
| SAT.22 | Actual weighted pairing recurrence gives insertion, arbitrary cyclic wire expansion, and disjoint-block signature contraction; all endpoint/weight hypotheses explicit | SignedGraphGluing |
| SAT.23 | Concrete copy/negation layers eliminate all unpaired states; exact full-port model-count contraction for every finite CNF; linear structural bounds | SignedTensorAssembly, SignedFactorNetwork, SignedCNFTensorNetwork |
| SAT.24 | Pfaffian minor identity and exact EQ4 obstruction; paired pin refinement; no common invertible rational basis meets EQ4/OR3 parity/quadric requirements | SignedReadoutDiscriminator |
| SAT.25 | Every binary word has exact nonzero iff existing CNFSAT semantics, malformed rejection, and bounds31N+1 cells /122N+2 local vertices | SignedSourceAdapter |

The complete source has **3,639 audited endpoints**, adding
161 in 13 modules, and 70 semantic false controls.
The preceding 3,478-endpoint uniform-composition checkpoint is preserved. See the
[executed receipt](../applications/sat_compiler/evidence/current/consolidation_receipt.json),
[exact signatures](../applications/sat_compiler/evidence/current/signatures.log),
[independent fidelity review](../applications/sat_compiler/forcing_push/FINAL_FIDELITY_REVIEW.md),
and [current report](../applications/sat_compiler/CURRENT_RESEARCH.md).

SAT.18 is specific to ordinary matching existence at deletion boundaries.
SAT.20 crosses that boundary using exact signed sums, whose nonzero readout
cannot be replaced by matching feasibility. SAT.22 proves generic graph
composition; SAT.23 proves the complete physical-port tensor construction.
A concrete global graph allocation and its identification with that tensor
are a separate formal interface. The Python compiler supplies an implemented
allocation, a written correctness/size proof, checked interface data and finite
exact tests; it is not a Lean-verified Python program.

SAT.25 closes the semantic and structural input-size bridge for every binary
word. These are description bounds, not bounds for evaluating the resulting
contraction. SAT.24 excludes the stated common rational physical-wire basis
mechanism, not complex bases, arbitrary larger encodings, or every algorithm.
SAT.21 exposes the universal verification obligation in a supplied compact
history; it is not an unrestricted time lower bound.

SAT.13 and SAT.15 retain actual deterministic machines, all polynomial clocks,
and the uniform quantifier order. SAT.17 remains the preceding conditional
charged-composition theorem. No uniform polynomial nonzero evaluator for the
translated signed family, arbitrary-alphabet machine simulation, or resolution
of P versus NP is asserted.

Dependencies: SI.27 -> SAT.01, SAT.11, SAT.13; SAT.01 -> SAT.02, SAT.04,
SAT.05, SAT.09; SAT.02 -> SAT.03; SAT.05 -> SAT.06; SAT.06 -> SAT.07;
SAT.01, SAT.04, SAT.07 -> SAT.08; SAT.09 -> SAT.10; SAT.10 -> SAT.12;
SAT.01, SAT.04, SAT.08, SAT.09, SAT.10, SAT.11 -> SAT.14;
SI.27, SAT.13 -> SAT.15; SI.27 -> SAT.16, SAT.17;
SAT.01 -> SAT.18; SAT.18 -> SAT.19, SAT.20;
SI.27, SAT.15 -> SAT.21; SAT.20 -> SAT.22, SAT.23;
SAT.19, SAT.20 -> SAT.24; SI.27, SAT.23 -> SAT.25.

The earlier source contracts remain in [the historical index](CONTRACTS.md).
