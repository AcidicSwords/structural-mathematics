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
| SAT.25 | Every binary word has exact nonzero iff existing CNFSAT semantics, malformed rejection, and bounds 31N+1 cells / 122N+2 local vertices | SignedSourceAdapter |
| SAT.26 | Original exact-tick alphabet lift and retraction; finite alphabet with two distinct letters has signed-clock criterion iff pinned binary P=NP | AlphabetProjection |
| SAT.27 | Actual typed graph allocation, full wire-state contraction, open deletion signatures and free-port closing; single use/disjointness; concrete data bounds and unit-wire coefficient alphabet | AllocatedGraphNetwork, AllocatedGraphExamples, OpenGraphNetwork, OpenGraphExamples |
| SAT.28 | Support quotient for nonnegative continuations; projective quotient for signed continuations; compact full-port selector, actual source profiles and zero-only linear dimension bound | ContextualZero, SparseContinuation, SourceProfileDistinction, ZeroOnlyLinearInterface |
| SAT.29 | All-word finite count bound and explicit linear-bit modulus; constructive prescribed count CNF and disjoint satisfiability-preserving fixed-modulus padding | ExactCountSpectrum, ModularReadout, ModularPadding |
| SAT.30 | Matching recurrence ring transfer and denominator clearing, coprime modular zero law, actual allocated-program denominator discharge; source-tensor correspondence explicit | MatchingModularArithmetic, MatchingWordReadout, AllocatedModularReadout |

The complete source has **3,819 audited endpoints**, adding
180 in 15 modules, and 76 semantic false controls.
The preceding 3,639-endpoint signed-representation checkpoint is preserved.
See [the executed receipt](../applications/sat_compiler/evidence/current/consolidation_receipt.json),
[the exact signatures](../applications/sat_compiler/evidence/current/signatures.log),
[the independent fidelity review](../applications/sat_compiler/decision_push/INDEPENDENT_FIDELITY_REVIEW.md),
and [the current report](../applications/sat_compiler/CURRENT_RESEARCH.md).

SAT.26 constructs actual machines and preserves physical ticks. Its P and NP
classes remain pinned binary definitions; it supplies an equivalent target
over every finite alphabet of the required cardinality, without asserting a
separate general NPOver block-recoding development.

SAT.27 removes the generic graph allocation/renaming and open-signature gap.
A source-to-typed-program construction with complete incidence and summation
correspondence to wordNetwork remains separate. Open union/product and the
recursive reification of the existing tensor construction are not inferred
from the closing law alone. Unit wires are required for the fixed output
coefficient alphabet; arbitrary rational inputs have their own bit sizes.

SAT.28 distinguishes the actual continuation grammar. It permits decision-only
support compression at nonnegative logical boundaries. It does not impose the
signed projective requirement there, and its linear dimension theorem is not
an unrestricted time lower bound.

SAT.29 fixes an exact finite-bit residue specification without providing an
efficient residue evaluator. Its fixed-modulus padding does not refute adaptive
source-dependent moduli. SAT.30 clears through integers before finite-ring
reduction and retains coprimality, count bounds and source correspondence.
It assumes no map from all rationals into a finite ring.

No uniform polynomial zero evaluator, unrestricted all-machine separation,
physical polynomial-cost source-to-graph theorem, or P-versus-NP resolution is
asserted. The earlier conditional charged-composition theorem remains scoped
by its original total-cost and closure hypotheses.

New dependencies: SAT.15,SAT.25 -> SAT.26;
SAT.20,SAT.22 -> SAT.27;
SAT.20,SAT.23 -> SAT.28;
SAT.23,SAT.25 -> SAT.29;
SAT.25,SAT.27,SAT.29 -> SAT.30.
The complete dependency map and retained prior contracts are in the application
index; the original source contracts remain in [the historical index](CONTRACTS.md).
