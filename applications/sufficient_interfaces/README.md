# Sufficient interfaces: proofs, acquisition, and completion

## Current SAT compiler continuation

The next source-acquired SAT development is in
[applications/sat_compiler](../sat_compiler/README.md). Its current whole-source
Lean 4.36 audit covers 3,210 endpoints, including the recovered matching/boundary
checkpoint and 157 new Hall, elimination, profile and composition endpoints.
The [current report](../sat_compiler/CURRENT_RESEARCH.md) and
[scoped contract index](../../docs/SAT_COMPILER.md) retain all matching and
receiver hypotheses, distinguish existence from counting, and charge the entire
acquisition/search trace. No universal polynomial total SAT bound is claimed.
The Lean 4.19 results and counts below describe their own retained editions.

The application connects the repository's contextual quotient, FI.02 return acquisition, nonlinear observers, quartic boundary calculus, arithmetic precision, and shared-witness requirements. It contains executable source certificates, not a general-purpose solver for the open problems.

## SAT decision and the cost of an affine representation

[SI.24–27](../../math/VERIFIED_STRUCTURED_COUNTING.md) adds **277 audited public theorems in 49 modules** to the previous 324. All 601 public theorems across 99 auxiliary modules were rebuilt. All 27 suites passed. The first 87 predate the counting series and the remaining 514 are indexed in [counting_index.json](evidence/counting_index.json).

Start at [Resolution](formal/Resolution.lean). [Frontier](formal/Frontier.lean) is an executable 3-SAT solver returning a checked assignment. [Orders](formal/Orders.lean) demonstrates why order matters. [NetSolve](formal/NetSolve.lean) handles circuit counts and witnesses. [QuadraticPrice](formal/QuadraticPrice.lean), [SatCost](formal/SatCost.lean) and [Near](formal/Near.lean) connect exact and approximate representations to MAX-3-SAT. [Flip](formal/Flip.lean) proves the joint error bound. [SignalShare](formal/SignalShare.lean) and [SignalSharp](formal/SignalSharp.lean) give a sharp coarse-selection guarantee. [Blind](formal/Blind.lean) limits membership-query search, and [PairPorts](formal/PairPorts.lean) limits preservation of the full completion relation. Neither is a general computational lower bound.

The formal results are combinatorial. No uniform polynomial-time bound for general SAT is claimed. Axioms and full signatures appear in [lean_receipt.json](evidence/lean_receipt.json). Earlier counts describe their respective revisions.

## Verified structured counting

[SI.20–23](../../math/VERIFIED_STRUCTURED_COUNTING.md) extends the auxiliary Lean 4.19 development with **237 public theorems in 37 new modules**. All 324 names across 50 modules were rebuilt with a clean temporary import path. All 27 application suites also passed. Earlier counts below describe their own editions.

| Question | Entry point |
|---|---|
| Can one list of actual rows preserve even infinitely many available equations? | [InfiniteRows](formal/InfiniteRows.lean) and [Windows](formal/Windows.lean) |
| Which lifts can we acquire from the source? | [Discover](formal/Discover.lean), [FromSource](formal/FromSource.lean), [three-bit demonstration](formal/AcqDemo.lean) |
| Does the whole tree fit the claimed budget? | [JointBound](formal/JointBound.lean), [Plan](formal/Plan.lean), [SI17](formal/SI17.lean), [NoTrap](formal/NoTrap.lean) |
| Can the observed 17 pieces be improved? | [16-piece construction](formal/PairCover.lean), [lower bound](formal/PriceLower.lean), [affine mixing](formal/MixedDemo.lean) |
| When does factoring the count replace an exponential partition? | [Product](formal/Product.lean) and [PairBarrier](formal/PairBarrier.lean) |

Start at [SI17Audit](formal/SI17Audit.lean) for the two aggregate theorems. The count and the optimality result are kernel statements. The row recognition procedure is executable. The tree proof is structural and uses classical choices. There is no kernel claim about the runtime of the Python solver, recovery of a hidden frame, or arbitrary SAT. See [the theorem index](evidence/counting_index.json) and [full signatures and axiom report](evidence/lean_receipt.json). In the index, project constants record direct references from the elaborated terms within the counting namespaces. The next named dependencies trace through auxiliary constants to named results. Standard library constants are excluded.

## Finite observations and limits

[SI.13–19](../../math/FINITE_OBSERVATIONS_AND_LIMITS.md) adds seven chapters and seven new application suites. That edition covered 27 suites and 87 declarations across 13 Lean 4.19 modules. The numbers below for prior editions are historical subsets.

| Record | Run from this directory | What the new Lean modules establish |
|---|---|---|
| SI.13 | finite_tests.py | FiniteDecision, 7 results on decision trees, transport and greatest fixed point |
| SI.14 | check_precision.py | Precision, 4 results on precision thresholds and infinite stream ambiguity |
| SI.15 | finite_tests.py | Written proof and executable parity checks |
| SI.16 | check_verifier.py and hidden_phase.py | Verifier, 5 results on signed splitting and implication |
| SI.17 | adaptive.py and missing.py | Debit, 3 results on the numerical potential from the joint bounds |
| SI.18 | finite_tests.py | WilsonRows, 3 results on cleared integer inequalities |
| SI.19 | flow.py | PortFlow, 7 results on a telescope and specific integer tables |

Read evidence/replay.json for the exact outputs and evidence/lean_receipt.json for elaborated signatures and axioms. The analytic, algebraic and complexity arguments in the chapters are written proofs. The original protected workbench was not recompiled. No competition entry was submitted.

## Earlier joint experiments

[Joint experiments, SI.07–12](../../math/JOINT_EXPERIMENTS.md) continues the six preceding records. The guide, evidence and formal declarations live in this application. The records use one shared witness wherever the source requires it.

| Claim | Source replay | Formal scope |
|---|---|---|
| SI.07: exact replacement in a joint experiment | Prior contextual examples plus the tests below | Written |
| SI.08: aligned scalar gcd acquisition; ordered interfaces | check_integer_interfaces.py, aligned_focus.py | RegularFilter.lean: 5 cancellation and adaptive-search theorems |
| SI.09: common isotropic subspace, iterative compression, verifier counting | check_cubic_ports.py | PhaseSum.lean: 5 phase and collision theorems |
| SI.10: two-loop gap above 11 across [0,20], above 12 at 10 | two_loops.py, reviews/review_checks.py | Written spectral argument with rational certificates |
| SI.11: first-ascent accounting for the stochastic walk | record_gate.py | RecordGate.lean: 10 integer gate theorems |
| SI.12: priced-path and two-paid-gate classification | check_priced_receivers.py | PricedReceiver.lean: 6 general path and lifting theorems |

The linear-algebraic, complexity, analytic and application-specific conclusions in the middle column are **not** attributed to the Lean modules. The 20 suites include the prior 13. The earlier audit included 58 declarations over seven Std-only modules: 26 new, 32 retained. Scripts live here; proofs and axiom probes are in formal/ and generated certificates are in evidence/ or reviews/.

## Mathematical entry points

- [Maintained continuation: SI.01–SI.06](../../math/OPERATOR_CLOSED_INTERFACES.md): complete new proofs and worked examples.
- [Arithmetic, wave, factoring, gauge, and absorption foundations](../../math/RELATIONAL_FOUNDATIONS.md): the preceding fifteen-part consolidated development, preserved as the premise document.
- [Pinned repository connections](../../docs/sufficient_interface_connections.json): actual source commits, byte hashes, record identifiers, and the new consequences that use them.
- [Active contract index](../../docs/CONTRACTS.md#si): exact written and formal scopes in the existing project workflow.

The earlier foundation proofs and executable sources are brought into this application so that C4/C2 filtering, Pell factor witnesses, and the infinite-tail one-plaquette calculation have their premises and verification code alongside the new continuation. Historical external-source audits retain their original scope; importing their records is not a fresh certification of those external claims.

## Results that compose

| Acquired object | Exact consequence | Implementation / source record |
|---|---|---|
| A proposed recurrence plus a source-derived residual horizon | All future scalar observations, or an actual short counterexample | `certified_recurrence.py`, SI.02 |
| A previously explained polynomial factor | Residual minimal polynomial `mu / gcd(mu, f)`, retaining multiplicity | SI.02 and its exact checks |
| A C4/C2 deck involution | The old-factor projector with a smaller sufficient 2-adic precision budget than the displayed spectral formula | SI.02, `foundations/adelic_and_curve_checks.py` |
| A passive boundary response and admitted input/initial-state ports | Exact memory, a minimal symmetric cable quotient, reconstructed capacitance, and feedback-safe composition | SI.03, `dynamics_checks.py` |
| A paired hidden excursion | Second-order closed response, first-order hidden-source response, and a positive Gram certificate of exact transparency | SI.04, `paired_returns_checks.py` |
| A source-local four-leg Gaussian residual | Exact Pfaffian closure, a distinguishing continuation, or an expansion parameterized by actual defects | SI.05, `puzzle_interfaces.py` |
| A source-bound PSD slack plus an integer parity image and common signs | An exact discrete optimum beyond the continuous relaxation | SI.06, `puzzle_interfaces.py` |

The 101-vertex fan certificate proves a maximum cut of 100 from the original 150 edges and an attaining sign vector, without enumerating assignments or solving an SDP. The five-vertex regrouping example improves a valid bound of 20 to the attained bound of 18 on the same weighted source graph. These examples illustrate a structured certificate family; they do not establish efficient acquisition for general MAX-CUT.

The earlier factoring code receives no factorization as an algorithm input. Its Pell/Cayley construction has explicitly conditional success and acquisition costs. The gauge certificate covers the full infinite character tail of one specified SU(2) one-plaquette Hamiltonian. SI.10 adds a specified coupled block. SI.18 gives a volume-uniform strong-coupling lattice bound. A continuum mass gap remains a separate obligation.

## Replay

Python 3 with SymPy is required for the symbolic verification scripts. The reusable recurrence and puzzle certificate routines use Python's standard library.

For the competition replay the local Git object database must contain commit 25f1e77b3a1ba2b40e1db8184029dc70ef9dcba4 (competition/quantum). In a shallow or single-branch checkout fetch that branch first. In a standalone archive pass --source-repo /path/to/full/checkout to verify_all.py. Neither the official contest datasets nor the Lean runtime are redistributed. The other scripts may be run individually without this Git history.

From the repository root:

```bash
python applications/sufficient_interfaces/verify_all.py
```

To also freshly compile all auxiliary proof modules, supply a Lean 4.19.0 executable:

```bash
python applications/sufficient_interfaces/verify_all.py --lean-bin /path/to/lean
```

The auxiliary audit can be run alone:

```bash
python applications/sufficient_interfaces/verify_lean.py --lean-bin /path/to/lean
```

Receipts are in `evidence/replay.json` and `evidence/lean_receipt.json`. Individual new calculation receipts are in `evidence/`; the prior foundation scripts retain their local result filenames. No compiled `.olean` objects are tracked; the auxiliary verifier uses a temporary build directory.

## Exact formal scope

The three earlier Std-only modules contain 32 named theorems: eight new recurrence/finite-window declarations, eight prior observer-closure declarations, and sixteen prior composition/normalization declarations. Their elaborated types and axiom dependencies are retained by the verifier. Only Lean's three standard axioms are permitted; several declarations use fewer or none.

The new recurrence kernel assumes the global recurrence law whose finite consequences it proves. It does not formalize the polynomial gcd theorem, Cayley–Hamilton acquisition bridge, Python checker, analytic Schur estimates, Pfaffian identities, or PSD/parity theorem. Those have written proofs and exact executable checks. The main workbench is unchanged at the Lean source level; its historical kernel transcripts remain separate from this fresh auxiliary replay.

## Scope and next decisive obligations

For factoring, acquire useful source filters and nonunit distinctions at a cost controlled for broad inputs, while retaining prime-power precision. For gauge theory, control the actual response and reconstructed norm uniformly when physical blocks are coupled. For counting, acquire a compact nonlinear family with a bounded, source-certified defect cost. For optimization, acquire a useful positive slack and arithmetic residual bound, then lift the result to one common literal witness.

These are concrete acquisition and composition targets. A compact representation, a finite fitted pattern, a small defect in a neutral mode, or a relaxed optimum alone is not a completed certificate.
