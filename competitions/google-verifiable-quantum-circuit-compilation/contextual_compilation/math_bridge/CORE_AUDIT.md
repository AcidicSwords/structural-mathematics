# Mathematical bridge, executed result, and continuation contract

## Outcome

The useful representation found in this investigation is an exact algebra of
input-dependent Boolean functions and fresh measurement-record variables. It
proves the cleanup and coherent phase consistency of the actual public
44-qubit inverse-square-root circuit on all 3,133,452 permitted inputs and all
2^1266 padded measurement records. The executed frozen-source run took 2.306
seconds for this part of verification. The circuit itself is prior work; this
is an independently implemented, self-contained verifier for it. The separate
deterministic phase-accuracy obligation is described in
`../phase_contract/THEORY.md` and must bind the same circuit and input domain.

The mathematical leverage is concrete: the circuit has an enormous set of
measurement transcripts, yet its actual intermediate quantum-wire functions
need at most seven record monomials, its accumulated record-dependent phase
needs at most 365 monomials, and its maximum record degree is four. These are
measured properties of an externally supplied competition circuit. They were
not assumptions imposed on a constructed benchmark. See
`frontier_polynomial_all_branches.json` and
`RECORD_POLYNOMIAL_THEOREM.md` for the result and soundness argument.

No faster competition circuit was established by this verifier. Its result is
not a Lean theorem, an official competition submission, a universal efficient
quantum simulator, or a claim of first all-outcome verification. All-input
truth tables and record-polynomial expansion can be exponential in general.

## Repository and proof-status audit

The inspected mathematical checkout was
`9f707f42fb523d8d30a129b2862f31a52e506eb4`. The required
`python tools/verify_release.py` gate passed for all 166 covered source files
before evidence generation. The original repository was not modified. No Lean
build or kernel replay was rerun during this investigation.

The current authority for proof scope is `WORKBENCH.md`, `docs/CONTRACTS.md`,
`docs/workbench_ledger.json`, and the retained build/audit transcripts, rather
than the preserved historical release ledger alone. At this checkout the index
has 95 source records, 38 checked principal statements, 906 named Lean theorems
mapped to 58 records, and 4,768 declarations recorded as independently replayed.
The ledger's empty `complete_indexed_contracts_verified` list does not retract
those principal proofs: whole source records also contain acquisition,
implementation, complexity, or research claims beyond the reviewed theorem
types. Conversely, the presence of a principal theorem does not verify every
sentence in its source record.

The mandatory mathematical core, notation, FI/OC/CO/RC manuscripts, blueprint,
proof-status documents, active index, and relevant source proofs were reviewed.
The following map identifies which mathematical statements supply a lawful
bridge and which need additional hypotheses. It is not a claim to have
independently replayed every proof in the entire historical corpus.

| Family | Actual mathematical content relevant here | Lawful quantum use and transfer boundary |
| --- | --- | --- |
| IG | Positive arithmetic-circuit occurrence flows, Newton geometry, entropy, finite-scale comparison, and explicit signed-cancellation limits | Useful for positive error envelopes or resource models after establishing positivity. Quantum amplitudes and phase-polynomial coefficients have signs; their cancellation cannot be replaced by positive-support geometry. IG.01–04 and IG.10 have checked principal statements with scoped implementation obligations. |
| RR | Reachable/suffix pairings, contextual ideals, interaction degree, finite intrinsic realization, and modular/valuation profiles | The finite-dimensional reachable-observable idea transfers to a specified linear quantum semantics. Its p-adic rates and integral lattice counts do not themselves bound complex-amplitude error or physical qubits. Several principal RR results are checked; retained HNF acquisition and bit-complexity claims remain separate. |
| SC | Finite lattice horizons, exact valuation critical rates, spectral certificates, and count-graded prime charts | Can certify arithmetic subproblems formulated over the admitted ring. No automatic passage from a non-Archimedean valuation threshold to a complex operator-norm approximation guarantee. Current principal and partial scopes are itemized in the active index. |
| GS / AU / PS / AC | Singular positive systems, elimination, asymptotics, reconstructed arithmetic records, and exact audit breakers | Most GS/PS and reconstructed AC records remain source-only or partial; AC.02 has a checked principal integral suffix horizon. The path-surgery and involution breakers are valuable warnings against importing a plausible numeric admission as a theorem. No direct quantum performance theorem was extracted from these records. |
| RS / OR | Exact uncertainty alphabets, rank-one port graphs, sharp switching/transient statements, and finite homogeneous oracle reconstruction | The operator identity and source-bound certificate pattern is useful. Actual perturbation independence, the valuation carrier, rate scope, and witness realization must be preserved; correlated quantum controls cannot be split into independent errors. |
| FI | Marked-word operator-module factorization, shared-probe hierarchy, trace duality, and correlation limits | FI.01's span identities can be reused over an admitted algebraic carrier. FI.05 proves important probe/trace/rank results but not all stated orbit-horizon claims. Equality of possible probe images of operator families does not mean equality of a particular coherent channel. |
| OC | Exact normalized directions, optimal finite-field rectangular alphabets, residue lifting, and stress-alphabet transfer | OC.01–03 have checked principal statements under their stated hypotheses. Reducing the number of uncertainty generators does not compress a quantum state or give a smaller unitary circuit. Independent occurrence choices are essential in stress transfer; one shared unknown reused at several positions is different. |
| CO | Contextual equality, canonical sufficient representations, finite detector spans, exact attained quotients, completion, and computability limits | This is the strongest conceptual bridge. Declare the actual quantum observations and future contexts, close their dual action, and quotient only their common kernel. A reduced linear predictor is not automatically a physically realizable smaller CPTP system. CO.01–05 have checked principal results with explicit domains and acquisition limits. |
| RC | Sound rule admission, conservative macros, conditional supports, residuals, and rule-preserving transport | Supplies the right evidence architecture: every macro needs its own sound semantic bridge and source binding. The existing CO.03 admission over parsed rational/mod-eight sources is not already a theorem about Kickmix. New quantum rules require new proofs. |

Relevant source anchors are `math/INTERFACES.md`, `math/COMPRESSION.md`,
`math/OBSERVATION.md`, `math/RESEARCH_CALCULUS.md`, the source proofs linked from
`docs/CONTRACTS.md`, and the reviewed formal declarations recorded in the ledger.
The key implementation evidence in this project is independent of the
historical p-adic certificate compiler.

## The exact observation bridge and its necessary breakers

For a finite-dimensional Hilbert space, regard Hermitian matrices as a real
vector space. If future actions are quantum channels E_a and protected outputs
are expectations of observables O_j, define the detector space

    V = span_R { E_w^*(O_j) : every permitted future word w and output j }.

Then two density matrices have identical protected outputs under every
permitted future exactly when their difference annihilates V under the trace
pairing. This follows directly from
`Tr(O_j E_w(rho)) = Tr(E_w^*(O_j) rho)` and linearity. If a proposed finite
detector space contains the outputs and is invariant under every E_a^*, it
contains all such future detectors. A basis and the checked adjoint matrices
therefore give an exact predictive realization. This is the lawful linear
specialization of the CO viewpoint, and standard reachable-observable theory
already studies related constructions.

Three boundaries matter for compilation:

1. **A basis-output test is too weak.** Identity and Z give the same
   computational-basis output probabilities but send |+> to different states.
   A candidate compiler must preserve coherence, not just its classical
   truth table.
2. **One protected context is too weak.** States |+> and |-> agree under a Z
   measurement; a permitted H followed by Z distinguishes them. The detector
   space must be closed under all admitted futures, or the local rewrite must
   be checked against its actual suffix.
3. **Shared variables must remain shared.** For a matrix A, the tied product
   `(r A)(r A)` has coefficient r^2=r for a Boolean r. Replacing the two
   occurrences by independent r and s changes the family and its phase/data
   relations. A reused classical storage slot is likewise not a reused random
   variable: each HMR produces a fresh symbol, while later reads refer to the
   slot's current polynomial.

The complex-matrix example `[[1,1],[0,1]]^n = [[1,n],[0,1]]` also blocks a casual
translation of p-adic boundedness into Archimedean norm boundedness. The integer
entry n remains p-adically bounded while its ordinary magnitude is unbounded.
Any approximation theorem needs its own norm and synthesis error analysis.

## What the implemented algebra actually changes

For the finite admitted domain D, input-dependent coefficients are exact
functions in `Fun(D,F_2)`. Quantum values are sparse elements of

    Fun(D,F_2)[r_1,...,r_m] / (r_i^2-r_i).

Record-dependent phases use the corresponding multilinear functions over
`Fun(D,Z/8)`. The phase unit is a quarter of a half turn. XOR must be lifted
using the exact integer identity

    XOR(t_i) = sum(t_i) - 2 sum(t_i t_j) + 4 sum(t_i t_j t_k)  (mod 8).

All input correlations are preserved because coefficient multiplication is
pointwise multiplication of actual truth tables. The theorem is obtained by
proving the final quantum functions equal the original input and zero scratch,
every scheduled reset is clean, and every nonconstant record coefficient of
phase vanishes. The remaining deterministic phase is checked separately.

Conditional HMR is handled by adding an unused fair dummy outcome on the
inactive branch. This leaves the channel unchanged and makes every syntactic
record string have the same Kraus prefactor. A successful certificate then
establishes `K_r = 2^(-m/2) U_theta` on span(D), with theta in half turns.
Summing the Kraus actions proves the unitary channel, including off-diagonal
terms and arbitrary reference entanglement. This is stronger than comparing
the computational-basis outputs of sampled trajectories. The proof preserves
the exact phase convention; it does not silently quotient outcome-dependent
global phases, although a generalized theorem could allow them.

This polynomial semantics is the new application-specific bridge. The existing
CO/FI/OC statements motivate its separation of observation, representation,
and correlation, but are not invoked as an already formalized proof of it.

## Actual results and failures retained

All rows below cover D = {1,...,3,133,452}. Times are single frozen-source
measurements on this execution host, not portable benchmark guarantees.

| Artifact | Circuit resources supplied by the circuit audit | HMR variables | Accepted engine | Seconds for outcome-independence and cleanup |
| --- | --- | ---: | --- | ---: |
| Existing precision28 candidate | 160 qubits; 2,947 static Toffoli gates | 2,481 | Affine / polynomial | 2.001 / 2.956 |
| Local degree-two Chebyshev candidate | 151 qubits; 2,721 static Toffoli gates | 2,257 | Affine / polynomial | 1.527 / 2.578 |
| Public frontier | 44 qubits; 1,549 static Toffoli gates | 1,266 | Polynomial | 2.306 |

The strict affine engine explicitly refuses the public source at its first
record-dependent quantum update. The generalized engine accepts it without
weakening the final all-record condition. Both engines reject an actual
candidate with its first measurement fixup deleted, and reject a deliberately
dirtied reset. The generalized engine also rejects the public circuit after
deleting its first conditional CZ. Exact mutation instructions, source hashes,
and witness inputs are retained in `negative_controls.json`.

The independent audit in `../dqi/record_polynomial_audit.json` binds the frozen
checker and helper hashes. It includes 102,400 Boolean-operation point checks,
128,000 mod-eight phase/carry checks, 71 accepted small adaptive programs
examined on 1,176 explicitly enumerated input-record pairs, 2,272 actual
Kickmix comparisons, eight refused semantic/fragment cases, and four rejected
binary-interface cases. These small tests challenge the interpreter; the
performance and large-domain claims come from the actual competition circuit.

Local contextual rewriting was also tested against the real public source.
Twenty-six consecutive mutating macros were proved phase-only on their actual
reachable boundary domains. The prefix wrapper then stopped at a live external
classical dependency at source line 11653. It reports `PARTIAL_PREFIX_ONLY`;
the whole-circuit result instead comes from the generalized engine. The phase
agent retains the exact optimization failures: the first 26 local domains did
not admit the tested cheaper quadratic/one-or-two-CCZ descriptions, and the
first enlarged 44-wire quadratic fit had an exact inconsistency witness.
These negative results prevent claiming a circuit gain from the representation
idea alone.

## Prior art and contribution status

The supplied paper fixes the competition's particular verifier/circuit setting.
Measurement-based temporary-AND cleanup, phase-polynomial/path-sum verification,
and outcome-complete symbolic simulation predate this implementation. A public
proof wrapper for the same inverse-square-root circuit already claims every
input and every HMR transcript, via an external symbolic-engine dependency.
Our checker is a fresh independently audited implementation of a bounded
fragment; its specific sparse representation and observed performance may be
useful, but novelty relative to every prior verifier is not established.

Primary sources to preserve in the continuation:

- Supplied paper: https://arxiv.org/abs/2610.23832v2
- Kickmix instruction semantics:
  https://github.com/quantumlib/Qualtran/blob/main/docs/kickmix/kickmix_format.md
- Gidney, *Halving the cost of quantum addition*:
  https://quantum-journal.org/papers/q-2018-06-18-74/
- Amy, path-sum verification:
  https://www.mathstat.dal.ca/~mamy/Papers/pathsum.pdf
- Kliuchnikov, Paetznick, da Silva, *Phased outcome-complete simulation*:
  https://arxiv.org/abs/2603.24717
- Jeon, Huang, Cai, *Measurement-Based Uncomputation from an Error Correction
  Perspective*: https://arxiv.org/abs/2609.31605
- Grigoletto, Tao, Ticozzi, Viola, *Exact Model Reduction for Continuous-Time
  Open Quantum Dynamics*: https://arxiv.org/abs/2412.05102
- Public competition source: https://github.com/nasir26/vqcc-kaggle at
  `2d3f1d617fbdfceca11bf119984bc66e502c0a10`, notably
  `tasks/invsqrt/prove_vs_model.py` and the pinned circuit described in the
  phase agent's source manifest.

## Best continuation and exact formalization obligations

The nearest substantial deliverable is **a source-bound, outcome-complete
verification pass coupled to exact deterministic phase accuracy**. It is
already useful on a strong external artifact and can accelerate repeated
candidate checking. Formalizing the small semantic core would make the
representation gain independently checkable beyond testing.

The second, harder direction is **contextual gate rewriting modulo actual
reachable boundary relations**. For a source-bound set D_cut of actual live
wire/record tuples, phase functions are compared in the quotient by the ideal
of functions vanishing on D_cut. A high-degree expression can sometimes equal
a quadratic or cheaper phase on D_cut, especially after adding nonlinear live
probes. This requires the actual joint relation, not independently sampled
wire values. No successful cheaper patch was established in this investigation.
External classical inputs and live outputs must be included in the instrument
contract; discarded private outcomes may be traced only after proving that
they carry no input-dependent information or residual phase.

For the agent continuing the repository formalization, the first precise proof
obligations are:

1. Define a finite, typed Kickmix fragment and its basis/Kraus semantics,
   including evaluated condition-stack snapshots and conditional classical
   assignments. Bind the parsed input wire order and permitted interval.
2. Prove Boolean multilinear evaluation, multiplication by record-set union,
   exact coefficient-ring evaluation, and the Z/8 XOR-lift identity. Prove
   uniqueness of multilinear functions over Z/8 without assuming it is a
   field. The Boolean evaluation zeta matrix has an integral inverse.
3. Prove the conditional HMR update with fresh variables and retained old
   destination bits on skipped branches. Prove the dummy-outcome padding
   instrument preserves the original adaptive channel.
4. Prove that an accepted exact symbolic trace gives each padded Kraus branch
   `2^(-m/2) U_theta` on the span of D. Include arbitrary reference systems,
   clean reset, finite input domain, and theta's half-turn convention.
5. Prove the phase-accuracy checker for the same source and domain, then the
   composition theorem. The accepted scope is ideal Kickmix phase; physical
   rotation synthesis is an additional error budget.
6. Connect actual serialized source to the typed circuit. Either verify the
   relevant parser or replay a canonical instruction certificate with explicit
   binary-to-text bindings. SHA hashes track provenance but are not a theorem
   that an unverified parser implements the intended semantics.
7. Replace trusted Python discovery by an independently replayed certificate
   where practical. Re-running Python and printing `PASS` is not Lean proof.
   Capture actual build logs, `#print axioms`, fresh-kernel replay, and a separate
   statement-fidelity review before assigning any compiled status.

The source-bound acceptance contract must refuse changed circuit bytes,
different input-register order/domain, unsupported instructions, missing phase
fixups, stale classical-slot interpretations, dirty resets, and changed checker
dependencies. A valid new local rewrite must rerun the full same-artifact proof;
a prior certificate cannot be reused merely because gate counts improved.

## Additive integration and handoff

The research was developed outside the immutable source checkout. During
handoff the coordinating agent located current main
`4fc9167235efad4d546bbb9bc21efe4e17cbfa90`, reported that the mathematical core
was unchanged from the inspected commit, and prepared the separate
`quantum-compilation-worktree` on `research/quantum-contextual-compilation`.
The current main already has the competition workspace; use its established
location:

    competitions/google-verifiable-quantum-circuit-compilation/contextual_compilation/

The existing `applications/networkx_laplacian/` provides the independent
application-contract pattern. Use a new contract such as
`APP.QUANTUM.RECORD.01`, with explicit
carrier, hypotheses, protected conclusion, parser/source bindings, independent
oracle, retained breakers, and proof-status fields. Keep the established
competition data/artifact paths authoritative and refer to their hashes;
there is no need to download or duplicate data already acquired by the other
agent. The event README records its 34-file acquisition on that agent's Windows
host; those host-local data are not mounted in this execution environment.
Keep that distinction explicit. Preserve historical registries/manifests and
avoid editing the other agent's proof ledger or current worktree. Place the
continuation notes in the event's `HANDOFF.md` and add the bounded README link
through the coordinating agent's integration.

For a new Lean implementation, follow the application precedent with
`formal/SpectralCertificates/Applications/QuantumRecords.lean` and a dedicated
audit file. Integrate central workbench imports/index entries only through the
repository's reviewed build-and-ledger workflow after the proof really runs.
Use a clean topic worktree and pass the precise commit, contract, hypotheses,
checks, and next obligation into the shared proof-continuation handoff, as
`WORKBENCH.md` and `autonomy/STATE.md` require. This report does not overwrite
that shared state.

Reproduction from the existing workspace, with the established competition
environment:

```sh
kaggle-projects/google-circuits/.venv/bin/python quantum-research/math_bridge/check_record_polynomials.py quantum-research/invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb --output quantum-research/math_bridge/frontier_polynomial_all_branches.json
kaggle-projects/google-circuits/.venv/bin/python quantum-research/math_bridge/run_negative_controls.py --baseline kaggle-projects/google-circuits/outputs/candidate_precision28.kmb
kaggle-projects/google-circuits/.venv/bin/python -m unittest discover -s quantum-research/math_bridge -p test_all_branches.py -v
kaggle-projects/google-circuits/.venv/bin/python quantum-research/dqi/audit_record_polynomials.py
kaggle-projects/google-circuits/.venv/bin/python quantum-research/math_bridge/export_live_probes.py --cut-index 7942
kaggle-projects/google-circuits/.venv/bin/python quantum-research/math_bridge/export_live_probes.py --cut-index 8374
```

The first command is the actual full-domain all-record verification. The audit
command independently challenges the semantics. The exact phase-accuracy pass
is maintained separately by the coordinating agent and must be composed only
after checking circuit and domain identity.

In the integrated competition tree, the negative-control runner defaults to
the unchanged included baseline at
`invsqrt/reference_sources/previous/candidate_precision28.kmb`, relative to
the research root; `--baseline` and `--frontier` allow other explicit paths.
The export commands regenerate the two optional 17 MB all-wire datasets from
their actual certified prefixes. Each export verifies every generated column
against its retained manifest, preserves that manifest byte for byte, and emits
a separate source-bound `reproduction.json`. The raw bitplanes need not be
committed. They are optimization inputs, not additional premises of the
whole-circuit polynomial proof.
