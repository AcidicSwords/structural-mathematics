# Google Quantum AI – Verifiable Quantum Circuit Compilation

**4 December 2026.** The full-merit circuit and updated chemistry parameters scored **33.6236526887** in a fresh full local organizer replay. The matched-seed DQI comparison saved 113,432 charged operations over 102,400 shots. [Current results and proofs](../CONDITIONAL_OPTIMA.md) · [Reproduce the runs](../COMPETITION_REPLAY.md)

## Active integrated competition boundary — 5 December 2026

The full-merit ZIP remains the highest **retained local full-metric result**.
It is not a universally verified circuit family: its bound DQI circuit has
64/64 value failures at each tested weight 1 through 17 and 34/64 phase
failures at weight zero; its bound chemistry loaders pass the all-target
XOR contract in only 1 of 15 windows. The organizer's DQI cost explicitly
prices sampled failure. These facts are separate from the metric pass.

| Component | Retained full-merit cost | Cost to tie dated leader, holding other costs fixed |
| --- | ---: | ---: |
| Inverse square root | 60,127.75587098981 | 52,110.27024758758 |
| DQI | 305,017,004,616.3852 | 264,345,780,254.51007 |
| Chemistry | 244,296,642.6406359 | 211,721,922.4994219 |

The dated comparison is 35.26648 on December 4 at 06:57 UTC; it is not a
fresh leaderboard lookup. The product of the three costs must fall below
0.8666591575 times the current product to exceed that score.
Run python verify_current_receipts.py to check this arithmetic and its
archive/circuit bindings from the retained receipts.

The [total XOR audit](chemistry_research/total_xor_replay.json) and
[projective chemistry construction](chemistry_research/projective_loader.py)
repair the full-target chemistry contract, but the best retained repaired
chemistry cost is 259,935,107.7583536, with complete local portfolio
32.9353596516. The DQI sparse counterexamples remain; no complete
universally verified three-benchmark portfolio has been established.

### Shared quadratic receiver: actual compiler extension

[quadratic_broadcast.py](chemistry_research/quadratic_broadcast.py)
replaces simultaneous translations in the existing
[affine frame](chemistry_research/total_xor_frame.py), including final
restoration. It is opt-in to preserve historical binary rebuilds. It
combines five cache feature updates into one vector-valued quadratic map
on four invariant address bits. Let W be the row space of the required
six-column squarefree degree-two coefficients. Each product of two low-bit
linear forms contributes one decomposable coefficient vector and an
affine diagonal that can be cancelled with CNOTs. Any k such products span
a space containing W. A dependent product can be removed by changing the
broadcast directions. Conversely an independent decomposable basis of
any superspace U of W realizes all target rows with dim U products.
Therefore the minimum is the least dimension of a decomposable-generated
superspace of W. Search all super-spaces in dimension order; the first
one admitting a decomposable basis attains the minimum. This is a
restricted exact synthesis theorem, not a universal AND-complexity bound.

For each chosen product, reversible low-bit CNOTs compute its two
independent forms, one CCX toggles a dirty output pivot, and inverse
CNOTs restore the inputs. Correct the diagonal with CNOTs. Conjugating
the pivot toggle by CNOT fanout implements the entire output direction,
without needing a clean output bit. No new measurement or phase occurs.
Each group of simultaneous old translations is replaced by an equal map;
original timing, twisting and pending-gauge bookkeeping are unchanged.

Standalone tests compare the search against all 2,825 subspaces and
run 365 emitted programs on 93,440 input/dirty-target states. Five
same-direction cache products collapse to one in an explicit example.
The integration fixture exercises the actual frame compiler. The
Lean coefficient identity and integration fixture are also in the new
CI gate; their results must be read from CI, not inferred from the
standalone checks. The actual source loaders and official cost still
require host replay. No new portfolio score is assigned.

With host data/runtime and the bound original full-merit ZIP available,
from chemistry_research/:

    python test_quadratic_broadcast.py
    python test_quadratic_integration.py
    python build_total_xor.py ORIGINAL.zip NEW_DIRECTORY --fold-z-phases --joint-quadratic
    python projective_loader.py ORIGINAL.zip --build NEW_PROJECTIVE_DIRECTORY --joint-quadratic

The builders check each exact XOR oracle on every valid address and
arbitrary target words and track measurement phase symbolically. The
banked alternatives now also require that all-target proof before
serializing output. The new outputs must be passed to the generic
leaderboard_run/replay_portfolio.py after assembling the complete ZIP.
Do not label the old measured score as a result for the new outputs.

### Fixed-atom rank bounds and budget

The formerly separate [loader frontier](loader_frontier/README.md) is
integrated. Its block-coordinate rank-45 failure was NOT a global
impossibility theorem. It has a strict counterexample and now reports
achieved errors. The new exact-rational exclusive-group certificate
combines the repository's annihilator, rank and frame-bound ideas; it
still needs a bound physical FeMoCo witness before giving a numerical
impossibility bound for the competition.

The [normalization floor](chemistry_research/normalization_floor.json)
is 46.7861795925 with the fixed physical shifts and gap contract. In
the retained shape, fixed heuristic gate count is 6,422; total Q=370+7J
provided the loader meets the 128-qubit cap and other resource assumptions
stay unchanged. For J words per batch and L=ceil(75/J), the optimistic
mean charged ANGLE budget per loader per pass at the dated leader is

    (211721922.4994219 / (46.7861795925*(370+7J)) - 6422)/(2L).

| J | Loader workspace limit | Rounded-down optimistic mean budget |
| ---: | ---: | ---: |
| 5 | 82 | 158 |
| 7 | 68 | 199 |
| 10 | 47 | 241 |
| 11 | 40 | 264 |
| 13 | 26 | 282 |
| 15 | 12 | 310 |

These are necessary price targets under the stated shape assumptions,
not achieved costs or claims that each loader individually has that
budget. J=5 needs the aggregate mean single-pass ANGLE price below
2,375.802 at the floor, versus 3,225 currently. No inference from a
generic table-count estimate to a particular loader's minimum is valid.

### Mathematical transfer order

| Work | Established relation | Remaining executable obligation |
| --- | --- | --- |
| Inverse phase | Contextual quotient and exact integer root/phase maps; all-input and symbolic-record certificates for the retained circuit | Lower the alternative arithmetic and shared carry representation to a complete reversible circuit, account for peak liveness and reprice. |
| DQI | Bound field extraction, reciprocal/Forney identities, and shared readout charts; matched seed gate savings | A source-bound reversible decoder that covers sparse and norm-zero cases; price the complete converter, scan, uncomputation and mask phase together. Rank of an isolated map is not total gate cost. |
| Chemistry | Projector gauges, normalization bound, all-target oracle lifts, and exact simultaneous quadratic translation | Run the opt-in lowering on the pinned archive, compare actual per-loader charged gates, all-target certificates and organizer scores. |
| Santa | Independent register-machine replay and conditional optimality; retained 125,224-step portfolio and 33,680 lower bound | Preserve the distinct register-machine semantics; do not transfer quantum gate or algebraic-rank prices to this scorer. |

The integrated competition branch uses conditional-boundary as its
mathematical base and preserves the older loader branch as a merge parent.
The later graded-wave/SAT research branch has identical competition
file bytes at its audited 9523170c checkpoint. Its unresolved Lean
proofs are not promoted by this competition integration.


**Historical project handoff, 2 December 2026.** The rebuilt v6 ZIP scores **33.6226806492 locally**. Entangled Team led Kaggle at **35.16799** at 18:18 UTC. The submission slot is reserved. The handoff contains the exact rebuild, component prices, sparse-input counterexamples and a measured boundary in the 900-qubit decoder for the next compiler experiment. [Start with the handoff](leaderboard_run/HANDOFF.md) · [Organizer receipts and ZIP hashes](leaderboard_run/evidence/priced_portfolio_v6.json) · [Competition](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation)

The branch also includes two independently verified DQI constructions. A change of polynomial representative saves 252 unconditional Toffolis in a monic post-deflation circuit. The published inverse-phase adapter changes a norm-zero intermediate and saves 76 static Toffolis in the complete source-available 897-qubit decoder. The host inventory contains the sample circuits and all three official verifiers. [Root-coordinate proof and measurements](leaderboard_run/DQI_QUOTIENT.md) · [Inverse-phase adapter and covariance formalization](latent_structure/README.md) · [Project roadmap](../../GOAL.md)

Entry and team mergers close **13 January 2027 at 23:59 UTC**. Final submissions close **20 January 2027 at 23:59 UTC**.
A team may submit five times per day and select up to two final submissions. Download the host files to this workspace's ignored `data/` directory. [Timeline](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/overview/timeline) · [Rules](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/rules)

For local replay the host supplies `data/kickmix/kickmix.so`, a 64-bit Linux binary. Use the organizer's Kaggle Linux environment or a compatible Linux installation. The Windows checkout supports authenticated downloads and file inspection. [Local setup](../README.md) · [Host data and verifier code](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/data)

## What Kaggle scores

One ZIP supplies all three benchmarks. Each leaderboard split uses its own salts to seed verification.
For accepted positive costs, the score is the geometric mean of the three ratios of reference cost to submitted cost.
Higher is better. The host reference scores 1. [Evaluation](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/overview/evaluation) · [Metric implementation](https://www.kaggle.com/code/metric/google-quantum-ai-metric)

| Benchmark | ZIP contents | Cost measured |
| --- | --- | --- |
| Inverse square root | One `invsqrt.kmb` or `invsqrt.kmx` | Qubits times Toffoli-equivalent gate cost, including priced rotations. |
| DQI decoder | One `dqi.kmb` or `dqi.kmx` | $R(\epsilon_+)Q^2 T$, using the upper confidence bound on decoder failure, qubit count $Q$ and Toffoli count $T$. |
| Chemistry block encoding | `dfthcsos/` with `angle_k_0` through `angle_k_<n-1>`, each once in `.kmb` or `.kmx` format, plus `submission.npz` in the same directory | Effective normalization times total Toffolis times total qubits for the full block encoding. |

The chemistry NumPy file holds `U`, `W`, `H2_I`, `H1_I`, `Hsym_lower` and `tree_edges`.
Kaggle supplies the archive layout in `sample_submission/` and each task’s acceptance conditions in `verifiers/`.
DQI samples 102,400 shots at the full setting. A higher upper bound on its failure rate increases the cost penalty. [Data and verifier specifications](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/data)

## First proof and experiment

The DQI benchmark uses 4,095 positions over $\mathrm{GF}(2^{12})$. For an error vector $e$ of weight at most 35, its 70 syndromes are
$s_i=\sum_j e_j\alpha^{(i+1)j}$ for $0\le i<70$, where $\alpha$ generates the nonzero field elements.
Given those syndromes and a classical bit record $c$, the target circuit restores the syndromes, clears its scratch space and applies
the sign $(-1)^{c\cdot\mathrm{bin}(e)}$ in the host’s bit order. [Host paper, benchmark II, equations 38–43](https://arxiv.org/html/2610.23832v2)

1. **Prove that the syndrome determines the phase.** Bind the field and syndrome columns to the host specification.
   Two errors of weight at most 35 differ on at most 70 positions. For a nonempty difference support of size $t$, the first $t$ rows on this support form a Vandermonde matrix times an invertible diagonal matrix.
   Prove nonsingularity at the distinct nonzero evaluation points. Equal syndromes then force equal errors and equal signs for every $c$. Include the empty support.
2. **Check one reversible implementation.** Bind a decoder phase-correction block’s serialized gates, register order and initial scratch state to its theorem.
   Prove its output sign and restored state, including every supported measurement outcome if the block measures.
   Test a changed phase bit and a dirty scratch wire. [Kickmix circuit semantics](https://github.com/quantumlib/Qualtran/blob/main/docs/kickmix/kickmix_format.md)
3. **Measure the change.** Replay the official sample, then replace only its DQI circuit. Compare costs under identical local settings.
   Record the circuit digest, verifier version, local salt, shots, failure bound, qubits and Toffolis. Link a leaderboard result when Kaggle evaluates the archive.

## Contextual compilation research

The [latent-structure package](latent_structure/README.md) delivers
**34→32 and 64→62 Toffoli-like inverse-phase components**, with unchanged
quantum widths and exact complete-input, all-record verification. An internal
inverse changes at norm zero; its actual receiver annihilates that discrepancy,
and the modified measurement cleanup preserves the full phase contract. The
complete older 897Q source build saves **76 static Toffolis**, while adding
9,318 instructions. This is a small whole-decoder improvement and has not been
applied to the current 900Q submission or officially scored.

The same package proves a global fixed-covariance chemistry normalization
floor, with at most **0.00714%** remaining two-body reduction in that domain;
one source group attains the floor exactly. It supplies exact restrictions on
the existing loader caches and inverse local rewrites, nine general application
theorems freshly checked in Lean, and an independent component audit. The
[shared handoff](latent_structure/HANDOFF.md) records source pins, ready
interfaces, and the first unresolved current-decoder integration step.

The [Gemini proposal translation](gemini_translation/README.md) checks the
supplied theoretical ideas against those same current artifacts. It verifies
the field-tower and double-trace identities on all 16,777,216 field pairs,
corrects the inverse bias and relative-minimax formulas, and adds exact
source-specific obstructions: all 33 current inverse rotation sites resist
deletion or Clifford/T replacement within their fixed observation language;
all 34 individual nonlinear-gate deletions fail in the retained DQI component's
tested free-phase language; and all 9,315 single column-pair chemistry rotations
have at most 2^-40 normalization gain. Its coefficient-covariance checker and
seven-bit loader-context audit support the next representation changes.
These are restricted certificates and implementation tools, not a new
accepted submission or leaderboard improvement. The
[new handoff](gemini_translation/HANDOFF.md) identifies the exact open scope.

The [current-circuit work](structure_transport/README.md) starts from the
two supplied high-scoring notebook exports and their actual public assets. Its
chemistry compiler removes **117,341 CNOTs (22.7777%)** from the 15 current
loaders, with universal rewrite checks and an independently measured **1.2133x**
local simulator execution speedup. An exact cleanup of the current 36-qubit
inverse removes 707 unreachable instructions. Both changes preserve the
score-relevant resources; no higher leaderboard score is claimed. The
[shared-agent handoff](structure_transport/HANDOFF.md) includes ready component
artifacts, source hashes, source-bound failed phase searches, a temporal Z4
phase module, and a command for the agent with host data to run the official
source/candidate comparisons.

The [research handoff](contextual_compilation/HANDOFF.md) supplies executable
translations of the repo's observation and context principles, a source-bound
44-qubit public inverse-square-root reference, exact all-measurement-record
verification, an independently audited exact phase pass, DQI field/mask
certificates, and retained impossibility witnesses for tested rewrite families.
The [research overview](contextual_compilation/README.md) gives reproduction
commands and the precise scope of every result.

On the same actual circuit and full input domain, the complete new verification
pipeline took 7.48 seconds versus 27.31 seconds for the previous complete
pipeline in a sequential paired run (3.65x). This is a local verification gain;
no new quantum leaderboard score is claimed. Matching the current leader
remains the competitive target. Use the already downloaded host data and
verifiers to establish the current team/leader component costs before the next
joint arithmetic-truncation and phase-resynthesis experiment. The proposed
syndrome-uniqueness theorem remains a separate unfinished formalization; the
new isolated application lemmas establish the receiver and covariance results
described above.
