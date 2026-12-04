# Google Quantum AI – Verifiable Quantum Circuit Compilation

**4 December 2026.** The full-merit circuit and updated chemistry parameters scored **33.6236526887** in a fresh full local organizer replay. The matched-seed DQI comparison saved 113,432 charged operations over 102,400 shots. [Current results and proofs](../CONDITIONAL_OPTIMA.md) · [Reproduce the runs](../COMPETITION_REPLAY.md)

**Project handoff, 2 December 2026.** The rebuilt v6 ZIP scores **33.6226806492 locally**. Entangled Team led Kaggle at **35.16799** at 18:18 UTC. The submission slot is reserved. The handoff contains the exact rebuild, component prices, sparse-input counterexamples and a measured boundary in the 900-qubit decoder for the next compiler experiment. [Start with the handoff](leaderboard_run/HANDOFF.md) · [Organizer receipts and ZIP hashes](leaderboard_run/evidence/priced_portfolio_v6.json) · [Competition](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation)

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

The newest [latent-structure package](latent_structure/README.md) delivers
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

The latest [current-circuit work](structure_transport/README.md) starts from the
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
