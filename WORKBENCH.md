# Structural Mathematics · checked Lean workbench

The pinned Lean **4.19.0** workbench checks **197 named theorems**: 193 library theorems and four proofs read from one retained compression certificate. The current extension adds **52 theorems** in `ResearchCalculus` and `ResearchBoundary`. It connects conditional theorem use, exact minimal premise interfaces, conservative macro extension, finite saturation, and contextual cost preservation to the existing operator/observation mathematics.

**Start with [Conditional research and exact boundaries](math/RESEARCH_CALCULUS.md).** Its five successor records, **RC.01–RC.05**, extend the [observation/operator contracts](math/OBSERVATION.md), CO.01–CO.05, and the 85 preserved source records to give **95 indexed records**. The [contract index](docs/CONTRACTS.md) and [proof ledger](docs/workbench_ledger.json) give the exact coverage and remaining obligations. [Definitions](docs/DEFINITIONS.md) · [Proof history and corrections](docs/PROOF_HISTORY.md) · [GitHub repository](https://github.com/AcidicSwords/structural-mathematics)

The original README, AGENTS instructions and release ledger retain the status of the supplied handoff. Their original uncompiled labels are historical. This workbench, the successor registry and the generated proof ledger describe the active development; they do not alter the original source bytes. The active root instruction wrapper is [AGENTS.override.md](AGENTS.override.md); it explicitly retains the original proof-integrity requirements.

## Autonomous research

[GOAL.md](GOAL.md) contains the objective and launch command: use the checked research calculus to complete its real-corpus admission, macro generation and planning bridges, and apply them to the operator/observation compiler. Select Astra in the supported Codex surface, start a fresh session on this updated checkout so its repository instructions are loaded, and activate the Goal. The files organize the work; they do not activate a run or supply an execution budget.

The campaign has 20 required tasks and four optional follow-on tasks. Three foundation tasks describe the research results delivered here; three further research bridges precede the original 14 operator/compiler obligations. Each has exact acceptance conditions, dependencies and evidence requirements. [AUTONOMY.md](AUTONOMY.md) specifies the research loop; [autonomy/STATE.md](autonomy/STATE.md) preserves attempts and the next concrete action. Current completion and eligibility come from the validated queue, not these counts.

From the repository root:

```sh
python tools/research.py check
python tools/research.py next
python tools/research.py status
```

These commands validate metadata and provenance, select eligible work, and report the queue. They do not run Lean or establish mathematical truth. Completion records bind task scope, required deliverables, evidence, reviewed declaration sources and dependency checkpoints. The immutable [campaign baseline](autonomy/baseline.json) prevents existing theorem names from satisfying obligations that require new results. The original proof gate below remains necessary at integrated checkpoints.

The new workflow has its own focused rejection tests:

```sh
python tests/verify_research_queue.py
```

The immutable campaign baseline remains the earlier 145-theorem inventory. Only evidence-checked foundation tasks are recorded complete; the real research engine and compiler remain the campaign objective.

The queue/provenance workflow has 21 focused regression tests. The new research reference has 14 tests including 793 finite cost comparisons and 64 support comparisons against independent exhaustive oracles. Its shared-capability example costs 5 instead of the independent-subgoal sum 8. Replay establishes feasibility and the declared cost, not optimality or the truth of symbolic admitted rules. The main proof gate reruns the research reference and compares its retained JSON. [Initial workflow transcript](verification/autonomy-run.log) · [Research reference results](evidence/research_calculus_results.json)

## Run the checks

From the prepared project directory in PowerShell, run the following command. It verifies the release and reviewed source hashes, checks the pinned dependencies, recomputes the finite observation example, builds the Lean targets, audits the axioms, rechecks the project declarations with the Lean kernel, and reads the compression fixture from disk.

```powershell
.\.venv\Scripts\python.exe tools\check_workbench.py
```

To reproduce the four active regression suites, three benchmarks, regenerated-certificate replays, and three deliberate Lean rejection tests, run the longer check. All evidence-writing tests use a temporary project copy. The optional log directory receives the complete command outputs. This is also the command used by the GitHub workflow, written here with the environment's Python executable:

```sh
python tools/check_workbench.py --regressions --log-dir check-logs
```

In the prepared PowerShell environment:

```powershell
.\.venv\Scripts\python.exe tools\check_workbench.py --regressions --log-dir check-logs
```

For a **fresh extraction** of the portable ZIP, install Git and elan on the path and use Python 3.10 or newer. These commands use the Python version from the recorded run. On first use, elan selects the release toolchain and the checker fetches the mathlib cache using the included Lake lockfile.

```powershell
py -3.12 -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
.\.venv\Scripts\python.exe tools\check_workbench.py --regressions
```

On Linux or macOS, use `python3 -m venv .venv` and `.venv/bin/python` for the two Python commands. The earlier workbench logs record Windows x86-64 with Python 3.12.0 and SymPy 1.14.0. Each new run records its actual environment and command outputs in the requested log directory. The GitHub workflow uses Ubuntu 24.04 for a clean checkout and stores its transcripts as downloadable artifacts; a configured workflow is distinct from a successful run on a particular commit. [Workflow definition](.github/workflows/check.yml) · [Automated runs](https://github.com/AcidicSwords/structural-mathematics/actions/workflows/check.yml)

The historical reference checks have their own Python requirements. In a separate Python 3.12 environment, run these two commands on Windows or Linux. They verify the source hashes and use temporary copies for programs that write evidence.

```sh
python -m pip install -r requirements-historical.txt
python tools/check_historical.py --log-dir historical-logs
```

## What the kernel checked

| Source contract | Checked statement | Main declaration |
|---|---|---|
| RS.01, exact switching equivalence | Every fixed parent word has the same attained minimum valuation over the actual integral affine products and the finite augmented products. Normalization handles signed parent numerators and strengths. One actual witness uses at most one unit error per occurrence. Every word-dependent lower bound transfers in both directions. | `Switching.tagged_rankOne_minimum`, `uniform_bounds_between`, `replace_marked_word` |
| FI.01, exact return algebra | The full operator module for exactly n+1 marked errors equals P Hⁿ Q. The module for all finite words is N + P H* Q. Both inclusions retain the same correlated rectangular error at each marked position. | `Returns.marked_word_module`, `all_word_module` |
| Historical AU.A–C corrections | The two-state rational gain exceeds every bound arbitrarily close to zero. Per-tail signed-cost normalization preserves every selection gap. An invertible off-diagonal matrix disproves determinant annihilation by the stated involution. | `Historical.pathGain_unbounded`, `signed_gap_invariant`, `involution_breaker` |
| CO.01, contextual realization | Two states are equivalent exactly when every chronological future word gives the same observation. The attained behavior functions form a canonical exact realization; every attained exact representation maps uniquely and surjectively to it. A finite exact realization exists exactly when this behavior image is finite. | `Observation.canonicalFactor_surjective`, `canonicalFactor_unique`, `finite_realization_iff` |
| CO.02, horizon closure | Equality of two consecutive prefix-equivalence relations on **all state pairs** closes the relation at every future word. Binary streams have no universal fixed finite observation horizon. | `Observation.plateau_exact`, `no_uniform_stream_horizon` |
| CO.03, uniform detector certificate | Equal linear detector spans give the same agreement relation for every ideal and every input pair. A supplied generated finite free detector module of rank `r` over a commutative local ring gives the same strict horizon `length < r` at every ideal precision. The interpretation must intertwine detector updates with pullback through the actual state transitions. | `ObservableSpan.uniform_ideal_transfer`, `uniform_future_horizon` |
| CO.05, effective acquisition limit | Bounded evaluation gives a total, uniformly primitive-recursive Boolean observation. Every resulting stream is eventually constant, but no computable predicate on program codes recognizes those that stay false forever. | `ObservationBarrier.boundedObservation_prim`, `boundedObservation_eventually_constant`, `not_computable_all_false` |
| RR.01 and SC.01, finite horizon | Suppose all word values from a set of seeds span a finite free rank-`r` module over a commutative local ring. Words of length **strictly less than `r`** already span it. The proof includes arbitrary seed sets, rank zero, reduction to the residue field, and the Nakayama lift. | `SpectralCertificates.Horizon.local_horizon` |
| FI.05, shared-probe congruence | Equivalent rectangular operator modules have equivalent sums and spans of independent products. Each row of a probe acts on the same matrix. The scalar ring for the span can be a valuation ring while the matrix entries lie in its field. | `SpectralCertificates.Compression.probeEquiv_spanProduct`, `probeEquiv_iSup` |
| FI.05, reflexive hull | The hull has the same images as its source, contains every equivalent module, and is idempotent. | `probeHull_equiv`, `le_probeHull_of_equiv`, `probeHull_idem` |
| FI.05, finite scalar and valued separation | A finitely generated module over a PID inside a vector space over its fraction field is detected by all field-linear scalar images. For finite matrix modules this gives exact shared-probe equivalence by trace tests explicitly factored as `Y * X`, and over a valuation ring that is a PID by all their additive-valuation threshold profiles. | `Separation.mem_iff_scalar_images`, `mem_probeHull_iff_factored_trace`, `probeEquiv_iff_factored_valuation_profiles` |
| OC.03, direct contextual compilation | A chart spanned by actual tagged words agrees with the entire orbit on every shared probe if its hull contains the seed and contains each letter's action on the chart. | `SpectralCertificates.Compression.direct_context_of_words` |
| OC.04–05, one finite instance | At `p=2, a=b=2, k=1, e=1`, Lean read the actual source, directions, inside rows, hull and global rows from JSON. It checked bidirectional coverage of the ten directions by primitive factor tests modulo four, all 16 hull residues, and the two-row minimum for the finite direction test. | `SpectralCertificates.Fixture.fixture_bases`, `fixture_directions`, `fixture_minimum`, `fixture_hull` |

The fixture is record 8 using zero-based indexing. The source basis is diagonal with entries `1,2,2,2` in the four matrix coordinates. The two reported rows hit every direction. Enumerating all 16 possible single binary coefficient rows establishes the lower bound. The replay prints the input rows as Lean received them. The general implication from finite-chart acceptance to equivalence over a DVR is a further theorem. [Fixture input](evidence/compression_certificates.json) · [Lean replay](formal/ReplayCompression.lean) · [Replay transcript](verification/lean-fixture.log)

The audit loads a fresh environment containing the pinned Mathlib and resubmits the compiled project declarations, including definitions and generated helpers, to Lean's kernel. Its transcript records each named library theorem's actual type and axiom list. The four JSON fixture proofs are elaborated in a separate Lean process. The checker rejects unreviewed statement changes and axioms outside `propext`, `Classical.choice`, and `Quot.sound`. Both passes use Lean's kernel implementation. The generated ledger records the current declaration totals; those totals include helpers and are distinct from the count of named theorems. [Build log](verification/workbench-build.log) · [Axiom and kernel transcript](verification/axioms-and-kernel.log) · [Current ledger](docs/workbench_ledger.json)

The new modules contribute 19 theorems in `ContextualObservation`, nine in `ObservableSpan`, eight in `ObservationBarrier`, and 14 in `ValuedSeparation`. **CO.04 remains a written extension with exact finite reference examples.** Its general Smith-form quotient formula and inverse-limit reconstruction are not Lean theorems in this workbench. The same distinction applies to the general reduction from finite-state acquisition to the checked halting barrier. [Successor source and status](math/OBSERVATION.md) · [Successor source registry](docs/successor_registry.json)

**FI.05 has a boundary at zero probe rows.** A matrix with no rows has only one possible output. Lean proves `probeHull_zeroRows` for every source, so even the zero source has the entire matrix space as its hull at `k=0`. In positive ambient dimensions over a nontrivially valued field, that space is unbounded. FI.05’s coordinate-probe boundedness argument therefore requires `k ≥ 1`. A zero matrix used as one of the probes at positive `k` poses no difficulty. OC.01–07 already specify a positive probe count. [Checked proof](formal/SpectralCertificates/ProbeModules.lean) · [Written FI.05](math/INTERFACES.md)

## Release and reference evidence

| Check | Recorded result |
|---|---|
| Release integrity | All 166 manifest-covered files and the original manifest match the supplied ZIP byte for byte. All five included historical ZIPs passed CRC checks. All 100 historical payload files matched their extracted research copies. |
| Original catalog | The preserved release preflight covers all 85 original record IDs, source hashes, line ranges, dependencies, and ledger bindings. |
| Successor catalog | Five CO records are registered separately. The active proof index binds their source ranges and hashes alongside the original records, without rewriting the original registry. |
| Finite observation example | Independent partition refinement checks precisions one through four, with 16 to 65,536 ambient states. It obtains 2, 4, 16 and 64 exact contextual classes, rejects a current-output-only candidate, and checks 32 delayed-stream breakers. These are finite Python checks, not a general Lean theorem or a timing benchmark. |
| Stored Python certificates | 16 robust, 3 geometry, 12 interface and 22 compression certificates replayed. Four deliberately damaged compression certificates were rejected by the supplied Python checker. |
| Regenerated reference evidence | All four verification suites and all three benchmarks completed in a temporary copy. The three replay tools also accepted the regenerated certificates. The original fixture and timing files are preserved. |
| Lean rejection tests | Deleting a direction, an inside coefficient row, or a hull row from the retained instance caused the corresponding theorem to fail in a temporary copy. |
| Five historical reference editions | IG replayed 27 source-specific certificates, 25 stored SMT queries and its verification suite. The RR, SC and GS suites also ran. AU reproduced the erroneous bounded admission and one-state negative-cost verdict, and checked the stored alternate determinant, dissipation and spectral examples. |

The active Python replays and historical reference checks establish results for their inputs with their respective Python, SymPy, numerical or SMT trust bases. The checker recomputes the observation example on every run and compares it with its retained JSON. General checker soundness and publication novelty remain separate review obligations. The optional 109 MiB historical engineering vault was absent from this working distribution. The original Gemini Lean 4.12 project is preserved separately from the active Lean 4.19 target. [Run summary](verification/run.log) · [Observation example](evidence/observation_results.json) · [Historical rerun](verification/historical/run.log) · [Release preflight](verification/preflight-lean.log) · [Historical source comparison](verification/source-archives.json)

## Continue formalization

Open `formal/` as the Lean project. The original default target builds the four released modules. Import `SpectralCertificates.Workbench` to use the active proofs. The additional target keeps all 166 release hashes valid. From `formal/`, build the workbench or an individual module:

```sh
lake build SpectralCertificates.Workbench
lake build SpectralCertificates.ObservableSpan
lake build SpectralCertificates.ValuedSeparation
```

The next lattice obligation is to **construct the invariant finite free lattice from a valuation bound on the actual normalized products**. The checked horizon applies once the generated lattice and its integral actions are in hand. RR.01's integral reconstruction and SC.01's scalar tags, intercept attainment, critical shifts, and real-rate transfer still require dedicated proofs.

For FI.05, **finite PID scalar separation and factored trace/valuation profiles are now checked**. The remaining formulation bridge identifies the tests `Y * X`, with inner dimension `k`, with every matrix satisfying the intrinsic predicate `rank ≤ k`. OC.01 normalized directions and OC.02 residue lifting still require dedicated proofs. OC.03 still needs the stress-alphabet and source-specific affine-uncertainty claims. OC.04–05 still need general sandwich, precision, lifting and optimality theorems. The remaining rank-one graph, sharp robustness and complete geometry obligations are listed under RS.02–05 and OR.01–03. [Lattice and graph tracking issue](https://github.com/AcidicSwords/structural-mathematics/issues/1) · [Compression tracking issue](https://github.com/AcidicSwords/structural-mathematics/issues/2) · [Blueprint](formal/Blueprint.md) · [Roadmap](ROADMAP.md)

The contextual direction next needs the CO.04 Smith-form precision quotient and the stated topological hypotheses for inverse-limit reconstruction. A supplied generated finite free detector module over a commutative local ring gives a finite word horizon; it does not automatically give a finite set of states or an algorithm that discovers the module. The checked acquisition obstruction rules out a universal exact recognizer across arbitrary program-defined systems; it does not rule out algorithms for the explicitly restricted finite algebraic inputs used here. Retrieve an exact original or successor source with `python tools/proof_index.py --show CO.03`.

For a new theorem, import the module through the workbench, add its `#check` and `#print axioms` to the audit, and record its statement review in `docs/proof_reviews.json`. Update the affected obligations in `docs/contract_scope.json`. From `formal/`, execute `lake build SpectralCertificates.Workbench`, then capture `lake env lean Audit.lean` and `lake env lean ReplayCompression.lean` as UTF-8 `axioms-and-kernel.log` and `lean-fixture.log` in a log directory. From the root, `python tools/proof_index.py --log-dir PATH --write` regenerates the proof ledger, dependency table and human-readable contract index. The main checker independently regenerates all three in memory from its live transcripts and rejects differences. [Reviewed declaration ledger](docs/workbench_ledger.json) · [Dependency table](docs/workbench_dependencies.tsv) · [Original ledger](docs/formalization_ledger.json)

The inherited starter produced six linter warnings concerning unused hypotheses, section instances, or tactic style. Its four source files compiled as supplied. Lean's commit was `6caaee842e94`. The mathlib tag resolved to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The lockfile also records the eight transitive Git dependencies. [Lake lockfile](formal/lake-manifest.json) · [Dependency resolution](verification/lake-update.log)

The horizon proof uses the classical Nakayama lifting principle. Canonical behavior quotients, the halting obstruction, and separation of finite PID lattices also have classical foundations. Davidson, Marcoux and Radjavi provide relevant prior work on operator spaces and shared-probe transitivity. The checked results here make no priority claim. [Sources and scope](math/OBSERVATION.md) · [Stacks Project, Nakayama’s lemma](https://stacks.math.columbia.edu/tag/00DV) · [Davidson, Marcoux and Radjavi, *Transitive spaces of operators*](https://arxiv.org/abs/0706.2449)
