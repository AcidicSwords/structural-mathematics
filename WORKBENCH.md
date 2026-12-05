# Structural Mathematics · Lean workbench

Use this guide to build a proof, check a published result, or register a new theorem. The [mathematical index](docs/CONTRACTS.md) gives the current coverage for each source record. For a new proof, the roadmap gives the prerequisites and the shared handoff identifies the first open implication. [Formalization roadmap](GOAL.md) · [Shared handoff](autonomy/STATE.md)

For the active experimental continuation, first read the [live research map](GOAL.md#current-research-map-and-evidence-boundary), then inspect draft [PR #9](https://github.com/AcidicSwords/structural-mathematics/pull/9) and its exact branch head. The [experimental workflow](.github/workflows/graded-wave.yml) lists the Python reference tests and explicitly scoped Lean entry files. These are separate from the 101 historical proof contracts. A green experimental build verifies the listed tests and Lean declarations only; it does not silently extend the historical ledger. Run the original graded-wave verifier without rewriting retained evidence using `python -c "import runpy; runpy.run_path('tests/verify_graded_wave.py')['run']()"`. Do not update the pinned toolchain just to import a newer external proof; record a separate, versioned transfer with its exact hypotheses and dependencies.

## Unified route and check runner

```sh
python tools/project.py audit
python tools/project.py list
python tools/project.py show receiver-span
python tools/project.py show quantum-dqi
python tools/project.py run inventory
python tools/project.py run wave-python --log-dir check-logs/wave-python
python tools/project.py run wave-lean --log-dir check-logs/wave-lean
python tools/project.py run quantum-python --log-dir check-logs/quantum-python
python tools/project.py run quantum-lean --log-dir check-logs/quantum-lean
python tools/project.py run competition-lean --log-dir check-logs/competition-lean
```

The runner audits every tracked path's ownership, the route DAG, exact source
references and check files before execution. The wave and competition workflow
commands are maintained in the same registry. The runner executes individual
commands without a shell, with assertions enabled, and refuses to overwrite
a previous check log. Fetch the pinned Mathlib cache before Lean groups.
The preexisting core, historical, runtime and NetworkX gates are preserved;
their registered source hashes and evidence conventions still apply. A route
label groups its own checks; it is not a claim that all mathematical
dependencies or host data have been verified. Native competition builds and
full metric replay remain separate data-dependent commands.

## Set up a checkout

Install Git, Python 3.12 and elan (the Lean toolchain manager). Clone the default `main` branch. In an existing clean checkout of `main`, use `git pull --ff-only` before starting a topic branch. [Pinned Lean toolchain](formal/lean-toolchain) · [Mathlib and dependency revisions](formal/lake-manifest.json) · [Python requirements](requirements.txt)

```sh
git clone https://github.com/AcidicSwords/structural-mathematics.git
cd structural-mathematics
```

On Windows, run these commands in PowerShell from the repository root. Calling the virtual environment's Python directly also works when script activation is disabled.

```powershell
py -3.12 -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
.\.venv\Scripts\python.exe -X utf8 tools/check_workbench.py --regressions --log-dir check-logs
```

On Linux or macOS, use the Python 3.12 interpreter installed on your machine.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -X utf8 tools/check_workbench.py --regressions --log-dir check-logs
```

The checker selects Lean 4.19.0 from `formal/lean-toolchain` and retrieves the cached Mathlib build at the locked revision when needed. The Python reference uses SymPy 1.14.0. In the commands below, `python` means the project environment's interpreter. [Checker](tools/check_workbench.py) · [GitHub workflow and downloadable transcripts](https://github.com/AcidicSwords/structural-mathematics/actions/workflows/check.yml?query=branch%3Amain)

## Follow one proof

Take SC.05 as an example. From the root, print the exact manuscript text, its source lines and its digest. In the index, look up the same ID for the reviewed declarations, their files and the remaining obligations. [SC.05 mathematics](docs/DEFINITIONS.md#one-integer-chart-for-every-prime) · [Reviewed declarations and types](docs/workbench_ledger.json)

```sh
python -X utf8 tools/proof_index.py --show SC.05
cd formal
lake build SpectralCertificates.PrimeChart
cd ..
```

For matrix letters over the rationals, SC.05 proves that one chart of integer contents decides every real weight query at every prime. The modular descent yields a word of the prescribed count whose rational coefficient has the predicted valuation. The mathematical proof of the chart and the bit cost of the reference HNF routine have separate entries in the review. [Chart and descent](formal/SpectralCertificates/PrimeChart.lean) · [Integral layers and counterexample](formal/SpectralCertificates/GradedLayers.lean) · [Statement review](docs/proof_reviews.json)

## Application: NetworkX Laplacian centrality

The deletion identity expresses the change in Laplacian energy as a sum of local terms for every finite real square matrix. The NetworkX patch applies this simplification with fallbacks for the library's exceptional numerical paths. Its gate runs the pinned upstream tests, an independent rational oracle and fresh-kernel replay. Follow the application guide to install the editable upstream checkout in a separate environment. Then run `python tools/check_networkx_laplacian.py --lean --output build/networkx-laplacian/result.json`. [Application and setup](applications/networkx_laplacian/README.md) · [Statement and source bindings](applications/networkx_laplacian/contract.json) · [Verification](verification/networkx-laplacian/result.json)

## What verification covers

One GitHub Actions workflow runs four jobs on pull requests and on pushes to `main` that affect the workbench. Guide-only and competition-workspace changes skip these proof jobs. A release tag or manual dispatch requests all four. They check the core workbench, historical references, the observation runtime and the NetworkX application. Each job keeps its own evidence because it checks a different claim. The Kaggle guides give the separate commands and local data needed for the organizers' scorers. [Project workflow](.github/workflows/check.yml) · [Kaggle setup](competitions/README.md)

| Question | Check or evidence |
| --- | --- |
| Do the distributed sources match the original release? | `python tools/verify_release.py` checks the 166 manifest-covered files and the included archives. [Source comparison](verification/source-archives.json) |
| Does this checkout's index match its retained transcripts? | `python -X utf8 tools/proof_index.py` regenerates the index, ledger and dependency table in memory and compares them to the tracked files. [Elaborated types and kernel replay](verification/axioms-and-kernel.log) |
| Do the proofs and executable certificates check now? | `python tools/check_workbench.py --regressions --log-dir check-logs` builds the workbench, checks declared axioms, replays project declarations in a fresh Lean kernel environment, runs the reference suites and exercises deliberate certificate rejections. [Finite fixture replay](verification/lean-fixture.log) · [Compiler release and input scope](docs/COMPILER_RELEASE.md) |
| What did the historical reference programs compute? | Install `requirements-historical.txt` in a separate Python 3.12 environment. From the root, run `python tools/check_historical.py --log-dir historical-logs`. The checker runs evidence-writing programs on temporary copies. [Historical rerun](verification/historical/run.log) |

The proof audit permits `propext`, `Classical.choice` and `Quot.sound`. The index labels the scope of each result. A principal statement establishes the listed mathematical claim under its hypotheses. A partial result can establish a lemma, a subtheorem or a finite instance. A source-only record still has a written statement to formalize. [Index and coverage](docs/CONTRACTS.md) · [Corrections and counterexamples](docs/PROOF_HISTORY.md)

## Execute repeated observation queries

The retained observation runtime compiles the attained Smith quotient into a finite transition table, or uses compact arithmetic when the table exceeds its allocation limits. Its table checker reads the actual source, certificate and table and proves all chronological words. Open a checked model once to evaluate several batches. The original runner remains available for an independently replayed ground answer.

```sh
python tools/run_observation_batch.py --source examples/compiler/two_mode.json --queries examples/compiler/two_mode_batch.json
python tools/check_observation_runtime.py --require-ledger --log-dir check-logs/observation-runtime
```

This execution extension has its own [statement and source ledger](docs/observation_runtime_ledger.json), [fresh kernel audit](formal/AuditObservationRuntime.lean), and job in the project workflow. The job also checks the existing workbench's retained ledger and preserved release. [Measured costs and scope](docs/OBSERVATION_RUNTIME.md#measurements)

## Extend the workbench

1. Start from the exact source record and its open scope. During proof development run `lake build SpectralCertificates.<Module>` from `formal/`. The active library entry point is `SpectralCertificates.Workbench`. The original default target builds the four modules in the supplied release. [Active imports](formal/SpectralCertificates/Workbench.lean) · [Original imports](formal/SpectralCertificates.lean)
2. Review the theorem's actual quantifiers and assumptions. Register the module in the workbench, add its `#check` and `#print axioms` to the audit, and update the statement review and affected source scope. [Audit](formal/Audit.lean) · [Statement reviews](docs/proof_reviews.json) · [Contract scopes](docs/contract_scope.json)
3. From `formal/`, build `SpectralCertificates.Workbench` and capture the UTF-8 output of `lake env lean Audit.lean` and `lake env lean ReplayCompression.lean` as `axioms-and-kernel.log` and `lean-fixture.log` in `verification/` at the repository root. From the root, run `python -X utf8 tools/proof_index.py --write` to regenerate the index, ledger and dependency table from those transcripts. Run the full verification command above against the regenerated files. Include the reviewed transcripts and generated files in the integration commit. [Index generator](tools/proof_index.py)
4. Record the verified theorem, any counterexample and the next precise obligation in the proof checkpoint. The completed compiler campaign has its own evidence queue. `python tools/research.py check` validates that metadata. A null `next` on that queue is consistent with open source records in the mathematical index. [Verified checkpoints](autonomy/STATE.md) · [Compiler campaign records](autonomy/records)

The original edition's READMEs, roadmap and baseline ledger retain their release-date statements. The research manuscripts under `research/` are preserved sources. Follow their record IDs through the mathematical index to find subsequent formal proofs. [Original edition](https://github.com/AcidicSwords/structural-mathematics/tree/handoff-2026-11-30) · [Definitions](docs/DEFINITIONS.md)
