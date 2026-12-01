# Structural Mathematics · checked Lean workbench

The pinned Lean **4.19.0** workbench checks **95 named theorems**. It covers the principal mathematical statements of **RS.01** (switching uncertainty) and **FI.01** (exact return modules) and maps checked results to **27 of the 85** written records. These include 91 library theorems and four proofs read from one retained compression certificate. The [contract index](docs/CONTRACTS.md) documents the exact coverage and outstanding obligations for all 85 records. [Definitions](docs/DEFINITIONS.md) · [Proof history and corrections](docs/PROOF_HISTORY.md) · [Private GitHub repository](https://github.com/AcidicSwords/structural-mathematics)

## Run the checks

From the prepared project directory in PowerShell, run the following command. It verifies the release, checks the pinned dependencies, replays the Python certificates, builds both Lean targets, audits the axioms, rechecks the project declarations with the Lean kernel, and reads the compression fixture from disk.

```powershell
.\.venv\Scripts\python.exe tools\check_workbench.py
```

To reproduce the four active regression suites, three benchmarks, regenerated-certificate replays, and three deliberate Lean rejection tests, run the longer check. All evidence-writing tests use a temporary project copy. The optional log directory receives the complete command outputs.

```powershell
.\.venv\Scripts\python.exe tools\check_workbench.py --regressions --log-dir check-logs
```

For a **fresh extraction** of the portable ZIP, install Git and elan on the path and use Python 3.10 or newer. These commands use the Python version from the recorded run. On first use, elan selects the release toolchain and the checker fetches the mathlib cache using the included Lake lockfile.

```powershell
py -3.12 -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
.\.venv\Scripts\python.exe tools\check_workbench.py --regressions
```

On Linux or macOS, use `python3 -m venv .venv` and `.venv/bin/python` for the two Python commands. The retained local logs come from Windows x86-64 with Python 3.12.0 and SymPy 1.14.0. The GitHub workflow uses Ubuntu 24.04 for a clean checkout and stores its transcripts as downloadable artifacts. [Automated checks](https://github.com/AcidicSwords/structural-mathematics/actions/workflows/check.yml)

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
| RR.01 and SC.01, finite horizon | Suppose all word values from a set of seeds span a finite free rank-`r` module over a commutative local ring. Words of length **strictly less than `r`** already span it. The proof includes arbitrary seed sets, rank zero, reduction to the residue field, and the Nakayama lift. | `SpectralCertificates.Horizon.local_horizon` |
| FI.05, shared-probe congruence | Equivalent rectangular operator modules have equivalent sums and spans of independent products. Each row of a probe acts on the same matrix. The scalar ring for the span can be a valuation ring while the matrix entries lie in its field. | `SpectralCertificates.Compression.probeEquiv_spanProduct`, `probeEquiv_iSup` |
| FI.05, reflexive hull | The hull has the same images as its source, contains every equivalent module, and is idempotent. | `probeHull_equiv`, `le_probeHull_of_equiv`, `probeHull_idem` |
| OC.03, direct contextual compilation | A chart spanned by actual tagged words agrees with the entire orbit on every shared probe if its hull contains the seed and contains each letter's action on the chart. | `SpectralCertificates.Compression.direct_context_of_words` |
| OC.04–05, one finite instance | At `p=2, a=b=2, k=1, e=1`, Lean read the actual source, directions, inside rows, hull and global rows from JSON. It checked bidirectional coverage of the ten directions by primitive factor tests modulo four, all 16 hull residues, and the two-row minimum for the finite direction test. | `SpectralCertificates.Fixture.fixture_bases`, `fixture_directions`, `fixture_minimum`, `fixture_hull` |

The fixture is record 8 using zero-based indexing. The source basis is diagonal with entries `1,2,2,2` in the four matrix coordinates. The two reported rows hit every direction. Enumerating all 16 possible single binary coefficient rows establishes the lower bound. The replay prints the input rows as Lean received them. The general implication from finite-chart acceptance to equivalence over a DVR is a further theorem. [Fixture input](evidence/compression_certificates.json) · [Lean replay](formal/ReplayCompression.lean) · [Replay transcript](verification/lean-fixture.log)

The second proof pass loaded a fresh environment containing the pinned Mathlib and resubmitted **222 compiled project declarations**, including definitions and generated helpers, to Lean's kernel. The 91 named library theorem statements and axiom lists are in the same transcript. The four JSON fixture proofs are elaborated in a separate Lean process. Across the 95 named statements Lean reported only `propext`, `Classical.choice`, and `Quot.sound`. Both passes use Lean's kernel implementation. [Build log](verification/workbench-build.log) · [Axiom and kernel transcript](verification/axioms-and-kernel.log)

**FI.05 has a boundary at zero probe rows.** A matrix with no rows has only one possible output. Lean proves `probeHull_zeroRows` for every source, so even the zero source has the entire matrix space as its hull at `k=0`. In positive ambient dimensions over a nontrivially valued field, that space is unbounded. FI.05’s coordinate-probe boundedness argument therefore requires `k ≥ 1`. A zero matrix used as one of the probes at positive `k` poses no difficulty. OC.01–07 already specify a positive probe count. [Checked proof](formal/SpectralCertificates/ProbeModules.lean) · [Written FI.05](math/INTERFACES.md)

## Release and reference evidence

| Check | Recorded result |
|---|---|
| Release integrity | All 166 manifest-covered files and the original manifest match the supplied ZIP byte for byte. All five included historical ZIPs passed CRC checks. All 100 historical payload files matched their extracted research copies. |
| Catalog | All 85 record IDs, source hashes, line ranges, dependencies, and ledger bindings passed the release preflight. |
| Stored Python certificates | 16 robust, 3 geometry, 12 interface and 22 compression certificates replayed. Four deliberately damaged compression certificates were rejected by the supplied Python checker. |
| Regenerated reference evidence | All four verification suites and all three benchmarks completed in a temporary copy. The three replay tools also accepted the regenerated certificates. The original fixture and timing files are preserved. |
| Lean rejection tests | Deleting a direction, an inside coefficient row, or a hull row from the retained instance caused the corresponding theorem to fail in a temporary copy. |
| Five historical reference editions | IG replayed 27 source-specific certificates, 25 stored SMT queries and its verification suite. The RR, SC and GS suites also ran. AU reproduced the erroneous bounded admission and one-state negative-cost verdict, and checked the stored alternate determinant, dissipation and spectral examples. |

The active Python replays and historical reference checks establish results for their inputs with their respective Python, SymPy, numerical or SMT trust bases. General checker soundness and publication novelty remain separate review obligations. The optional 109 MiB historical engineering vault was absent from this working distribution. The original Gemini Lean 4.12 project is preserved separately from the active Lean 4.19 target. [Run summary](verification/run.log) · [Historical rerun](verification/historical/run.log) · [Release preflight](verification/preflight-lean.log) · [Historical source comparison](verification/source-archives.json)

## Continue formalization

Open `formal/` as the Lean project. The original default target builds the four released modules. Import `SpectralCertificates.Workbench` to use the new proofs. The additional target keeps all 166 release hashes valid. To iterate on an individual proof from `formal/`, run either of these commands.

```sh
lake build SpectralCertificates.Horizon
lake build SpectralCertificates.TaggedSwitching
lake build SpectralCertificates.MarkedReturns
```

The next lattice obligation is to **construct the invariant finite free lattice from a valuation bound on the actual normalized products**. The checked horizon applies once the generated lattice and its integral actions are in hand. RR.01's integral reconstruction and SC.01's scalar tags, intercept attainment, critical shifts, and real-rate transfer still require dedicated proofs.

For FI.05, **valued separation and trace duality** for every rank-at-most-`k` functional supplies the bridge needed by OC.01 normalized directions and OC.02 residue lifting. OC.03 still needs the stress-alphabet and source-specific affine-uncertainty claims. OC.04–05 still need general sandwich, precision, lifting and optimality theorems. The remaining rank-one graph, sharp robustness and complete geometry obligations are listed under RS.02–05 and OR.01–03. [Lattice and graph tracking issue](https://github.com/AcidicSwords/structural-mathematics/issues/1) · [Compression tracking issue](https://github.com/AcidicSwords/structural-mathematics/issues/2) · [Blueprint](formal/Blueprint.md) · [Roadmap](ROADMAP.md)

For a new theorem, import the module through the workbench, add its `#check` and `#print axioms` to the audit, and record its statement review in `docs/proof_reviews.json`. Update the affected obligations in `docs/contract_scope.json`. From `formal/`, execute `lake build SpectralCertificates.Workbench`, then capture `lake env lean Audit.lean` and `lake env lean ReplayCompression.lean` as UTF-8 `axioms-and-kernel.log` and `lean-fixture.log` in a log directory. From the root, `python tools/proof_index.py --log-dir PATH --write` regenerates the proof ledger, dependency table and human-readable contract index. The main checker independently regenerates all three in memory from its live transcripts and rejects differences. [Reviewed declaration ledger](docs/workbench_ledger.json) · [Dependency table](docs/workbench_dependencies.tsv) · [Original ledger](docs/formalization_ledger.json)

The inherited starter produced six linter warnings concerning unused hypotheses, section instances, or tactic style. Its four source files compiled as supplied. Lean's commit was `6caaee842e94`. The mathlib tag resolved to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The lockfile also records the eight transitive Git dependencies. [Lake lockfile](formal/lake-manifest.json) · [Dependency resolution](verification/lake-update.log)

The horizon proof uses the classical Nakayama lifting principle. Davidson, Marcoux and Radjavi provide relevant prior work on operator spaces and shared-probe transitivity. The checked results here make no priority claim. [Stacks Project, Nakayama’s lemma](https://stacks.math.columbia.edu/tag/00DV) · [Davidson, Marcoux and Radjavi, *Transitive spaces of operators*](https://arxiv.org/abs/0706.2449)
