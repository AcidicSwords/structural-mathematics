# Structural Mathematics · checked Lean workbench

The pinned workbench builds on Windows with Lean **4.19.0**, Lake **5.0.0**, Python **3.12.0**, and SymPy **1.14.0**. The run checked **43 named theorems**. These comprise 21 inherited lemmas, 18 new general lemmas and subtheorems, and four statements about one retained compression certificate. The release catalog contains 85 broader contracts. All 85 still have outstanding proof or review obligations at the level of their complete statements.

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

On Linux or macOS, use `python3 -m venv .venv` and `.venv/bin/python` for the two Python commands. The recorded execution platform was Windows x86-64.

## What the kernel checked

| Source contract | Checked statement | Main declaration |
|---|---|---|
| RR.01 and SC.01, finite horizon | Suppose all word values from a set of seeds span a finite free rank-`r` module over a commutative local ring. Words of length **strictly less than `r`** already span it. The proof includes arbitrary seed sets, rank zero, reduction to the residue field, and the Nakayama lift. | `SpectralCertificates.Horizon.local_horizon` |
| FI.05, shared-probe congruence | Equivalent rectangular operator modules have equivalent sums and spans of independent products. Each row of a probe acts on the same matrix. The scalar ring for the span can be a valuation ring while the matrix entries lie in its field. | `SpectralCertificates.Compression.probeEquiv_spanProduct`, `probeEquiv_iSup` |
| FI.05, reflexive hull | The hull has the same images as its source, contains every equivalent module, and is idempotent. | `probeHull_equiv`, `le_probeHull_of_equiv`, `probeHull_idem` |
| OC.03, direct contextual compilation | A chart spanned by actual tagged words agrees with the entire orbit on every shared probe if its hull contains the seed and contains each letter's action on the chart. | `SpectralCertificates.Compression.direct_context_of_words` |
| OC.04–05, one finite instance | At `p=2, a=b=2, k=1, e=1`, Lean read the actual source, directions, inside rows, hull and global rows from JSON. It checked bidirectional coverage of the ten directions by primitive factor tests modulo four, all 16 hull residues, and the two-row minimum for the finite direction test. | `SpectralCertificates.Fixture.fixture_bases`, `fixture_directions`, `fixture_minimum`, `fixture_hull` |

The fixture is record 8 using zero-based indexing. The source basis is diagonal with entries `1,2,2,2` in the four matrix coordinates. The two reported rows hit every direction. Enumerating all 16 possible single binary coefficient rows establishes the lower bound. The replay prints the input rows as Lean received them. The general implication from finite-chart acceptance to equivalence over a DVR is a further theorem. [Fixture input](evidence/compression_certificates.json) · [Lean replay](formal/ReplayCompression.lean) · [Replay transcript](verification/lean-fixture.log)

The second proof pass loaded a fresh environment containing the pinned Mathlib and resubmitted **90 compiled project declarations**, including definitions and generated helpers, to Lean's kernel. The 39 named library theorem statements and axiom lists are in the same transcript. The four fixture proofs were elaborated from source in a separate Lean process. Across the 43 named statements Lean reported only `propext`, `Classical.choice`, and `Quot.sound`. This replay uses the same Lean kernel implementation. [Build log](verification/starter-build.log) · [Axiom and kernel transcript](verification/axioms-and-kernel.log)

**FI.05 has a boundary at zero probe rows.** A matrix with no rows has only one possible output. Lean proves `probeHull_zeroRows` for every source, so even the zero source has the entire matrix space as its hull at `k=0`. In positive ambient dimensions over a nontrivially valued field, that space is unbounded. FI.05’s coordinate-probe boundedness argument therefore requires `k ≥ 1`. A zero matrix used as one of the probes at positive `k` poses no difficulty. OC.01–07 already specify a positive probe count. [Checked proof](formal/SpectralCertificates/ProbeModules.lean) · [Written FI.05](math/INTERFACES.md)

## Release and reference evidence

| Check | Recorded result |
|---|---|
| Release integrity | All 166 manifest-covered files and the original manifest match the supplied ZIP byte for byte. All five included historical ZIPs passed CRC checks. All 100 historical payload files matched their extracted research copies. |
| Catalog | All 85 record IDs, source hashes, line ranges, dependencies, and ledger bindings passed the release preflight. |
| Stored Python certificates | 16 robust, 3 geometry, 12 interface and 22 compression certificates replayed. Four deliberately damaged compression certificates were rejected by the supplied Python checker. |
| Regenerated reference evidence | All four verification suites and all three benchmarks completed in a temporary copy. The three replay tools also accepted the regenerated certificates. The original fixture and timing files are preserved. |
| Lean rejection tests | Deleting a direction, an inside coefficient row, or a hull row from the retained instance caused the corresponding theorem to fail in a temporary copy. |

Python certificates establish results for their inputs using Python and SymPy arithmetic. General checker soundness and publication novelty are separate review obligations. The optional 109 MiB historical engineering vault was absent from this working distribution. The archived Lean 4.12 project and the historical SMT suites retain their original evidence. [Run summary](verification/run.log) · [Release preflight](verification/preflight-lean.log) · [Historical source comparison](verification/source-archives.json)

## Continue formalization

Open `formal/` as the Lean project. The original default target builds the four released modules. Import `SpectralCertificates.Workbench` to use the new proofs. The additional target keeps all 166 release hashes valid. To iterate on an individual proof from `formal/`, run either of these commands.

```sh
lake build SpectralCertificates.Horizon
lake build SpectralCertificates.ProbeModules
```

The next lattice obligation is to **construct the invariant finite free lattice from a valuation bound on the actual normalized products**. The checked horizon applies once the generated lattice and its integral actions are in hand. RR.01's integral reconstruction and SC.01's scalar tags, intercept attainment, critical shifts, and real-rate transfer still require dedicated proofs.

For FI.05, the next step is **valued separation and trace duality** for every rank-at-most-`k` functional. This supplies the bridge needed by OC.01 normalized directions and OC.02 residue lifting. OC.03 still needs the stress-alphabet and affine-uncertainty claims. OC.04–05 still need general sandwich, precision, lifting and optimality theorems. RS.01 switching uncertainty, RS.02–05 robustness and OR.01–03 geometry remain on the original roadmap. [Blueprint](formal/Blueprint.md) · [Roadmap](ROADMAP.md)

The supplemental ledger records exact elaborated types, reviewed scope, proof line ranges and hashes, transitive axioms, references to the original contract statements, and implementation and breaker examples. The dependency table records references in Lean terms and labels partial contract coverage. For a new proof, import its module through the workbench, add its statement and axiom printouts to the audit, and record its scope and evidence in the supplemental ledger. [Checked declaration ledger](docs/workbench_ledger.json) · [Dependency table](docs/workbench_dependencies.tsv) · [Original 85-record ledger](docs/formalization_ledger.json)

The inherited starter produced six linter warnings concerning unused hypotheses, section instances, or tactic style. Its four source files compiled as supplied. Lean's commit was `6caaee842e94`. The mathlib tag resolved to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The lockfile also records the eight transitive Git dependencies. [Lake lockfile](formal/lake-manifest.json) · [Dependency resolution](verification/lake-update.log)

The horizon proof uses the classical Nakayama lifting principle. Davidson, Marcoux and Radjavi provide relevant prior work on operator spaces and shared-probe transitivity. The checked results here make no priority claim. [Stacks Project, Nakayama’s lemma](https://stacks.math.columbia.edu/tag/00DV) · [Davidson, Marcoux and Radjavi, *Transitive spaces of operators*](https://arxiv.org/abs/0706.2449)
