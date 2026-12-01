# Structural Mathematics — consolidated research and Lean workbench

**Release date: 2026-11-30. Status: research candidate, not a fully formalized library.**

This package consolidates the available mathematics of asymptotic order, positive and signed implicit circuits, exact arithmetic observability, noncommuting products, and singular spectral certificates. The new work establishes exact rank-one switching-uncertainty reduction and a complete implicit spectral-geometry reconstruction method. The proofs are written, the exact reference and supplied certificates have been executed, and the Lean workbench is a pinned uncompiled starter. No publication novelty, GPU/renderer promotion, or independent full historical proof audit is claimed.

## Start here

1. [Research map and reading order](docs/MASTER_INDEX.md). All accessible prior source releases are preserved under `research/`, with a separate reconstructed bridge for two unavailable editions.
2. [Common notation](math/NOTATION.md), [new theory RS.01–06 and OR.01–03](math/THEORY.md), [verification status](docs/PROOF_STATUS.md).
3. [Codex instructions](AGENTS.md), [Lean blueprint](formal/Blueprint.md), [research and formalization roadmap](ROADMAP.md).
4. [Machine-readable registry](docs/registry.json), [source inventory](docs/sources.json), [dependency edges](docs/dependencies.tsv).

### Reproduce the active exact evidence

Use Python 3.10+ and SymPy 1.14.0. Tests were executed on Python 3.13.5/SymPy 1.14.0. In a fresh extracted working copy:

```sh
python tools/verify_release.py
python -m pip install -r requirements.txt
python tools/catalog.py verify
python tools/replay.py
python tests/verify.py
python tests/verify_geometry.py
python tests/benchmark.py
```

Tests overwrite regenerated evidence; run release verification before regenerating it. Historical suite instructions are in each preserved README; do not regenerate historical evidence inside the preserved source trees. Use copies. The new reference uses the preserved SC/RR modules through relative imports, not a duplicate nominal authority. All arithmetic in the new acceptance routes is exact; the verifier still trusts Python and SymPy arithmetic and its written correctness proof. `tools/replay.py` replays the stored source-specific graph and geometry certificates. No Lean kernel was run here.

### Start formalization

Open this directory in Codex, instruct it to read `AGENTS.md`, then enter `formal/`:

```sh
lake update
lake exe cache get
lake build
```

The pinned v4.19.0 starter inherits SC's version; the original Gemini workbench is separately pinned to v4.12.0. No silent migration is performed. The source should not be called proved until the actual build and axiom/statement audits pass. See `formal/Blueprint.md` for the exact ordered proof obligations. Start with the lattice horizon and robust threshold, not the entire archive simultaneously.

### Repository layout

```
AGENTS.md / ROADMAP.md             development and proof protocol
math/                              new exact written proofs and notation
src/                               new robust and implicit-geometry reference
formal/                            active Lean workbench and formalization blueprint
research/                          immutable extracted research editions; reconstructed bridge
archive/                           exact original small research ZIPs; original large vault in full distribution
examples/ (if added later)         source-specific reproducible examples
evidence/                          new verification and benchmark results, replayable certificates
docs/                              catalog, dependency map, provenance, proof status
tests/                             new independent comparison and benchmark scripts
tools/                             manifest, registry and certificate replay tools
```

There are two distributions: the small **working project** contains all mounted small research archives and source trees plus the new work; the **full distribution** adds the unchanged 109 MiB original CRC/RGM handoff ZIP under `archive/`. In either, `python tools/verify_release.py` checks the core manifest and reports whether the historical vault is attached. For the full distribution use `--require-vault`. The earlier `CRC_RGM_Project.zip`, `CRC_RGM_Project_Completion.zip`, `positive_singular_limits.zip` and intermediate graphical-engine editions were unavailable in the current mounted sources. The written AC/positive bridge is labeled reconstructed. This package is a comprehensive mathematical handoff of the accessible sources, not a byte-complete recovery of every intervening historical GitHub/renderer artifact. Do not replace an existing engineering checkout or claim its contents recovered.

Keep the project and historical source private pending license/redistribution review. There is no invented license for supplied archives. The original research bytes remain intact; add repairs as explicit, scoped successor proofs rather than editing ancestry. All new theory is AI-assisted and must receive independent mathematical review and proper attribution before publication.

## Operator interface successor (FI)

The newest theory is [`math/INTERFACES.md`](math/INTERFACES.md), FI.01–08. It develops exact finite-rank return operator modules, error-count spectral and transient reduction, complete marked-count/finite-budget profiles, operator congruence by shared probe rank, and correlated trace reduction. It preserves the previous 70 records and all available original archives. The active registry now includes eight additional FI records. Reproduce using `python tests/verify_interfaces.py`, `python tests/benchmark_interfaces.py`, and `python tools/replay_interfaces.py`. The new Lean local starter is uncompiled; read the appended formal blueprint. The working package still excludes only the large original engineering vault; earlier missing-source limitations remain.

## Final round: optimal operator compression (OC)

Read `math/COMPRESSION.md` for OC.01–07. The exact universal minimum for k shared probes on the full a×b matrix lattice over a finite residue field is k max(a,b), with a constructive rank-metric interpolation lift. The general full-rank anisotropic problem has a finite exact chart and exhaustive optimal representative search. For rank-one probes a prime-independent integral alphabet needs exactly a+b−1 generators. These are written proofs with scoped exact evidence, not completed Lean formalization. The earlier source records remain intact. This release is the final theory handoff: start with `AGENTS.md`, `formal/Blueprint.md`, and `docs/formalization_ledger.json`.

```sh
python -m pip install -r requirements.txt
python tools/preflight.py
python tools/preflight.py --lean   # after installing the pinned Lean/Lake
python tests/verify_compression.py
python tests/benchmark_compression.py
```

Run release hash checks before regenerating evidence. Timings are not immutable reproducible bytes. Do not change the manifest merely to conceal a discrepancy. The preflight default replays evidence without overwriting it. For the full original engineering vault, use the larger distribution or attach the exact hash-bound original ZIP. The historical missing-source limitations in `docs/PROOF_STATUS.md` remain unchanged.
