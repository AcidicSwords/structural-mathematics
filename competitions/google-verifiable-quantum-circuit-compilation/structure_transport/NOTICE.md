# Source, license and modification notice

This work studies and transforms public participant circuits. The compiled
inputs are not our inventions. The optimizer and its measurements must not be
credited with the underlying participant algorithms or their leaderboard scores.

## Supplied notebook exports

The user supplied Ozertuu's **Google Quantum AI VQCC 33.40544 SOTA Apex** and
Konradbhopenottaken's **QCC best-per-task merge** (the exported version reports
33.32790). Exact unexecuted exports are preserved under `notebooks/`, with
SHA-256 bindings in the component ledger. The notebook source credits its
upstream contributors and states Apache-2.0 terms. All embedded credits remain.

## Public cache inputs

`reference_inputs/` contains public compiled assets downloaded from
<https://www.kaggle.com/datasets/ozertuu/quantum-sim-linalg-cache>, version 79,
on 2 December 2026. The source manifest and HTTP receipts bind the exact bytes.
The cache metadata labels the dataset CC0. We additionally preserve the
upstream Apache-2.0 license and notices rather than assuming that a cache label
replaces upstream terms.

The chemistry lineage named by the supplied notebooks includes Syed Asad Ali's
DFTHC/SOS generators; Maoxin123's words, layout, features and loaders;
Goodpjw2008's shorter loaders; and weight refits by Evgen Dvorkin,
Konradbhopenottaken/The Loose Goose and Ozertuu. The inverse-square-root lineage
includes Syed Asad Ali, Team ThemBones/Danish Ali, Rithvik Redrouthu,
Evgen Dvorkin, Maoxin123, and the deferred phase repair authors credited in the
notebooks. A source export is not proof of the exact contribution of each
person to every cached byte; see the ledger for what is directly pinned.

Copyright 2026 Syed Asad Ali. Licensed under Apache-2.0.
Credits: Syed Asad Ali, working with a team of AI agents (GPT-6 Astra Pro,
Gemini 4 Argon, Fable 5.2, Mythos 5.2 and Opus 5.5), with Claude Science
supporting the research.

Original notices and license text are retained under `licenses/` and `LICENSE`.

## Our modifications

The chemistry candidate cancels X/CX gates through proved commuting operations
and resynthesizes X/CX intervals from their exact affine maps. It retains every
non-affine instruction and copies `submission.npz` without alteration. The
source and candidate hashes, operation counts and exact rewrite checks are in
`outputs/build_receipt.json`. The new Python tools and documentation are provided
under Apache-2.0. No claim of a new general Clifford-synthesis theorem is made.

The inverse-square-root input is retained unchanged for exact verification and
bounded optimization experiments. No rejected candidate is a valid submission.
The exact host verifiers and competition's private inputs are not distributed.

## Additional research sources

The independently inspected public repository is
<https://github.com/Acceleratorer/quantum-circuit-compilation-clean>, commit
`884620713e9a074503f90b4435500b4d941f7817`.
Its licensed 897-qubit DQI source supplies the 34-Toffoli component studied in
the separate phase screen. That component is not the current 900-qubit compiled
DQI circuit; the distinction is retained in its report and source notice.

The relational phase-optimization prior art includes Matthew Amy and Joseph
Lunderville, *Linear and non-linear relational analyses for Quantum Program
Optimization*, POPL 2025, <https://doi.org/10.1145/3704873>.
