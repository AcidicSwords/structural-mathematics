# Astra: continue the Structural Mathematics research campaign

For the current handoff across agents, start with the [research branch and proof ledger](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/autonomy/STATE.md) and the [working proofs and exact restart point](https://github.com/AcidicSwords/structural-mathematics/blob/research/proof-continuation/autonomy/STATE.md).

## Original launch instructions

Obtain the project below and continue its existing research campaign autonomously. This file is the handoff; all source, proofs, evidence and task records are in GitHub. Start substantive work from the verified checkpoint, and continue through justified prerequisites and independent tasks. The aim is to use the project's checked consequence calculus to conduct research, then complete the verified operator and observation compiler described in `GOAL.md`.

- Repository: https://github.com/AcidicSwords/structural-mathematics
- Published branch: `main`
- Required research baseline: `92c5680ffe010ec4654631b7dacca86b510c63b1`
- Baseline source tree: `bfa199e3d6f2deda7e1bcc4ccd7578018b62398e`
- Baseline permalink: https://github.com/AcidicSwords/structural-mathematics/commit/92c5680ffe010ec4654631b7dacca86b510c63b1

The handoff itself is added in a successor commit. Use the current `main` containing this baseline; preserve subsequent work. The baseline identifies the checked research content, not an instruction to reset the repository to an older revision. Earlier ZIPs are not required for this campaign. Historical archives absent from the repository remain a separate source-restoration obligation.

## Acquire and identify the checkout

For a new checkout:

```sh
git clone https://github.com/AcidicSwords/structural-mathematics.git
cd structural-mathematics
git rev-parse HEAD
git merge-base --is-ancestor 92c5680ffe010ec4654631b7dacca86b510c63b1 HEAD
```

The last command must exit successfully. For an existing checkout, inspect its branch and local changes, fetch `origin`, and integrate the published baseline without discarding user work. Use an isolated branch or worktree when necessary. Record the actual starting commit in the continuation checkpoint. Do not infer access or successful checkout from this document alone.

## Read the existing contract

Read `AGENTS.override.md` and the preserved `AGENTS.md` explicitly, then `GOAL.md`, `AUTONOMY.md`, `WORKBENCH.md`, and `autonomy/STATE.md`. Follow their source-reading and verification instructions. The main authorities are:

| Purpose | Files |
|---|---|
| Campaign outcome and dependencies | `GOAL.md`, `autonomy/tasks.json` |
| Exact mathematical contracts | `math/RESEARCH_CALCULUS.md`, `math/OBSERVATION.md`, original source maps, `docs/successor_registry.json` |
| Checked declarations and statement review | `docs/workbench_ledger.json`, `docs/proof_reviews.json`, actual Lean declarations |
| Remaining scope and limitations | `docs/contract_scope.json`, `docs/CONTRACTS.md` |
| Research method and continuation | `docs/RESEARCH_ENGINE.md`, `AUTONOMY.md`, `autonomy/STATE.md` |
| Executed verification | `verification/research-run/` and task evidence records |

## Bootstrap and verify the starting state

Use Python 3.10 or newer, Git, and elan with the repository's pinned Lean and mathlib. The recorded run used Python 3.12, Lean 4.19.0 and SymPy 1.14.0. `WORKBENCH.md` supplies Windows and Unix environment setup. Install `requirements.txt` in the project environment; retain the toolchain and Lake lockfile pins.

Run from the repository root with that Python environment:

```sh
python -m pip install -r requirements.txt
python tools/verify_release.py
python tools/proof_index.py
python tools/research.py check
python tools/research.py next
```

The queue/provenance check is not a fresh Lean build. Use the existing executed evidence to understand the baseline, and verify implementation changes with the appropriate targeted build and tests. The integrated acceptance command is:

```sh
python tools/check_workbench.py --regressions --log-dir check-logs
```

Keep actual transcripts and failures. Resolve ordinary environment or elaboration problems without weakening claims or refreshing evidence just to make a status indicator pass.

## First substantive task: `research_corpus_bridge`

At the pinned research baseline, three foundation tasks are complete and 17 required tasks remain. Read the live queue in case work has progressed. The recorded next task is `research_corpus_bridge`: bind actual reviewed Lean theorem instances to typed semantic rules in the checked research calculus.

Start with a deliberately supported theorem family and one genuine source-bound instance of CO.03 or FI.05. Preserve every required hypothesis, parameter, source, variable, witness and observation index. Retrieve the exact source statements, including:

```sh
python tools/proof_index.py --show RC.05
python tools/proof_index.py --show CO.03
python tools/proof_index.py --show FI.05
```

Expected deliverables are:

- `formal/SpectralCertificates/CorpusAdmission.lean`
- `tools/compile_research_corpus.py`
- `docs/RESEARCH_CORPUS.md`
- `tests/verify_corpus_admission.py`

Prove the admission-soundness bridge. Concrete capability data must be bound to the actual reviewed declaration and checked instantiation. Reject stale sources, changed or independently chosen witnesses, omitted premises and stronger observation consumers. A theorem's name, a dependency edge, or an `admitted` JSON flag does not establish its mathematical application. Do not assume arbitrary dependent Lean types admit a complete automatic Horn-rule extraction.

Read the exact acceptance criteria in `autonomy/tasks.json` before starting. Use `python tools/research.py start research_corpus_bridge` when that task is ready. Record completion through the structured record interface documented in `AUTONOMY.md`, with current evidence and actual statement review. Then continue through proof-producing macro generation, verified planning/replay, and the operator/observation compiler according to the queue.

## Autonomous research standard

Use explicit conditions, consequences and discriminating examples to choose the next step. Develop proofs, exact counterexamples and executable checks; admit a reusable capability only when its premises and conclusion are justified. Preserve source binding, witness correlation and the scope of every observation. Use counterexamples to repair contracts openly and invalidate affected dependencies.

Keep proposed lemmas, finite computational evidence and universal Lean results distinct. No `sorry`, `admit`, `sorryAx`, custom axioms, unverifiable native proof oracles, or silent weakening. Check elaborated types and axiom dependencies as well as compilation. Preserve all 166 original manifest-covered payloads. Source fidelity, formal verification and novelty assessment remain separate obligations.

Delegate independent proof review or experiments when supported, with explicit file ownership. After a meaningful result, record the exact source versions, executed checks, result or obstruction, failed approaches, affected dependencies and next concrete step. Continue to the next justified task without routine confirmations. Respect the running session's permissions, budget and pauses, and leave a precise checkpoint when interrupted. Do not substitute more planning, theorem counts, or closed task labels for the campaign's implemented and verified outcome.

## Baseline evidence and remaining gap

The pinned baseline records a successful full gate in `verification/research-run/run.log`, with 197 named theorems and 468 kernel-replayed project declarations. Ten source records have mapped principal statements; this does not assert that every claim in those records is fully formalized. The finite research prototype reports 14 tests, 793 cost cases and 64 support cases. Queue/provenance tests report 21 passing tests. These are recorded executed results, not claims that this new session has already rerun them.

The prototype still assumes supplied admitted symbolic rules are valid. Its replay checks feasibility and declared cost, not optimality. Connecting real theorem authority to admitted capabilities, generating proof-producing macros, and establishing a Lean-linked planning/replay contract are the next substantive bridges. The compiler campaign and broader graphics project are not complete.

## Goal-mode objective

If the host supports persistent Goals, use the prepared objective in `GOAL.md` with the selected Astra model. This handoff supplies the research instructions; it does not activate a product mode or change permissions. The work can begin immediately in the available session.

**Begin by inspecting the actual checkout and current queue, then perform the next substantive proof or implementation step.**
