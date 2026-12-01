# Autonomous research protocol

## Purpose and operating scope

Develop the campaign in [GOAL.md](GOAL.md) through substantive mathematical and executable results. The project needs exact statements, proofs, counterexamples, source-bound algorithms and reproducible evidence. A task list, a test harness, a larger theorem count, or polished documentation alone does not complete a mathematical campaign.

[Using the calculus to conduct research](docs/RESEARCH_ENGINE.md) gives the operational architecture, an example of alternative theorem interfaces, and the first concrete integration gates.

The app controls whether a Goal is active, its model and its execution budget. Repository instructions cannot activate a mode or keep a stopped run alive. While the campaign is active and budget remains, work through useful dependencies without routine permission requests. When execution must stop, leave a usable continuation point and identify the remaining objective honestly.

## Bootstrap or resume

Read the active root wrapper and the preserved `AGENTS.md` for source fidelity and proof integrity. Then read:

- `GOAL.md` and `WORKBENCH.md` for the campaign and current build;
- `math/RESEARCH_CALCULUS.md`, `math/OBSERVATION.md` and the exact source sections relevant to the selected task;
- `docs/workbench_ledger.json`, `docs/proof_reviews.json` and `docs/contract_scope.json` for checked scope;
- `autonomy/tasks.json` and `autonomy/STATE.md` for dependencies, prior attempts and the next action.

Inspect the checkout and preserve unrelated user or agent changes. Run from the repository root:

```sh
python tools/research.py check
python tools/research.py next
python tools/research.py status
```

Use the validated task schema and supported structured mutations as the queue interface. The default `next` command considers required tasks and their transitive prerequisites. It returns no next task when they are complete, leaving final review before any new optional campaign. Optional frontiers remain available for explicit selection or as a justified prerequisite. Do not invent extra command options or silently rewrite dependencies to make a task appear ready. If a dependency is missing, work on that dependency or select a genuinely independent task. A task marked completed must have its required evidence; a status label is not a mathematical premise. Acceptance of task metadata is separate from semantic review and the actual proof gate.

Start the selected task, then submit a structured record at a checkpoint. Replace `TASK_ID` with its actual identifier:

```sh
python tools/research.py start TASK_ID
python tools/research.py record autonomy/records/TASK_ID.json
```

The record is a JSON object with these fields:

| Field | Content |
|---|---|
| `task_id`, `status` | Actual ID; `in_progress`, `done`, `blocked` or `refuted` |
| `summary` | Nonempty account of what changed |
| `evidence` | Array of `{ "path": "relative/path", "sha256": "digest" }`; the digest is optional and otherwise computed when recording |
| `declarations` | Array of full Lean declaration names |
| `statement_review` | Required nonempty fidelity review for `done` |
| `blocker` | Required nonempty explanation for `blocked` |

Use repository-relative evidence paths. The tool checks bindings, dependencies and applicable declaration requirements; it does not run Lean or perform the mathematical review. Completion also requires every declared deliverable to exist and binds its contents, the recorded result and statement review, and the relevant proof-source snapshot. The conservative proof snapshot covers existing proof modules and pinned Lean/Lake metadata; later new independent modules do not change that snapshot, while edits to existing captured sources require revalidation. Re-record stale evidence only after the appropriate proof/test gate and review have actually been repeated. Prefer these mutations to hand-editing statuses.

`start` accepts a pending or already in-progress task. To reopen a blocked, stale, refuted, or previously completed task, submit a structured `record` with `status: "in_progress"` and a specific new approach or reason for revalidation. Preserve the earlier attempt. A refutation requires an explicit corrected contract before the false original claim can support later work; changing its status alone does not repair the mathematics.

Retrieve exact source text through the active index:

```sh
python tools/proof_index.py --show CO.03
python tools/proof_index.py --show FI.05
```

The index combines immutable original records with the successor registry and checks source bindings. For an original record, `python tools/catalog.py show FI.05` also exposes the historical catalog. Read the actual Lean declaration and relevant implementation before relying on an informal summary. Check recent primary literature when the claim’s status, novelty or required library API is uncertain.

## One research iteration

Use the checked calculus to represent the research question as well as track it. For each substantive target, retain its exact source, parameters, shared witnesses, permitted observations, and genuinely established conditions. Write down the conditional rules actually justified by the relevant theorem types. Proposed proof strategies remain candidates; a dependency list does not imply the conjectured conclusion.

When a finite premise palette is available, identify its minimal sufficient supports, using the exact reference only within its declared symbolic scope. They are outstanding obligations, not promises that the assumptions can be acquired. When a condition is proved, use the residual-support law to update affected targets under the unchanged rule/source contract. Do not sum independent subgoal costs when a capability can be shared; use an explicit acquisition/action model if making an optimality claim.

Retain useful derived implications as macros only with a replayable derivation using prior admitted rules from the macro's own premises. A separately proved new theorem may expand the calculus; recompute or justify transfer of affected boundaries. Preserve signed operator information and common-witness identities inside the relevant certificates. Equality of support labels is not operator equality. The Python `admitted` flag is not the missing real-corpus admission proof: completing that bridge is the next required research task.

**Select a consequential increment.** Identify the task, exact desired statement or executable behavior, its prerequisites, its intended use, and the evidence that would establish it. Prefer an increment that removes a real obstacle in the campaign: a missing implication, a constructive witness, a checked algorithm, a necessary counterexample or an integration bridge.

**Plan briefly, then work.** Record the carrier, hypotheses and main approach. A useful plan names the source contract, files to own, the first proof or experiment, and the validation gate. Proceed to actual derivation and implementation in the same iteration.

**Investigate independently.** Distinguish a failed proof technique from a false theorem. Use small exact examples to challenge quantifiers, cancellation, rank deficiency, zero cases, tied choices and boundary precision. When computation suggests a theorem, derive the general argument and identify any remaining acquisition or complexity claim. Do not promote experimental success into universal proof status.

**Use parallel review when available.** Give one agent a proof or implementation with defined file ownership and another an independent search for missing assumptions or counterexamples. Shared files require an explicit owner. Review the returned mathematical argument, actual file diff and executed evidence before integration. Parallel workers do not make unreviewed claims authoritative.

**Compile and inspect incrementally.** Use the pinned Lean toolchain and mathlib. Build the changed module during proof development; for example, from `formal/`, a change to the separation module is checked with `lake build SpectralCertificates.ValuedSeparation`. Inspect the elaborated type and `#print axioms` of new theorems. Check that hypotheses and conclusion still match the source claim. For executable changes, run the relevant exact reference, adversarial input or certificate replay. Preserve actual errors and results instead of reporting an intended run as completed.

**Integrate useful results.** Import new checked modules through the workbench, add audit entries, review their statements, update the affected scope and successor source bindings, and regenerate the active ledger using the procedure in `WORKBENCH.md`. Record positive and negative evidence with its source version. Definitions, proofs, algorithms and prose must agree before calling the increment complete.

Source edits normally make a reviewed ledger stale during development. Finish the targeted proof, compilation, audit and regeneration before claiming a validated checkpoint. Staleness is not a user-access blocker, and updating recorded hashes alone is not revalidation. If an experiment must be parked uncompiled, preserve it in an isolated worktree or a clearly non-authoritative draft outside the audited `formal/SpectralCertificates/` glob. Restore the active module tree to a buildable state so independent research can continue.

## Failed approaches and false claims

An unchanged retry is not an experiment. After two or three substantively different unsuccessful approaches, make a checkpoint containing the attempted arguments, exact failing step, and the smallest unresolved prerequisite. Then choose a better formulation of that prerequisite or move to an independent ready task. Revisit the original task when a new lemma, source, representation or counterexample changes the situation.

A legitimate blocker names an actual obstruction: an unavailable input, a necessary unproved lemma, an unsupported tool operation, a failed mathematical premise, or a resource limit. Record evidence and a concrete route to unblock it. A difficult proof is not automatically an external blocker. If its prerequisite can be investigated locally, create or refine the dependent task and continue that work. Do not mark every remaining task blocked to manufacture campaign completion.

If the statement is false, retain an exact counterexample and explain which quantified claim it refutes. Preserve the historical statement. Add an explicitly corrected successor contract with its revised hypotheses and dependencies; do not silently weaken the old theorem or redefine its terms. Trace all downstream uses, remove invalid admissions, and invalidate or rebuild dependent certificates and source bindings. A rigorous disproof can complete a research question while leaving its proposed application open.

## Verification at meaningful checkpoints

Use changed-target checks within an iteration. Do not rerun unchanged archives, all historical suites or the whole workbench after every tactic edit. Reuse evidence only when its inputs and assumptions are unchanged. A change to a theorem statement, implementation, certificate input or dependency requires the corresponding evidence to be re-established. Adding an unrelated proof need not invalidate an earlier task whose reviewed files and dependency checkpoints remain unchanged; the checker, rather than a blanket reset, determines which bindings are stale.

At a meaningful integrated checkpoint, regenerate and review the active proof records, then run the complete active gate from the repository root:

```sh
python tools/check_workbench.py --regressions --log-dir check-logs
```

This gate checks the preserved release, reviewed sources, finite observation example, pinned dependencies, Lean workbench, axiom/kernel audit, retained fixture and active regressions. Keep the transcript and its actual result. Run historical checks again when historical source handling changes or a specific remaining risk requires them, rather than as a ritual on every iteration.

Never repair a failed gate by deleting its meaningful condition, changing original manifest hashes, accepting an unproved oracle, or relabeling an unverified result. Diagnose the mismatch, fix the underlying proof or artifact, or document the exact remaining limitation.

## Persistent state and continuation

Keep `autonomy/tasks.json` consistent with its validated schema and use `start`/`record` for task progress. Keep `autonomy/STATE.md` as the human-readable resume point and continuation log. At a checkpoint, update its current summary and append a dated entry recording:

- the task and source contracts, checkout/commit and relevant source versions;
- the result obtained, exact hypotheses, and changed files;
- commands actually executed, outcomes, and transcript paths;
- distinct failed approaches, blockers and invalidated evidence, if any;
- the next concrete proof step or experiment, and the next independent task if this one cannot proceed.

Keep this record concise enough to use. Store large outputs in their transcript files, not repeated in the state summary. Before changing tasks, stopping for a budget limit or handing work to another agent, make sure unfinished code and proofs are clearly identified. Resume from recorded evidence instead of repeating completed discovery. Local branches and coherent local commits are available for preserving research checkpoints; do not overwrite unrelated work.

## Completion and communication

Continue toward the end-to-end acceptance criteria in `GOAL.md`. An intermediate lemma, passing test suite or all-closed task board is insufficient if the campaign still lacks its promised mathematical or executable bridge. A claimed completion must identify the implemented result, its exact checked scope, reproducible evidence and any remaining limitations.

If all remaining independent work is genuinely blocked, document the evidence and next action needed to unblock each path. If the app ends the run before the objective is achieved, report a checkpoint rather than completion. A publication or access limitation should not prevent independently useful local proofs, experiments or documentation from progressing.

Keep progress reports short and concrete: what was established or refuted, what remains uncertain, and which next step will resolve it. Follow the current user’s steering while preserving the campaign objective unless they replace it. Use the session’s actual authorization for remote publication, PRs, external services and spending; these files neither enlarge those grants nor require renewed permission for ordinary authorized local work.
