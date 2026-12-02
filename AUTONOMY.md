# Research procedure

Start from `main` and choose a specific open implication in the shared handoff. The roadmap gives independent routes for manuscript proofs, contributions and the two competitions. [Handoff](autonomy/STATE.md) · [Roadmap](GOAL.md) · [Project instructions](AGENTS.override.md)

## One research iteration

1. Read the exact source with `python -X utf8 tools/proof_index.py --show ID`, or the host's verifier and evaluation rule for an application. State what a proof would let a program or another theorem conclude.
2. Inspect the strongest existing statement and its actual dependencies. Challenge necessity with exact counterexamples, including zero, empty and degenerate cases. A changed source, a changed witness or a stronger observer needs a new justification.
3. Prove the implication and build its module. For a consumed certificate, replay actual serialized inputs, then mutate a premise or witness and check rejection. Record the theorem's quantifiers, the scope of any finite reference comparison and the result of the appropriate gate. [Verification and registration](WORKBENCH.md#extend-the-workbench)
4. For a library contribution, compare with the pinned upstream implementation and independent oracle. For a competition, compare a candidate and its baseline under the same host verifier settings. Record a hosted result separately when it exists. [NetworkX application](applications/networkx_laplacian/README.md) · [Competition workspaces](competitions/README.md)
5. Commit the result and leave its consequence and first open dependency in the handoff. If a strategy fails, give the smallest failing example or missing lemma and continue an independent task. Assign one worktree to each simultaneous line of work.

## Completed compiler campaign

The queue covers the operator and observation compiler, including its four follow-ons. All 24 records have evidence. The live mathematical index tracks the remaining source claims. [Tasks and acceptance criteria](autonomy/tasks.json) · [Completion records](autonomy/records) · [Mathematical index](docs/CONTRACTS.md)

```sh
python tools/research.py check
python tools/research.py next
python tools/research.py status
```

`check` validates recorded bindings and dependencies. `next` returns null once its required work is closed. For changes to a declared task, use `python tools/research.py start TASK_ID` or submit a checkpoint with `python tools/research.py record autonomy/records/TASK_ID.json`. To reopen a completed or blocked record, record `in_progress` with a specific new approach. Preserve the earlier attempt.

A checkpoint carries the task ID, status, summary, declarations and repository-relative evidence. Completion also binds the deliverables, statement review and proof sources. A blocked checkpoint names its obstruction. Revalidate changed evidence by running its proof or test before updating the binding. The source-bound admission, macro and plan records give worked examples. [Research calculus](docs/RESEARCH_ENGINE.md) · [Admission and rejected mutations](docs/RESEARCH_CORPUS.md)
