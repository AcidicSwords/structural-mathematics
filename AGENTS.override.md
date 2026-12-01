# Active research instructions

This is the active root instruction wrapper for the ongoing Structural Mathematics project. Codex selects `AGENTS.override.md` before `AGENTS.md` in the same directory. **Read the preserved [AGENTS.md](AGENTS.md) explicitly**: its requirements for mathematical fidelity, source preservation, exact evidence and honest proof status remain part of this workflow. Its initial milestones, old proof-status statements and reference to the original “final ledger” describe the handoff, not the current workbench.

For Claude, Gemini or a returning Codex session, use the [verified state](autonomy/STATE.md) and the [shared proof handoff](https://github.com/AcidicSwords/structural-mathematics/blob/research/proof-continuation/autonomy/STATE.md). The compiler queue is complete. Use the [mathematical index](docs/CONTRACTS.md) to locate open source records and their precise remaining claims.

## Start and continue

1. Read [GOAL.md](GOAL.md), [AUTONOMY.md](AUTONOMY.md), [WORKBENCH.md](WORKBENCH.md), [math/RESEARCH_CALCULUS.md](math/RESEARCH_CALCULUS.md), [math/OBSERVATION.md](math/OBSERVATION.md), the active ledger and scope below, [autonomy/tasks.json](autonomy/tasks.json), and [autonomy/STATE.md](autonomy/STATE.md).
2. From the repository root run `python tools/research.py check`, then `python tools/research.py next`. Use `python tools/research.py status` to inspect the campaign. Use the tool's structured task mutations as documented in `AUTONOMY.md`; do not refresh stale evidence merely to pass a status check. Resolve the actual prerequisites of the next task before changing its conclusion or dependencies.
3. State a short plan, then do the research: inspect the exact source, develop proofs or counterexamples, implement the relevant algorithm or checker, and execute the appropriate verification. Documentation and scheduling support that work; they do not replace it.
4. Continue through independent unblocked tasks while the user’s campaign is active and the app provides execution budget. A completed small subtask is a checkpoint, not automatically the end of the campaign.

These files organize work. They do not activate Goal mode, choose a model, alter global configuration, extend an execution budget, or grant additional tool permissions. The current user instruction and the app’s actual controls govern the running session.

## Source and status authority

| Question | Authority |
|---|---|
| Current campaign and priority | `GOAL.md`, `autonomy/tasks.json`, the current user’s steering |
| Exact written statement and prerequisites | Original source maps plus `docs/successor_registry.json`; retrieve the hash-checked text with `python tools/proof_index.py --show ID` |
| What has actually been checked | `docs/workbench_ledger.json`, actual Lean types and axiom/build transcripts |
| Statement fidelity and remaining obligations | `docs/proof_reviews.json`, `docs/contract_scope.json`, `docs/CONTRACTS.md` |
| Resume point and attempted approaches | `autonomy/STATE.md` and the task’s recorded evidence |

The immutable campaign baseline records the earlier 145 named theorems and 90 source records. The research-calculus extension adds new checked results; read the current generated counts rather than perpetuating the baseline. Neither inventory is a quota or completion criterion. `docs/formalization_ledger.json` and the original manifest remain historical source artifacts. Preserve all manifest-covered bytes; add successor proofs and corrected contracts separately.

## Research standard

- Establish the requested mathematical statement under its exact hypotheses. Preserve quantifiers, zero cases, correlations, chronology, coefficient rings and distinctions between a finite instance and a universal theorem.
- No `sorry`, `admit`, `sorryAx`, custom axioms, unverifiable native oracles, or silent weakening. Check actual elaborated types, dependencies and axioms. A compilation pass does not by itself establish fidelity to the source contract.
- Use exact experiments to discover or refute claims. Record numerical evidence with its actual scope. Acquire current primary sources when needed; separate classical foundations, a useful formal bridge and a genuinely new result.
- When a claim fails, retain an exact breaker, state the corrected successor contract explicitly, and invalidate affected claims and evidence. Do not force the original conclusion through altered definitions.
- Delegate independent proof review or adversarial exploration when available, with explicit file ownership. Integrate only after checking the returned argument and executed evidence.

## Autonomy and checkpoints

Proceed with ordinary local research, reversible code/documentation changes, targeted builds, tests, branches and useful local commits within the campaign. Do not ask for routine permission already supplied by the project goal. Apply the actual session’s grants to remote pushes, PR creation, external services and spending; these instructions do not expand them. Unavailable publication must not stop useful local research.

Use the iteration and checkpoint rules in `AUTONOMY.md`. Avoid unchanged retry loops and repeated full-history checks. After two or three substantively different failed approaches, record what failed, isolate the next mathematical prerequisite, and pursue another independent task if appropriate. Do not label an unfinished proof blocked merely to close the queue. A stale ledger during proof editing is a normal integration obligation, not a reason to ask the user to unblock research. Keep parked experiments outside the authoritative audited module tree. Before a handoff or budget stop, preserve exact progress and a concrete next action in the task state and continuation log.
