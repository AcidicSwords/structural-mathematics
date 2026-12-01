# Autonomous campaign checkpoint

## Continue from a fresh checkout

The active mathematical proofs are on `research/operator-observation`. Start there to see the checked results, their hypotheses and the next independent source records. The continuation branch holds any proof sources still being integrated. [Verified research and ledger](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/autonomy/STATE.md) · [Live handoff for Codex, Claude and Gemini](https://github.com/AcidicSwords/structural-mathematics/blob/research/proof-continuation/autonomy/STATE.md)

## Historical main-branch snapshot

- Objective: complete the checked research calculus's real-corpus and generation bridges, then use them to advance the verified operator/observation compiler. See GOAL.md.
- Verified progress: `research_calculus_kernel`, `research_conditional_boundary`, and `research_planning_reference` are complete within their recorded scopes. The queue has 20 required tasks; 17 remain, plus four optional frontiers.
- Current proof inventory: 197 named theorems, 468 kernel-replayed project declarations, and 95 source records. Ten records have mapped principal statements; this does not assert every claim in those records is formalized.
- Immutable starting inventory: autonomy/baseline.json retains the earlier 145 named theorems and 90 source records.
- Product state: no native Codex Goal was activated by these files. The user activates the prepared objective in their supported Codex surface.
- GitHub continuation: `main` in https://github.com/AcidicSwords/structural-mathematics. The checked research baseline is `92c5680ffe010ec4654631b7dacca86b510c63b1`, extending original base `62b18d07e3b1dbc9728b6822b5b4907329cb7e5e`. See `ASTRA_HANDOFF.md` for checkout verification and continuation; preserve later work containing that baseline.

## Next substantive action

Run from the repository root:

```sh
python tools/research.py check
python tools/research.py next
```

The next task is `research_corpus_bridge`. Read its exact acceptance criteria and retrieve the source statements with `python tools/proof_index.py --show RC.05` and `python tools/proof_index.py --show CO.03`. Choose a supported family of actual theorem instances, retain all source and witness indices, and prove the bridge from those checked instances to semantic rules in `ResearchCalculus`. Begin with a precise typed interpretation and one real source instance; do not turn a string label or JSON `admitted` flag into proof authority.

The detailed research loop and an example of alternative theorem routes are in docs/RESEARCH_ENGINE.md. The original independent operator branches remain available: observable-lattice acquisition, the factorized-test/rank bridge, and finite-field probe construction. Use the validated queue and explicit file ownership for parallel work.

## Evidence available

- Integrated build, fresh axiom/kernel audit, certificate replay and regression summary: verification/research-run/run.log.
- Full per-check transcripts: verification/research-run/.
- Current proof authority and exact types: docs/workbench_ledger.json.
- Source contracts and boundaries: math/RESEARCH_CALCULUS.md and docs/contract_scope.json.
- Finite planning/support evidence: evidence/research_calculus_results.json; 14 tests, 793 finite cost cases, 64 support cases. Shared capability cost 5 versus an independent-prerequisite sum of 8.
- Queue/provenance guards: tests/verify_research_queue.py; 21 tests passed. Initial workflow preparation transcript: verification/autonomy-run.log.
- Structured completion records: autonomy/records/research_calculus_kernel.json, research_conditional_boundary.json and research_planning_reference.json.

All 166 original manifest-covered payloads remain unchanged. The full workbench gate passed after the new formal modules were integrated. The original observation and historical evidence remain in their established directories.

## Limits and failed approaches retained

The finite prototype assumes the supplied admitted symbolic rules are valid; it does not load real proof authority. Its replay establishes feasibility and declared cost, not minimum-cost certification. The support constructor and Python implementation have not yet been connected by a Lean refinement proof. These are the explicit next bridge tasks, not hidden completed claims.

The checked separate-witness breaker prevents conflating independent existential witnesses. The reference retains the shared-cost failure of independent subgoal optimization, invalid source/rule/cost/target rejections, candidate exclusion, and cap-induced unresolved outcomes. Initial Lean elaboration issues were repaired without changing theorem meaning; no unresolved mathematical counterexample to a claimed theorem was suppressed.

No campaign task is currently left in progress. Resume by starting the next selected task and doing the actual proof/implementation work, rather than regenerating this planning package.

## Resume discipline

After each meaningful increment, record the exact task and source versions, result or counterexample, commands actually executed, transcript paths, failed approaches, affected dependency/certificate invalidations, and the next concrete proof step. Keep large outputs in transcript files. Task status and dependencies live in autonomy/tasks.json; this note supplies human-readable continuation context. A pause, resource cap or lack of an external publishing action is not mathematical completion.
