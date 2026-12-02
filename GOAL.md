# Structural Mathematics · formalization roadmap

The goal is to establish exactly which claims in the preserved manuscripts and their registered successors follow from which hypotheses. For a true claim, connect the original definitions to the Lean theorem and its consequences. For a false claim, exhibit the failing input and identify the strongest repaired statement the proof supports. The mathematical index records the current scope of every source record. [Agent entry point](AGENTS.override.md) · [Mathematical index](docs/CONTRACTS.md) · [Definitions](docs/DEFINITIONS.md) · [Proof history and corrections](docs/PROOF_HISTORY.md)

## Contribution and competition priorities

Select a result by the observation it must preserve and the external decision it enables. Start with the exact input domain and verifier, prove the implication needed by the implementation, then test it on the same input against a reference. Report the cost model, the strongest measured comparison and any claim still open. An external acceptance or leaderboard score requires its own record.

| Work | Next mathematical or contribution milestone | Evidence that closes it |
| --- | --- | --- |
| NetworkX Laplacian centrality | Carry the exact deletion identity into upstream review. Any wider optimization must preserve the upstream signed diagonal adjustment, node ordering, normalization and exceptional paths. | The pinned patch, oracle agreement and real-network comparisons support the current implementation. Record an upstream review or merge separately. [Application](applications/networkx_laplacian/README.md) |
| Observation runtime | Use the all-word simulation to improve repeated execution on the attained carrier. For a faster table checker, prove complete unique coverage from the new check and reject malformed tables. | Recheck actual source, certificate and table bytes. Compare preparation and repeated-query costs separately, including a full-state table when feasible. [Checked runtime](docs/OBSERVATION_RUNTIME.md) |
| Google Quantum AI | Follow the active quantum handoff before choosing new work. Distinguish uniqueness of the promised error from correctness of the actual decoder. A replacement must supply the required phase, restore the syndrome and clear its scratch wires. | Replay all three tracks of the host archive, record verifier settings and costs, and identify any official score by its submission. [Branch and current experiments](autonomy/STATE.md#branches-and-worktrees) · [Quantum plan and scoring](competitions/google-verifiable-quantum-circuit-compilation/README.md) |
| Santa 2026 | Give the 48-register machine a replay semantics that retains all targets already observed. Use it to justify lower bounds and shorter block replacements whose suffix still executes. | Check invalid operands, bounds, overwritten targets and trailing instructions against the host scorer. Compare total instruction counts across the same complete puzzle set. [Santa plan and scoring](competitions/santa-2026/README.md) |

The original corpus keeps its own reviewed theorem types and source scopes. The runtime and graph application each carry a named proof contract and executable evidence. Competition milestones start as proposed mathematics and acquire a checked status when their own proof and replay exist. [Evidence and check commands](WORKBENCH.md#what-verification-covers) · [Competition workspace](competitions/README.md)

## Where to resume

Start from `main` and check the current handoff for work already in progress. These two manuscript records share SC.01 and can proceed independently of one another and of the competition work. [Current handoff and verified checkpoints](autonomy/STATE.md)

| Record | Starting mathematics | Next result |
| --- | --- | --- |
| SC.06, simultaneous integral envelope | SC.01 supplies the local finite lattice horizon. | Express each actual word row in a basis of the short integer lattice. Show that integrality of those coordinates at every prime gives integer coordinates. Prove the four characterizations. When they hold, identify the least common denominator as the lcm of the reduced entry denominators of words of length below the dimension. Include dimension zero. [Source](research/spectral_certificates/math/THEORY.md?plain=1#L97-L107) |
| SC.07, observable rate and intercept | SC.01 and SC.02 control the matrix-word bounds. | In a minimal reachable and observable realization of rank $r>0$, choose bases of actual prefix rows and suffix columns. Transfer boundedness of the normalized scalar observations to every normalized matrix entry. At an admitted rational weight, prove that a word of length at most $r-1$ attains the least scalar intercept. Handle the zero series separately. [Source](research/spectral_certificates/math/THEORY.md?plain=1#L108-L117) |

## From these proofs to the rest of the corpus

The following are routes through the registered mathematics. A contributor can take an independent route when another is occupied or a proof is blocked. Each index entry supplies its precise remaining scope. The source dependency table distinguishes written prerequisites, extensions and other relationships. The active dependency table also records actual Lean references. [Source dependencies](docs/dependencies.tsv) · [Active dependencies](docs/workbench_dependencies.tsv)

| Area | How to advance |
| --- | --- |
| Spectral certificates and reconstruction | After SC.07, combine it with SC.03 for the actual observable witness and repetition window in SC.08. SC.09 can proceed from SC.02 and SC.03 by deriving its comparison inequalities from the perturbed matrices. Revisit the acquisition and complexity clauses of the RR records even where the principal mathematical results are checked. SC.10 identifies research questions. [SC](docs/CONTRACTS.md#sc) · [RR](docs/CONTRACTS.md#rr) |
| Switching uncertainty and global geometry | Derive the sharp unrestricted threshold in RS.04 from RS.01 and SC.01–02, then address RS.05. For the geometry, OR.02 must establish reconstruction and termination from OR.01. OR.03 then requires an independent certificate for the complete region under its listed spectral prerequisites. [RS](docs/CONTRACTS.md#rs) · [OR](docs/CONTRACTS.md#or) |
| Operator interfaces and compression | Use FI.01, RR.01 and SC.01 for finite return acquisition in FI.02. It feeds the error-count and finite-budget results in FI.03–04. On the separate compression route, prove the general precision and lifting conditions in OC.04 before using them for OC.05. The existing binary example remains a finite instance. [FI](docs/CONTRACTS.md#fi) · [OC](docs/CONTRACTS.md#oc) |
| Implicit geometry and singular systems | Use the checked positive-flow results for IG.05, then address both directions of the complexity claim in IG.06. For the historical GS records, read the associated AU counterexample or qualification first. Track the reconstructed AC and PS sources under their own provenance. [IG](docs/CONTRACTS.md#ig) · [GS](docs/CONTRACTS.md#gs) · [AU](docs/CONTRACTS.md#au) · [AC](docs/CONTRACTS.md#ac) · [PS](docs/CONTRACTS.md#ps) |
| Contextual observation and research calculus | The released compiler exercises CO and RC on supported finite inputs. Review the remaining clauses of each source record separately, including the scope of plan prices in RC.04. A finite replay establishes exactly the submitted instance. [CO](docs/CONTRACTS.md#co) · [RC](docs/CONTRACTS.md#rc) · [Compiler release](docs/COMPILER_RELEASE.md) |

## How to close an obligation

1. **Read the record.** Run `python -X utf8 tools/proof_index.py --show ID`. Identify the precise carrier, quantifiers, zero cases, shared witnesses and conclusion. Compare the source to the existing Lean types and the record's remaining-scope text.
2. **Prove the missing implication.** Build the relevant module while developing the proof. For a failure, retain an exact counterexample, state which implication it refutes, and trace the effect on downstream claims. For an algorithmic claim, distinguish existence, construction, replay soundness and the stated cost model.
3. **Verify and integrate.** Review the elaborated theorem, its axioms and its connection to the source data. Run the full workbench checks at the integration checkpoint. Update the existing statement review, affected scopes and generated index. [Workbench procedure](WORKBENCH.md#extend-the-workbench) · [Statement reviews](docs/proof_reviews.json) · [Remaining scopes](docs/contract_scope.json)
4. **Hand off the next implication.** Push the topic branch and record the base and resulting commit or pull request, theorem with hypotheses, checks run and first open implication. Recheck each affected dependent record and update this roadmap when a listed starting point or prerequisite changes. Keep independent work on separate topic branches. [Shared handoff](autonomy/STATE.md)

For a corpus-wide completion review, visit every entry, including those marked **Principal statement checked**. Account for each construction, converse, implementation claim and complexity bound in its remaining-scope text. Record a correction or an explicitly open research question wherever the source requires one. Theorem counts and a completed compiler queue measure different things from whole-record coverage. [Coverage and exact theorem types](docs/workbench_ledger.json)

## Completed compiler campaign

The operator and observation compiler is a completed application for finite rational inputs integral at the specified prime. Its records retain the required proofs, executable replay, negative cases and measured workloads. The original campaign brief and acceptance criteria remain available at their published baseline. [Compiler goal and acceptance criteria](https://github.com/AcidicSwords/structural-mathematics/blob/92c5680ffe010ec4654631b7dacca86b510c63b1/GOAL.md) · [Completed task records](autonomy/records) · [Operating protocol](AUTONOMY.md)
