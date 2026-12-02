# Working on Structural Mathematics

Read the preserved [AGENTS.md](AGENTS.md) for the original mathematical and source-preservation contract. The [roadmap](GOAL.md) sets today's priorities. Start from the latest `main` and use [the shared handoff](autonomy/STATE.md) to see what has been proved, what another contributor is pursuing and the next open implication.

## Choose and verify a result

1. For a manuscript claim, run `python -X utf8 tools/proof_index.py --show ID`. Read the exact statement, prerequisites and existing Lean declarations. Identify the carrier, quantifiers, shared witnesses, protected observation and precise conclusion. For an application or competition, read its guide and the upstream specification that consumes the result. [Mathematical index](docs/CONTRACTS.md) · [Competition guides](competitions/README.md)
2. Build the affected Lean module during development. Inspect its elaborated type and `#print axioms`. Use only standard Lean axioms. Exclude `sorry`, `admit`, `sorryAx`, custom axioms and trusted native shortcuts. Test boundary cases and rejected inputs. Bind the proof to the actual data when an executable consumes it.
3. When a claim fails, preserve the original statement, exhibit the exact obstruction, and record the hypotheses and dependent claims affected by its repair. Distinguish universal proofs, finite computations, timings, upstream decisions and leaderboard scores. [Corrections](docs/PROOF_HISTORY.md)
4. Use the [verification guide](WORKBENCH.md) to run the relevant gate and update its existing statement review, ledger or application record. Run the full core gate once for a changed core proof or input. Reuse its recorded result when the checked inputs and pinned environment are identical. A new checkout, a guide edit or a competition download needs only its own setup check. Retain the 166 source payloads and the pinned Lean, Mathlib and SymPy environments. [Release verifier](tools/verify_release.py)
5. Commit a checked result on its topic branch. Update the handoff with the first unresolved step and where to reproduce the evidence. Coordinate independent work through separate branches or worktrees. If an approach fails or publication is unavailable, preserve the local checkpoint and move to an independent open implication. [Research procedure](AUTONOMY.md)

The compiler campaign's queue covers 20 required tasks and four follow-ons. All have evidence. Use the mathematical index and roadmap for subsequent work. [Compiler records](autonomy/records)
