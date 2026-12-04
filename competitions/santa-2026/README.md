# Santa 2026 — The Elf Calculator

The current local portfolio uses 125,224 instructions. Seventeen scored puzzles have matching lower and upper bounds, including the 16-step optimum on scored_0892. [Proof and construction](../CONDITIONAL_OPTIMA.md) · [Organizer replay](certificates/certified_portfolio_replay.json)

Minimize the total number of arithmetic instructions across 1,000 puzzles. Each puzzle has its own starting values, target set and value limit. Kaggle replays every program. A single invalid program rejects the submission. All 1,000 puzzles count on the same leaderboard. [Competition](https://www.kaggle.com/competitions/santa-2026) · [Evaluation](https://www.kaggle.com/competitions/santa-2026/overview/evaluation)

Entry and team merger close on **January 21, 2027 at 23:59 UTC**. Final submissions close on **January 28, 2027 at 23:59 UTC**. Keep the organizer's puzzles and sample in this workspace's ignored `data/` directory. [Local setup](../README.md) · [Timeline](https://www.kaggle.com/competitions/santa-2026/overview/timeline) · [Competition rules](https://www.kaggle.com/competitions/santa-2026/rules)

## Replay one puzzle

Number the 48 registers from 0 to 47. Load `starting_values` in order starting at register 0. The remaining registers start undefined. A target counts as soon as it appears, including at initialization. Overwriting its register preserves that credit. Targets may appear in any order. [Puzzle specification](https://www.kaggle.com/competitions/santa-2026/data)

An instruction `[op,i,j,d]` reads both defined source registers before writing to `d`. All three indices are integers in range and may coincide. The operators are `+`, `-`, `*` and `/`. Results must be positive integers at most `value_limit`. Subtraction requires the first operand to exceed the second. Division requires exact divisibility. Every instruction costs one, including any executed after all targets have appeared. [Official replay and scorer](https://www.kaggle.com/code/metric/santa-2026-metric?scriptVersionId=370791448)

## First proof obligation

Formalize a state as the register contents together with the **set of targets already seen**. For a well-formed puzzle and a parsed instruction list, prove that replay succeeds exactly when the list executes legally and covers all targets, and that its cost then equals its length. Each instruction writes one value, so a successful continuation needs at least as many instructions as there are distinct targets still unseen. The practice file gives this bound at initialization. The project's finite-plan proofs illustrate how to pair a feasible path with a lower bound. [Practice data description](https://www.kaggle.com/competitions/santa-2026/data) · [Checked plan certificates](../../docs/RESEARCH_PLANNING.md)

For a local example, start with `[2]`, target `{2,4,8}` and set the limit to 8. This program overwrites the same register twice.

```json
[["+",0,0,0],["+",0,0,0]]
```

The writes are 4 and 8. Two targets were initially unseen, so two steps are optimal. The host's public scorer was exercised offline on these cases with the same initial puzzle.

| Change to the example | Offline result |
| --- | --- |
| Use the displayed program | 2 instructions |
| Append `["/",0,0,0]` | 3 instructions, including the trailing write of 1 |
| Remove the final instruction | Rejected because 8 is missing |
| Append another `["+",0,0,0]` | Rejected because 16 exceeds the limit |

## Reproduce the baseline

The organizer's sample replayed locally on 2 December 2026 with **1,490,379 instructions across all 1,000 puzzles**. The metric's self-test also passed. The 200 unscored practice puzzles are the first comparison set for an independent interpreter. [Official metric](https://www.kaggle.com/code/metric/santa-2026-metric) · [Competition files](https://www.kaggle.com/competitions/santa-2026/data)

From this event folder with the competition environment active, pull the host notebook, export its code cell and run the same replay:

```sh
kaggle kernels pull metric/santa-2026-metric -p runs/reference-metric
python -c "from pathlib import Path; import json; p=Path('runs/reference-metric/santa-2026-metric.ipynb'); cells=json.loads(p.read_text(encoding='utf-8'))['cells']; p.with_name('metric.py').write_text('\n\n'.join(''.join(c['source']) for c in cells if c['cell_type']=='code'), encoding='utf-8')"
python runs/reference-metric/metric.py --solution data/puzzles.csv --submission data/sample_submission.csv
```

| Baseline input | SHA-256 |
| --- | --- |
| `puzzles.csv` | `b0c70d849eca078a0e1cf9a4f7b47fd40b7435663f6f84de6725f84724500428` |
| `sample_submission.csv` | `5b9d3ba58b58c6b3c158ba2e7cc98ae66994a0f21168c95e65297214e274ab5d` |
| Scorer code, UTF-8 with LF line endings | `05ada72c559386bdd4bf71cbc13c15a5546d53d12863294bd63276ec104eea97` |

The first optimization to prove is replacing a legal block with a shorter legal block. At the boundary, preserve the values and definedness of all registers the suffix reads before its first write to them, and retain every target already covered. These conditions suffice for the suffix to repeat its writes and complete the puzzle. Check the replacement's serialized byte limit separately.

The scored artifact is a UTF-8 CSV with exactly `id,program` in that order. Include each ID from `scored_0001` through `scored_1000` once. Serialize each instruction list as a JSON array and let a CSV writer quote the cell. Kaggle permits at most 4,096 instructions and 131,072 UTF-8 bytes per program cell. A shorter verified team program and its official Kaggle score are open milestones. [Submission format](https://www.kaggle.com/competitions/santa-2026/overview/evaluation)
