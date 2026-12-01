# Build the mathematical workbench

The maintained workbench is on `research/operator-observation`. Its guide covers setup on Windows, Linux and macOS, checking an individual Lean theorem, replaying the compiler examples and registering a new proof. [Current setup and verification](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/WORKBENCH.md) · [Mathematical index](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/docs/CONTRACTS.md)

From an existing clone, use a clean worktree and switch to the research branch.

```sh
git fetch origin
git switch research/operator-observation
```

For an independent topic, start a branch from that checkout. The shared handoff identifies the next proof and its first missing implication. [Formalization roadmap](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/GOAL.md) · [Shared handoff](https://github.com/AcidicSwords/structural-mathematics/blob/research/proof-continuation/autonomy/STATE.md)

## Reproduce this main-branch checkpoint

The Lean sources on `main` reproduce the earlier 197-theorem workbench. Set up its [pinned Python requirements](requirements.txt) and [Lean toolchain](formal/lean-toolchain), then run the following command from its repository root. The archive gives the instructions and recorded scope at that revision. [Historical workbench guide](https://github.com/AcidicSwords/structural-mathematics/blob/48a1a9a97b1536ca82ba305ec858fd480d0d7d7d/WORKBENCH.md) · [This branch's ledger](docs/workbench_ledger.json)

```sh
python -X utf8 tools/check_workbench.py --regressions --log-dir check-logs
```
