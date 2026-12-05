# Kaggle workspaces

The `competition/quantum` branch integrates the December 4 competition checkpoint and the previously isolated loader work. [Current quantum baseline and exact compiler extension](google-verifiable-quantum-circuit-compilation/README.md). The historical proof archives and source-specific receipts retain their original scope.

Santa puzzle 892 has a certified 16-instruction optimum. The quantum search computes the best of all 16,777,216 gauge choices per fixed mask and measures what a circuit can gain from that choice. [Optimality proofs and current measurements](CONDITIONAL_OPTIMA.md) · [Fresh replay instructions](COMPETITION_REPLAY.md)

| Competition | Mathematical focus |
| --- | --- |
| [Google Quantum AI – Verifiable Quantum Circuit Compilation](google-verifiable-quantum-circuit-compilation/README.md) | Connect the promised DQI decoding law to the phase and restored registers of a serialized circuit. The [branch handoff](../autonomy/STATE.md#branches-and-worktrees) points to current experiments. |
| [Santa 2026 – The Elf Calculator](santa-2026/README.md) | Give the organizer's register machine exact replay semantics, then use a lower bound and a shorter legal program to certify an improvement. |

Each event guide identifies the host's evaluation, examples, deadlines and open proof. General results go into the Lean workbench when their hypotheses and uses have been reviewed. Use the event directory for the implementation that consumes them. [Project roadmap](../GOAL.md) · [Current handoff](../autonomy/STATE.md)

The conditional-boundary branch adds two independent shortest-program checks for Santa, a whole-file lower bound, and a fixed-table lower bound for the quantum loader. The comparison reports the actual scorer, the available upper bound and the scope of each optimality statement. [Certificates, scores and reproduction](STRUCTURAL_SWEEP.md)

## Local setup

From the repository root, create a Python 3.12 environment for the official CLI and the Santa scorer. On Windows PowerShell:

```powershell
py -3.12 -m venv competitions/.venv
.\competitions\.venv\Scripts\python.exe -m pip install -r competitions/requirements.txt
.\competitions\.venv\Scripts\Activate.ps1
```

On Linux or macOS:

```sh
python3.12 -m venv competitions/.venv
. competitions/.venv/bin/activate
python -m pip install -r competitions/requirements.txt
```

Authenticate once per Kaggle account with `kaggle auth login`, or store an account API token in your user profile at `~/.kaggle/access_token`. An account can access both competitions after joining each on Kaggle. If PowerShell activation is disabled, invoke `.\competitions\.venv\Scripts\kaggle.exe` directly. [Official CLI authentication](https://github.com/Kaggle/kaggle-cli/blob/main/skills/references/auth.md)

```sh
kaggle --version
kaggle competitions list --group entered --search "Elf Calculator"
kaggle competitions list --group entered --search "Verifiable Quantum Circuit Compilation"
kaggle competitions download santa-2026 --path competitions/santa-2026/data --unzip
kaggle competitions download google-verifiable-quantum-circuit-compilation --path competitions/google-verifiable-quantum-circuit-compilation/data --unzip
```

For the host inventory, use `kaggle competitions files COMPETITION --page-size 100` with the slug from the corresponding download command. Each workspace ignores `data/` for host files, `runs/` for local verifications and `submissions/` for candidate archives or CSVs. Keep credentials in the user profile. Commit original proofs, implementations and evidence that can be published under the event rules. A local sample replay, a team candidate and an official submission have different evidence.
