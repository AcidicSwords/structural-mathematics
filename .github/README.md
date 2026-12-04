# Structural Mathematics

This project studies which observations determine a system's behavior and which computations can be simplified without changing those observations. Lean records the precise hypotheses and proofs. The executable applications bind those results to actual inputs and compare their behavior and cost with independent references.

**Start here if you are working in this repository.** The common agent instructions show how to trace a claim from its definitions and prerequisites to its proof, consumer and counterexample. The branch handoff identifies work already underway. [Agent entry point](../AGENTS.override.md) · [Branches and worktrees](../autonomy/STATE.md#branches-and-worktrees)

## Work on the project

| Area | What you can do |
| --- | --- |
| Mathematical corpus | Follow a manuscript claim to its exact source, Lean statements, counterexamples and remaining obligations. [Mathematical index](../docs/CONTRACTS.md) · [Definitions](../docs/DEFINITIONS.md) |
| Conditional boundary responses | Derive an exact weighted interface from a support condition, or find the few sources that determine its best possible error. [Theory, worked example and prior art](../math/CONDITIONAL_BOUNDARY.md) |
| Low-rank measurements over every prime | A single integer design attains the optimal 16 readings for rank two and 21 for rank three on a five-by-five matrix. The dual seeds work at all widths. [Construction and proof](../math/FIVE_ROW_PROBES.md) · [General bounds](../math/INTEGRAL_PROBES.md) |
| Transfers to open problems and competitions | Follow the same test through all seven Clay problems, Erdős problems, quantum tomography, physical gaps, chemistry, tree distributions, logic and both competition metrics. [Results, literature and reproducible witnesses](../docs/RESEARCH_TRANSFERS.md) |
| Observation compiler and runtime | Reduce a prime-integral matrix system to its attainable observations, check its certificate and execute repeated queries. In the four-coordinate example, equality of $x$ and $4y$ modulo eight characterizes all future outputs, giving 16 classes among 4,096 states. [Compiler](../docs/COMPILER.md) · [Checked runtime](../docs/OBSERVATION_RUNTIME.md) |
| NetworkX contribution | Reproduce the exact cancellation proof for Laplacian centrality, the patch against upstream NetworkX, its independent oracle and measured performance. [Application and benchmark](../applications/networkx_laplacian/README.md) |
| Kaggle competitions | Work on Google Quantum AI circuit compilation or Santa's arithmetic programs, starting from the host's verifier and scoring rule. [Competition setup](../competitions/README.md) · [Google Quantum AI](../competitions/google-verifiable-quantum-circuit-compilation/README.md) · [Santa 2026](../competitions/santa-2026/README.md) |

The default branch contains the integrated workbench. The conditional boundary and all-prime measurement chapters are maintained together on `research/conditional-boundary`. The roadmap explains how their proofs connect to the other research and applications. [Roadmap](../GOAL.md) · [Current handoff](../autonomy/STATE.md) · [Build and verify](../WORKBENCH.md)

```sh
git clone https://github.com/AcidicSwords/structural-mathematics.git
cd structural-mathematics
```

The original release's 166 manifest-covered files, including the root README, remain available in their original form. The maintained workbench and its application records document later results. [Original handoff](https://github.com/AcidicSwords/structural-mathematics/tree/handoff-2026-11-30) · [Proof history and corrections](../docs/PROOF_HISTORY.md)
