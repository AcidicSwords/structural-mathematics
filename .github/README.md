# Structural Mathematics

How much of a matrix system do we need to observe to know what it can do after every finite sequence of actions? This project formalizes questions like this in Lean 4. It brings together results on matrix products, arithmetic observations, reconstruction and implicit polynomial systems. The mathematical index pairs each written claim with its hypotheses, checked Lean declarations and open questions. Its totals come from the proof audit. [Read the mathematical index](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/docs/CONTRACTS.md)

## Two results you can follow

- **Future observations modulo eight.** In the four-coordinate example, two states agree on the protected output after every action word exactly when their $x$ and $4y$ coordinates agree modulo eight. This gives 16 observable classes among 4,096 states. Lean checks the matrices and witnesses read from the example. [Source, theorem and replay](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/docs/RESEARCH_CORPUS.md)
- **One spectral chart for every prime.** For a finite family of square rational matrices, a finite chart of integer trace gcds characterizes the admissible real weights at each prime. For each nonzero gcd and each prime, an actual word with the prescribed letter counts has an integer trace with the same valuation as that gcd. In one example the traces are exactly 6 and 10, so a word attains the required valuation even though no word has trace 2. [Definitions and formula](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/docs/DEFINITIONS.md#one-integer-chart-for-every-prime) · [Lean proof](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/formal/SpectralCertificates/PrimeChart.lean)

## Work with the repository

| To | Start here |
| --- | --- |
| Build the pinned workbench or reproduce the checks | [Setup and verification](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/WORKBENCH.md) |
| Run an observation or rectangular operator example | [Verified compiler](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/docs/COMPILER.md) |
| Inspect a definition, an exact theorem type or a corrected claim | [Definitions](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/docs/DEFINITIONS.md) · [Proof ledger](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/docs/workbench_ledger.json) · [Proof history](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/docs/PROOF_HISTORY.md) |
| Follow the path through the source families | [Formalization roadmap](https://github.com/AcidicSwords/structural-mathematics/blob/research/operator-observation/GOAL.md) |
| Continue a proof or hand it to another agent | [Shared handoff and open proofs](https://github.com/AcidicSwords/structural-mathematics/blob/research/proof-continuation/autonomy/STATE.md) |

The default branch, `main`, preserves an earlier workbench checkpoint. For the verified mathematical sources, clone the research branch. From an existing clone, use `git fetch origin` and `git switch research/operator-observation`.

```sh
git clone --branch research/operator-observation https://github.com/AcidicSwords/structural-mathematics.git
cd structural-mathematics
```

The root README, the README under `formal/`, and the individual research editions describe the original distribution as it was delivered. Its 166 manifest-covered files are preserved for comparison. [Original handoff](https://github.com/AcidicSwords/structural-mathematics/tree/handoff-2026-11-30)
