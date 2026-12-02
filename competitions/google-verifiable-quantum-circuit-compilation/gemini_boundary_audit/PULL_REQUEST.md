## Why

The latest Gemini report contains useful algebraic reductions, but its claimed ten-bit lower limit for a quadratic inverse-square-root correction constrains one Taylor representation. Its gate projections also mix new identities with existing public arithmetic and incomplete reversible schedules. The recurring dimensions need a source-bound algebraic interpretation.

## Changes

- Prove an alternative eight-bit floor-root quadratic approximation by folding cubic and quartic contributions into three global coefficients. Earlier centered-root work in this repository already established eight-bit quadratic feasibility; this is not its first demonstration. Independently certify three complete integer phase maps over all 3,133,452 legal inputs, including a nine-bit map with 32 fine binary phase positions and substantial residual margin.
- Independently establish the characteristic-two half-degree Forney inverse. For degree 35, the Bézout problem uses degree-at-most-17 inputs and the derivative inverse has degree at most 33. Retain all weights, zero/singular cases and exact polynomial certificates.
- Construct the exact 35-point Fourier frame over GF(4096), using the 5-by-7 factorization. Emit 25,487 CNOTs on 420 existing qubits without helpers; verify the file independently and in native Kickmix. Preserve the locator-dependent rank-one feedback and a physical counterexample to deleting it.
- Audit the Gemini claims against pinned prior work and record the precise observation, baseline and quantifier corrections. Update the branch handoff, including the resolved publication status of the trajectory predecessor.

## Verification and scope

The original 166 manifest payloads and core preflight passed. No core proof or input changed. The new work includes exact rational approximation certificates, independent arbitrary-precision all-input phase checks, 105 RS cases and 1,890 recovered symbols, 510 small polynomial cases, all 420 binary basis and inverse-frame checks, native Kickmix replay, and an independent affine-bilinear feedback check.

The new constructions are unpriced as complete circuits. The number 33.62268064917154 belongs to the unchanged older v6 portfolio, not to an evaluation of these constructions. This PR does not supply a cheaper complete inverse/DQI circuit, a new Lean theorem or an official Kaggle score. Smaller root width and fewer phase positions do not alone determine total cost: coefficient arithmetic, reversible scheduling, cleanup and synthesis margin remain priced obligations.

A follow-up scoring audit traces that distinction and includes fresh native cost-sensitivity checks: a cancelling pair of CCX gates adds exactly 72 to the reduced-input inverse diagnostic cost, while a cancelling pair of CNOTs adds zero. A separate fresh full-budget inverse replay checks the retained baseline. The generic portfolio scorer accepts changed candidates; baseline reproduction tools intentionally require old hashes and costs.

## Base

Stacked on `research/quantum-trajectory-compilation` at `ff83cf0a3be56ad19e4509af54c11e220070e7b2`. No merge or competition submission is part of this change.
