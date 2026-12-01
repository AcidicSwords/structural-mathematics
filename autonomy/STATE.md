# Shared mathematical proof handoff

Start from the [verified commit 0e2e20a4368f](https://github.com/AcidicSwords/structural-mathematics/commit/0e2e20a4368f0b7ba2d14c19cce8e9896615bed3) on `research/operator-observation`. Its full regression gate audited 906 named declarations and replayed 4,768 project declarations with the Lean kernel. The ledger records principal results for 38 of 95 indexed source records. The mathematical index gives the scope and open claims for each record. [Mathematical index](../docs/CONTRACTS.md) · [Reviewed statements](../docs/proof_reviews.json) · [Kernel transcript](../verification/axioms-and-kernel.log) · [Verified branch](https://github.com/AcidicSwords/structural-mathematics/tree/research/operator-observation)

## Two independent proofs to take next

**SC.06 · Simultaneous integral envelope.** For rational matrix letters prove equivalence of a common denominator for all word entries, boundedness at each prime, stabilization of the integer row lattice at d−1 and existence of a full invariant rational lattice. The first new implication is local to global. Express an actual word row in a basis of the short integer lattice, prove its coefficients are integral at every prime, and recover integer coordinates. Then identify the least denominator with the lcm of entries of words shorter than d. Include dimension zero, the empty alphabet, the shear with entry 1/p, and the unbounded scalar I/p. [SC.06, lines 97–107](../research/spectral_certificates/math/THEORY.md?plain=1#L97-L107) · [Bounded lattice](../formal/SpectralCertificates/BoundedOrbitLattice.lean)

**SC.07 · Observable rate and sharp scalar intercept.** Begin with a rational minimal reachable and observable realization of positive dimension r. Choose bases of actual prefix rows and suffix columns of length at most r−1. Use their products with an arbitrary matrix word to transfer uniform bounds from scalar observations to all matrix entries. At an admitted rational weight, prove the least scalar intercept is attained by an actual word of length at most r−1. Treat the identically zero series separately and account for inaccessible or invisible states in a nonminimal input. [SC.07, lines 108–117](../research/spectral_certificates/math/THEORY.md?plain=1#L108-L117) · [Minimal realization](../formal/SpectralCertificates/HankelRealization.lean) · [Matrix intercept](../formal/SpectralCertificates/CriticalRate.lean)

These records share established prerequisites and can be developed in separate worktrees. Check existing topic branches or pull requests before taking one. The mathematical work on either record can begin from the verified branch above.

## Latest proof and its limits

**SC.05 · One integer chart for every prime.** Clear each rational letter with its own positive denominator. For every exact letter count and exterior degree the chart records the gcd of the actual integer word traces. The same integer data decide all real queries at every prime. Modular descent on integral spanning rows returns an actual word of the given count and its original rational coefficient attains the predicted order. The trace values 6 and 10 show why this argument needs valuation attainment. No word realizes their gcd 2. [Denominator clearing](../formal/SpectralCertificates/ClearedWords.lean) · [Count layers and counterexample](../formal/SpectralCertificates/GradedLayers.lean) · [Source-bound chart and descent](../formal/SpectralCertificates/PrimeChart.lean)

The positive exceptional lcm gives a common homogeneous region away from its prime divisors. Above dimension d the ordinary-trace contents alone suffice. For scalar identity and zero letters only the identity weight is bounded. The number of positive count vectors through H is exactly `(H+s).choose s − 1`. The bit cost and correctness of the particular Python HNF routine remain open. [SC.05, lines 76–95](../research/spectral_certificates/math/THEORY.md?plain=1#L76-L95)

SC.05 is included in the reviewed commit above. All 32 of its named statements passed the standard-axiom audit and the full workbench. The three source modules on this branch are byte-for-byte the integrated mathematical sources. The historical Python tests separately passed 32 gcd comparisons and 128 prime/chart comparisons. [Finite reference results](../research/spectral_certificates/evidence/results.json)

The three SC.05 targets also rebuilt from a [fresh public checkout](https://github.com/AcidicSwords/structural-mathematics/commit/70103f3b3bef3e47b51db64c40b8ffc5dd718f63) using the pinned third-party packages and a new project build directory.

## Starting and returning work

~~~sh
git clone --branch research/operator-observation https://github.com/AcidicSwords/structural-mathematics.git
cd structural-mathematics
git worktree add -b research/sc06-integral-envelope ../structural-sc06 HEAD
git worktree add -b research/sc07-observable-intercept ../structural-sc07 HEAD
~~~

These commands start the two topic worktrees at the same verified commit. If a topic has already been published, check out its existing branch. Set up the pinned dependencies in each worktree as described in the workbench. On Windows activate `.\.venv\Scripts\Activate.ps1`. On POSIX run `. .venv/bin/activate`. Use `python -X utf8 tools/proof_index.py --show SC.06` or `SC.07` for the exact source. The completed compiler queue and the ongoing source-record formalization are tracked separately. [Workbench and pinned setup](../WORKBENCH.md) · [Source coverage](../docs/CONTRACTS.md)

From `formal/`, run `lake build SpectralCertificates.PrimeChart SpectralCertificates.GradedLayers SpectralCertificates.ClearedWords` to check this proof. When a source record reaches its agreed scope, audit its actual statements and axioms and run `python tools/check_workbench.py --regressions --log-dir check-logs` from the root before recording a release. Preserve the original 166 manifest files and the pinned versions.

To hand work back to Codex, Claude or Gemini, push the topic branch and leave the base SHA, resulting commit or pull request, exact theorem (including hypotheses), successful checks and first open proof obligation here. Link an exact counterexample if it changes a claim. Include the handoff in the topic branch or its pull request so that concurrent changes stay independent. The integration commit updates the shared declaration ledger against the combined Lean sources.
