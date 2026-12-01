# Shared mathematical proof handoff

The reviewed base is [f207c44e8349](https://github.com/AcidicSwords/structural-mathematics/commit/f207c44e834910066ed83cb432cc9d48a1e1d95c) on `research/operator-observation`. The full regression gate audited 759 named declarations and replayed 4,263 project declarations with the Lean kernel. The ledger records principal results for 34 of 95 source records. Each record has its own hypotheses and remaining scope. [Mathematical index](../docs/CONTRACTS.md) · [Reviewed theorem statements](../docs/proof_reviews.json) · [Verified branch](https://github.com/AcidicSwords/structural-mathematics/tree/research/operator-observation)

## Work ready to continue

**SC.05 · One integer chart for every prime.** Three Lean modules are on this branch in their normal project paths. Clearing each rational letter by its own positive denominator gives an exact equality between each source characteristic coefficient and its cleared exterior trace. Integral matrix spans at each letter count satisfy the last-letter recursion. Their trace ideals can be read on any integral basis. Modular descent returns an actual word of exactly that count. At every prime the least valuation occurs on an actual trace, although the gcd itself can be absent. The once-each example has precisely the values 6 and 10 and gcd 2. The finite list of positive count vectors through horizon H has exactly `(H+s).choose s − 1` entries. [Denominator clearing](../formal/SpectralCertificates/ClearedWords.lean) · [Count layers and the counterexample](../formal/SpectralCertificates/GradedLayers.lean) · [Prime chart](../formal/SpectralCertificates/PrimeChart.lean) · [Source, lines 76–95](../research/spectral_certificates/math/THEORY.md?plain=1#L76-L95)

The theorem `PrimeChart.universal_chart` combines the same word, count and coefficient. For every prime and real weight vector, all-word admission is equivalent to the count-graded gcd inequalities in formula (4). Empty layers impose no constraint. The next SC.05 obligations are the exceptional-prime lcm for the generic region and the large-prime trace-only specialization. The runtime and bit cost of the particular HNF implementation have separate proof obligations.

All 25 named SC.05 statements above typechecked in the pinned environment and their axiom reports use only standard Lean axioms. SC.05 is a working proof here. Its statements have not been registered in the reviewed base or included in that base’s full regression gate.

**SC.06 · An independent proof.** For rational matrix letters prove the equivalence between one uniform word denominator, boundedness at every prime, stabilization of the integer row lattice at d−1, and existence of a full invariant rational lattice. Then identify the least denominator with the lcm of the actual entries on words shorter than d. Handle dimension zero and the empty alphabet. The shear with entry 1/p and the scalar I/p distinguish a bounded common denominator from unbounded growth. [Manuscript, lines 97–107](../research/spectral_certificates/math/THEORY.md?plain=1#L97-L107) · [Existing bounded-orbit theorem](../formal/SpectralCertificates/BoundedOrbitLattice.lean)

## Starting and returning work

One agent can take SC.05 from this branch. Another can take SC.06 directly from the reviewed branch. Use separate topic branches and worktrees so that independently checked work can be integrated in either order. The downstream SC.07 begins with actual reachable and observable word bases and the least scalar intercept. [SC.07 manuscript](../research/spectral_certificates/math/THEORY.md?plain=1#L108-L117)

~~~sh
git clone https://github.com/AcidicSwords/structural-mathematics.git
cd structural-mathematics
# Choose the line for the proof you are taking, in its own checkout.
git switch -c research/sc05-count-chart origin/research/proof-continuation
git switch -c research/sc06-integral-envelope origin/research/operator-observation
~~~

Use the pinned environment in the workbench. On Windows activate `.\.venv\Scripts\Activate.ps1`. On POSIX systems run `. .venv/bin/activate`. Read the source with `python -X utf8 tools/proof_index.py --show SC.05` or `SC.06`. The compiler task queue is complete. Open original mathematical records are listed in the mathematical index. [Setup and full verification](../WORKBENCH.md) · [Source coverage](../docs/CONTRACTS.md)

The following reviewed proof sources are awaiting their complete release gates. Restore them only in a working checkout of this continuation before building the SC.05 modules. The files in the reviewed branch take precedence once integrated.

- SC.02  [SpectralWords](continuation/SpectralCertificates/SpectralWords.lean) · [SpectralReduction](continuation/SpectralCertificates/SpectralReduction.lean) · [SpectralEndpoint](continuation/SpectralCertificates/SpectralEndpoint.lean) · [SpectralEnvelope](continuation/SpectralCertificates/SpectralEnvelope.lean)
- SC.03  [SupportingNormal](continuation/SpectralCertificates/SupportingNormal.lean) · [PrimitiveCounts](continuation/SpectralCertificates/PrimitiveCounts.lean) · [CriticalRecovery](continuation/SpectralCertificates/CriticalRecovery.lean)
- SC.04  [MatrixNewton](continuation/SpectralCertificates/MatrixNewton.lean) · [PrimeTraceBound](continuation/SpectralCertificates/PrimeTraceBound.lean) · [LargePrimeTrace](continuation/SpectralCertificates/LargePrimeTrace.lean) · [IntegralTrace](continuation/SpectralCertificates/IntegralTrace.lean) · [ExteriorObservation](continuation/SpectralCertificates/ExteriorObservation.lean) · [TraceSearch](continuation/SpectralCertificates/TraceSearch.lean)

~~~sh
python -X utf8 -c "import shutil; shutil.copytree('autonomy/continuation/SpectralCertificates', 'formal/SpectralCertificates', dirs_exist_ok=True)"
~~~

From `formal/`, run `lake build SpectralCertificates.PrimeChart SpectralCertificates.GradedLayers SpectralCertificates.ClearedWords` to check this proof. When a source record reaches its agreed scope, audit its actual statements and axioms and run `python tools/check_workbench.py --regressions --log-dir check-logs` from the root before recording a release. Preserve the original 166 manifest files and the pinned versions.

To hand work back to Codex, Claude or Gemini, push the topic branch and leave the base SHA, resulting commit or pull request, exact theorem (including hypotheses), successful checks and first open proof obligation here. Link an exact counterexample if it changes a claim. The integration commit updates the shared declaration ledger against the combined Lean sources.
