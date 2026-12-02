# Current portfolio audit and independently checked compiler result

## What is established

The supplied notebooks are wrappers around separately published circuit assets. Konrad also describes two original component changes—a classical DQI selector and a chemistry weight refit—but their generators are not embedded in the supplied notebook. Ozertuu's current wrapper copies cached assets, checks three hash prefixes, runs the chemistry verifier, and packages the result. Its inverse-square-root and DQI validation figures appear in prose, not in executable verifier calls or saved output from those verifiers.

The project subsequently optimized the actual current chemistry loader assets. Independent review found the commuting-XOR cancellation and affine-block resynthesis rules sound. On all 15 real loaders, the combined pass removes **117,341 of 515,158 CNOTs (22.7777%)**, while preserving 3,304 CCX, 32,292 CZ, and 1,543 HMR instructions. The independent public-Kickmix benchmark measured **1.2133× execution speed**, or **17.5802% less simulator execution time**, with correctness checks on 4,680,960 shot-passes. These are compiler and host-simulator gains. Priced resource counts are unchanged, so no systematic competition-score improvement is claimed; circuit-hash or salt changes can still alter sampled verifier results.

## Source binding and component evidence

| Attached notebook | SHA-256 |
|---|---|
| `google-quantum-ai-vqcc-33-40544-sota-apex.ipynb` | `86f899f7a50c7fd75c1a8743646918455df8a5cd19e5649bfa611320a8012a02` |
| `qcc-best-per-task-merge-lb-33-31051.ipynb` | `aa9eb2a3d0036ff5eae1c528caf0928053473ba0f2af54180aa8cc72275dd6ab` |

`component_ledger.json` contains all 18 full SHA-256 asset pins from Konrad's executable cell, per-cell evidence, exact saved output values, and the distinction between recorded results and narrative claims. `audit_notebook_portfolios.py` regenerates it using JSON parsing and `ast.literal_eval`; it never executes notebook cells.

| Component | Konrad's recorded run | Ozertuu's supplied notebook |
|---|---:|---:|
| Inverse square root | `c52e0b94…`; PASS; 60,566.49055755214; worst error/tolerance 0.9988234118645649 | Asserts `4c903fac`; prose cost 60,145.77; no inverse verifier call/output |
| DQI | `3fb3bafb…`; PASS; 306,423,123,329.58777; one value error | Asserts `3fb3bafb`; prose zero-error cost 305,022,958,244.03; no DQI verifier call/output |
| Chemistry | `a066c07f…`; PASS; 249,036,084.00849533 | Asserts `33cf4f88`; saved chemistry PASS; 249,035,835.81753036; Q=405; T=13,108; λ_eff=46.910535422252806 |

Konrad's notebook header claims a public score of 33.32790; the filename/URL still says 33.31051. Its saved default-salt run has geometric mean **33.277060411801685**, independently recomputed from the three recorded component costs and reference costs. A public-board figure and a default-salt figure are different evaluations.

Ozertuu's former 33.31441 URL redirects to public version **376993238**, titled 33.40544. Konrad's advertised public oEmbed identifies version **376402877** and the updated 33.32790 title. The ordinary page and advertised oEmbed responses were saved with hashes; no login or kernel API access was used for these two notebooks. The attached files supersede the incomplete HTML source retrieval.

There are two stale metadata issues in the Ozertuu notebook. Its DQI header and executable prefix check identify `3fb3bafb`, while its credits name the older `6f292c66`. Its inverse header combines Q=37 and T_eq=1,639.42 with cost 60,145.77, although that Q×T product is 60,658.54. These inconsistencies do not show that a circuit fails; they show why the artifact bytes and direct receipts must control the comparison.

### Where the portfolio improvement comes from

Holding DQI fixed, replacing the header inverse cost 60,566.56 with 60,145.77 and the chemistry cost 249,036,084.01 with the recorded 249,035,835.81753036 predicts

\[
33.32790\left(
\frac{60566.56}{60145.77}
\frac{249036084.01}{249035835.81753036}
\right)^{1/3}
=33.40545309.
\]

That agrees with the claimed 33.40544 to the precision expected from rounded inputs and evaluation draws. **99.9857% of this logarithmic component improvement comes from the inverse replacement**, with approximately 0.0143% from the chemistry refit. The current wrapper provides no evidence of a new DQI algorithm producing that portfolio jump.

Konrad's own claimed DQI improvement is much smaller and concrete: an additive-FFT residual calculation and six-anchor classical selector, saving 3.07 mean Toffolis relative to its earlier three-anchor artifact. Its chemistry improvement releases zero weights when the KKT conditions fail, saving a reported 94.10 cost units relative to `ebad3710`. These are reported component improvements whose code is in separate assets; they should be credited without treating the assembly cell as their generator.

## What the negative results actually rule out

The notebook contains substantial prior experiments. Its 6,187 unsuccessful single-gate edits, degree-three phase obstruction in 187 windows, fixed-strategy width bounds, local chemistry-tail certificates, and bounded fit failures are useful evidence. Their scopes matter:

- A cubic local correction on all eight local assignments cannot become a quadratic correction using only those same three values. This does not rule out observations from several times, changed arithmetic, or a different state encoding. Measurement-dependent coefficients must still be available when used.
- Affine rank 901, including a constant column, rules out reconstructing those sampled 900-bit states through a smaller affine representation. It is not a general quantum-memory lower bound, nor a prohibition on an injective affine projection with a nonlinear decoder.
- The chemistry λ_eff lower bound limits weight-only improvements at fixed gate and width resources. It does not bound improvements to the loader representation or factorization's resource cost.
- Failed multistart searches for smaller shapes or fewer rotation bits are best observed values, not global infeasibility certificates.
- Fixed-bank tail-cut certificates do not cover changing the feature bank, several tails jointly, or the nonlinear computation feeding those features.

## An exact DQI synthesis target, and a real obstruction

The public Apache-2.0 SomeJoint 897-qubit source contains `phase_inverse34`, an actual DQI component implementing a character of inversion in GF(2^12). We reproduced its 33-qubit, 34-Toffoli kernel for one character and checked all 4,096 field inputs against an independent polynomial-arithmetic implementation. The all-record checker additionally proves independence of all **2^21 padded raw measurement records** for this component. This is an older source-available decoder component, not a characterization of the separately compiled current 900-qubit artifact.

All 4,095 nonzero classical characters can be normalized to the same character by classically selected field scaling. The audit covers the corresponding 49,140 basis-pair checks. For the least-significant-bit functional ℓ and a scale s,

\[
m(y)=\ell(s^{-1}y)
\quad\Longrightarrow\quad
m(\operatorname{inv}_0(x))
=\ell(\operatorname{inv}_0(sx)).
\]

The quantum scaling and its inverse are linear maps, so this representation change costs CNOTs rather than Toffolis. It is not a Toffoli saving by itself; the public GF(2^6) component already uses this character-normalization idea.

We tested whether the 12-bit character could be expressed through free Z/CZ observations before all 34 existing nonlinear operations. Exact linear algebra over the complete 4,096-input truth table found **no representation before the 34th operation**, even when collecting quadratic observations from multiple earlier times. The first time-expanded span containing the target has rank 532. This closes a specific truncation/phase-relocation strategy on the existing computation. It does not prove that 34 Toffolis is optimal under a different nonlinear DAG, a caller-specific promise, or a different encoding. No new decoder-level saving is claimed.

`screen_dqi_inverse_phase.py`, `dqi_inverse_phase_screen.json`, and `dqi_inverse_phase34.kmx` preserve the exact component experiment and its source hashes. Source commit: `884620713e9a074503f90b4435500b4d941f7817` in `Acceleratorer/quantum-circuit-compilation-clean`; original attribution and licensing are retained locally in `DQI_COMPONENT_NOTICE` and `DQI_COMPONENT_LICENSE`. [REPRODUCE.md](REPRODUCE.md) describes replay without an external checkout.

## Independent review of the actual chemistry optimization

The cancellation pass uses operator identities: two identical unconditional XOR gates cancel if every intervening surviving instruction commutes. Two XOR gates commute when neither changes the other's controls. A diagonal phase commutes when the XOR target is absent from the phase support. HMR and reset commute on disjoint quantum support; this holds for every individual Kraus operator and therefore for inputs entangled with a reference. Condition-stack changes are barriers.

The affine pass represents an interval by its complete map \(x\mapsto Ax+b\), changes coordinates in the small set of modified rows, shares spectator parities while restoring borrowed pivots, then checks the entire affine map exactly. It does not assume that output words or spectator wires start at zero. The independent audit performed 1,469 operator/Kraus comparisons, 80 adaptive cancellation branches, seven forged-transcript refusals, 15,248 scalar affine point checks, and 28 additional adaptive affine operator/Kraus checks.

The runtime benchmark caught an important contract distinction during development: the actual chemistry loaders use incoming word bits as cached features. Loader k generally performs the promised **previous-word → current-word** transition; it is not an ordinary arbitrary-target XOR lookup table. On the true contexts, every tested address preserves the exact words, input selection, clean scratch and phase in both directions. Extra arbitrary-word tests compare the optimized circuit with the original circuit, without assigning either an unsupported table semantics.

Timing covers only `Simulator.do`, using three counterbalanced repetitions per loader. All source and candidate files are hash-bound and checked unchanged during the run. The observed 1.2133× speedup is specific to this host and installed Kickmix runtime; no hardware-runtime or leaderboard improvement follows from it.

[The chemistry audit](../chemistry/AUDIT.md) gives the exact rewrite conditions and reproduction commands. The packaged KMB candidates canonicalize to exactly the measured KMX programs; `benchmark_receipt_transfer.json` records that identity check while preserving the original timing receipt and its executed source snapshot.
