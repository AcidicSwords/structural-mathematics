# Handoff to the competition and formalization agents

## Goal and shared location

The user sets **matching the current top leaderboard as the minimum competitive
target**. The work below supplies tested representations, code and evidence for
that goal. It has not established a top-matching submission.

Integrate under:

```
competitions/google-verifiable-quantum-circuit-compilation/contextual_compilation/
```

The integration branch starts from current `main` commit
`4fc9167235efad4d546bbb9bc21efe4e17cbfa90`, not the older NetworkX topic branch.
The repository handoff says the host's 34-file inventory, sample submission and
all three verifiers are already downloaded in the other agent's Windows
workspace. These files are in ignored `data/`, so they are not carried by Git and
were not available in this Linux checkout. Use them in place; do not overwrite
or recommit them. The host Kickmix binary needs a compatible Linux runtime.

The core mathematical files are identical between the inspected
`9f707f42fb523d8d30a129b2862f31a52e506eb4` snapshot and this integration base.
The current-main release check passed all 166 bound files and its non-Lean
preflight passed. No formal theorem file or central proof ledger was modified.

## 1. Establish the actual score target before optimizing

Use the existing authenticated environment to record the current public leader,
the current team submission, and each component cost. The public leaderboard
page returned no readable rows in this session. A participant's public v16
portfolio reports 28.20034 and rank 290 at the time of its report; it is useful
as a concrete reference and is **not** the present target.

The official CLI supports:

```sh
kaggle competitions leaderboard google-verifiable-quantum-circuit-compilation --show --public --csv
```

Keep the snapshot and official local receipts under ignored `runs/`, with time,
artifact digest, verifier digest, salts, shot counts, failure bound and all three
costs. Do not silently promote a notebook title or an author's local score to a
fresh official leaderboard result. The CLI reference is
https://github.com/Kaggle/kaggle-cli/blob/main/docs/competitions.md.

For score `S = (product_b C_ref,b/C_b)^(1/3)` and target `S*`, the required
product-cost reduction is `(S*/S)^3`. With two components fixed, the remaining
component must improve by that entire factor. This converts the target score
into an explicit resource requirement and prevents spending weeks on a small
local saving that cannot close the actual gap.

## 2. Runnable code and verified starting artifact

The strongest circuit actually checked in this work is the public 44-qubit
inverse-square-root member, retained with Apache-2.0 provenance:

```
invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb
SHA256 d0227f3c548ae7f1a409159a143cf4a401de56a2414a5230a3efc4b38e0a8160
```

It has 1,549 static Toffoli-like gates, 33 non-Clifford rotations and measured
mean executed Toffoli-like count 1,451.435493826 on one fresh trajectory for
each actual input. Mean executed counts are estimates of its conditional cost,
not a substitute for the official rotation synthesis and score calculation.
The exact member hash differs from short identifiers in release prose; our
certificates bind the actual member bytes.

With the pinned `invsqrt/requirements.txt`, run from this directory:

```sh
python certify_invsqrt.py invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb --output invsqrt/evidence/replayed_composite_certificate.json
python benchmark_verification.py invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb --output invsqrt/evidence/replayed_verification_benchmark.json
```

The composite certificate covers all 3,133,452 inputs and every one of the
`2^1266` padded raw measurement assignments. The record check takes roughly
2.3 seconds; exact phase accuracy is a separate pass, now also implemented
bit-parallel. Read the final benchmark receipt for complete measured time.
There is no extrapolated `2^1266` speedup claim and no omitted phase check.

The record engine supports adaptive Boolean feedback and record-dependent
quarter-half-turn phases. A fine-angle gate is allowed only when its activation
is proved record independent. It refuses unknown instructions, dirty reset,
unrestored input, dirty scratch, remaining outcome-dependent phase and
resource-cap overflow. It does not support arbitrary input classical masks,
arbitrary Hadamards, arbitrary measurement channels or general DQI circuits.

The parser binary's digest is part of each report. Replacing pip Kickmix 1.0.0
with the downloaded organizer binary requires a fresh run and a fresh receipt.
Use the official verifier for official scoring and submission admission.

## 3. What the mathematical bridge actually buys

**CO.01/CO.03: continuation-preserving representation.** The relevant boundary
is the whole quantum instrument: restored data, scratch, relative phase and
live classical outputs. An internal measurement transcript may be eliminated
after proving that each branch has the same logical action up to an
input-independent amplitude. See `math_bridge/RECORD_POLYNOMIAL_THEOREM.md`.

**Contextual degree: keep the true interaction algebra.** Quantum wires are
Boolean polynomials in raw outcomes with exact functions of input as
coefficients. Phases live in a different coefficient ring, `Z/8`; the integer
parity lift makes their interaction degree precise. This is a real change of
representation that the actual circuit supports, not an invocation of the
repo's valuation theorems on an unrelated complex amplitude.

**RC source binding: use discovered witnesses only through checked premises.**
The circuit bytes, complete input domain, parser, checker and boundary prefix
are pinned. A source edit invalidates a saved reachable-state witness unless a
separate equality certificate transports it. Local phase identities retain
entry-state assumptions and classical liveness.

**Reachability ideal: excluded states constrain legal representatives.** For
the actual boundary image `D`, optimize phase polynomials modulo `I(D)`, the
polynomials vanishing on `D`. New nonlinear live features change this quotient
representation. Creating and cleaning those features must be priced. Separate
wire ranges or randomly observed boundary states are insufficient certificates.

**Field duality for DQI.** A basis map `M` changes the phase mask by `M^(-T)`.
Masks modulo the syndrome row space differ only by a known Pauli phase. These
give exact interoperability and a lawful mask-space quotient, while retaining
runtime mask dependence. See `dqi/RESEARCH.md` and `verify_dqi_bridges.py`.

## 4. Experiments already exhausted at their stated scope

Do not rerun these as if they were unexplored:

| Family | Actual test | Consequence |
| --- | --- | --- |
| Lower-degree fixed-point invsqrt | Centered Chebyshev quadratic, whole domain | Improves our old baseline by 12.86% in Q*T; 151Q is far behind the public 44Q circuit |
| Local free quadratic phase | 26 certified actual prefix boundaries | No cheaper representative in the tested local families |
| Quadratic phase using all live wires | First one-AND and four-AND cuts, all 44 probes | Exact inconsistent GF(2) systems with retained actual-row XOR witnesses |
| Two coordinate CCZs plus arbitrary quadratics | Four-AND cut, 2,048 distinct actual rows | No representative in this precise feature family |
| Arbitrary affine-parity CCZs on the original local cube | Full eleven-bit local cube of four-AND block | Phase degree six rules out sums of degree-three affine products locally |
| Merging invsqrt outputs through a smaller phase-only label | Exact actual input tolerance intervals | Every interval is disjoint, so that label alone must distinguish all inputs |
| Binary-BCH syndrome squaring for DQI | Arbitrary field-symbol errors | Exact one-symbol counterexample; cannot halve syndromes by that shortcut |
| Direct quantum polynomial remainder for phase-only DQI | Actual 4095/70/35 parameters | Correct identity, but naive long division loses on operation count |

The degree-six obstruction is local. The other live wires can contain nonlinear
functions of the eleven local variables, so it does not rule out every larger
representation. The bounded searches do not establish a global circuit optimum.

## 5. Highest-value next compiler experiment

Start from the strongest current actual submission, using its official costs.
The public 44Q architecture already computes an integer square root, keeps a
small root residual, performs narrow non-restoring division and applies a
cyclic phase word. Repeating generic Taylor approximations discards that
advantage.

The next concrete experiment is **joint arithmetic truncation and phase
resynthesis**:

1. Pin and profile the current generator's forward and inverse division stages.
   Historical counts in another fork are not measurements of this artifact.
2. Cut one or two late quotient steps or reduce a live residual width. Export
   the resulting actual phase features and complete reachable boundary image.
3. Refit phase angles against the exact accepted interval for every input,
   including rounding, modular wrap and the remaining synthesis budget.
4. Verify restoration and every measurement outcome on the candidate bytes.
   A changed arithmetic skeleton may break the sparsity assumptions; refusal is
   a signal to enlarge the supported proof representation, not to sample away
   the missing obligation.
5. Run the official verifier with the same settings as the current baseline.
   Record complete `Q*C`, not just the gate count of the shortened block.

The potential interaction is specific: a truncation that fails by itself may
be absorbed by a new phase fit using the altered features; a phase refit that
has no gain on the old skeleton may become useful after truncation. A positive
result requires the combined candidate to pass the exact bound and lower the
complete cost. We have not yet demonstrated that combined gain.

For DQI, pursue the final character through the recurrence / evaluator rather
than require all decoded magnitudes. The root-scan-free identity is

\[
\sum_j\kappa_j e_j=\sum_{k=0}^{w-1}(q\bmod\rho)_k S_k,
\qquad a_jq(a_j)=\kappa_j.
\]

The unresolved step is an inexpensive reversible implementation of that final
pairing when the modulus `rho` is quantum data. Treating `rho` as a fixed
classical operator would invalidate the problem. A transposed / batched
algorithm must beat the current root scan after workspace and cleanup are
included. Existing phase-only Forney recovery and mask quotients are prior art.

For chemistry, joint factorization, gauge, precision and full block-encoding
cost remain the useful space. Exact orthogonal copy gauges and rank-aware
angle loaders already exist publicly. Use them as a starting point; a new
contribution needs lower complete `lambda_eff*T*Q` on the host tensors, with the
fixed symmetry shift and coefficient tolerances preserved.

## 6. Formalization tasks that do not duplicate current work

The existing competition roadmap already assigns syndrome uniqueness for
weight <=35. Our exact DQI Vandermonde argument and field conventions support
that proof; do not start a competing version with a different syndrome index.

Suggested new application contract, not a registered proved theorem:
`APP.QUANTUM.RECORD.01`. Prove (a) Boolean sparse-record execution correctness,
(b) the ring-8 XOR lift, (c) uniqueness of multilinear functions over any
coefficient ring, (d) conditional-HMR dummy-record padding, and (e) composition
of record independence with one complete exact phase check. Then relate the
actual parser and serialized gate semantics to those mathematical transitions.
The precise obligations are in `math_bridge/CORE_AUDIT.md`.

No source-level test suite replaces parser refinement, no Python PASS is a
Lean kernel replay, and no file hash proves its contents correct. Once the
formalization agent supplies those proofs, add the application to the active
catalog using the repo's established source/dependency procedures.

## 7. Integration boundaries

The branch adds this directory and links it from the event guide and shared
handoff. It does not modify the original math archives, central theorem status,
official host data, another agent's candidate, or account configuration.
Raw extended probe bit planes can be regenerated; small exact witnesses and
their source bindings are retained. All public third-party artifacts retain
licenses and author provenance. No submission was uploaded by this work.
