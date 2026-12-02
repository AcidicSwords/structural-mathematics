# Translating the Gemini proposal into checked compilation work

This package evaluates the user's supplied proposal against the actual public
competition artifacts already pinned in `../structure_transport/`. It retains
useful algebra, repairs false implications, and turns three optimization ideas
into source-specific executable checks. It contains **no improved accepted
submission or new leaderboard score**. The previous chemistry CNOT reduction
and inverse cleanup remain separate, unchanged results.

The supplied text's SHA-256 is
`bcf2adee1cf8f707ad0539d0b668f9e5edbf7f60ca59fabdedea06a9069d045f`.
It supplied neither the reported simulations nor their data. We do not treat
its tables, “optimal” labels, SO(6) example or forward arithmetic counts as
verified resource improvements. The original private text is not redistributed
here; the audited claims and corrections are documented below.

## Results on actual inputs and circuits

| Experiment | Executed result | What it establishes |
| --- | --- | --- |
| Current 36-qubit inverse phase language | Exact obstruction for all 33 arbitrary-rotation sites; 30 pair witnesses and three 26-input relations | Removing a site or replacing it by a Clifford/T angle cannot be repaired by changing only the remaining angles; the reversible computation and other phase gates are fixed |
| Proposed field tower and double-trace formula | Every one of 16,777,216 field products and 16,777,216 quotient-trace pairs passes independent arithmetic | The algebra is valid, including the explicitly extended zero-denominator convention |
| Existing 34-Toffoli DQI inverse-character kernel | Each of 34 individual gate deletions fails, even after allowing all forward-time Z/CZ observations | Exact separating witnesses exclude this restricted reuse of the existing nonlinear program |
| Actual chemistry copy gauge | All 9,315 column pairs, covering 781,240 exact sign intervals | Every single two-column rotation improves Lambda by at most 2^-40 at this source; no global-gauge optimum claim |
| Actual chemistry tensor representation | All 414 squares reconstructed using decoded seven-bit words; independent contractions agree to 4.996e-16 | The correct Gram coordinates and a reusable exact covariance perturbation checker are implemented |
| Public loader-planner compatibility | All 15 current loaders refuse the simpler recovery model; seven-bit canonicalization changes 760/1,219 projectors | Its generic emission contract cannot yet be substituted for the actual chained-word interface |

The inverse result is exact over every reassignment of the retained real angles,
not a failure of a local optimizer. The DQI deletion result is exact over its
specified GF(2) observation span. The gauge result covers a real continuum with
integer quadratic inequalities, not an angle grid. These distinct scopes are
kept in the receipts. None proves a globally minimum circuit.

## What to keep, correct and discard

### Inverse square root

Keep additive phase evaluation and verifier-aware coefficient calibration. The
identity `exp(2*pi*i*(a+b)) = exp(2*pi*i*a) exp(2*pi*i*b)` can remove an otherwise
unnecessary accumulated output. A competitive implementation must also price
normalization, variable scaling, signed arithmetic, rotations and cleanup.
The current baseline has 36 qubits; the proposal's 41–44 qubits and projected
Toffoli counts do not establish an improvement against it.

Correct the proposed quadratic truncation compensation. If the exact offset is
`s=z+mu+eta` and only the quadratic operand is truncated to `z`, the centered
approximation uses

\[
 \widetilde c_0=c_0-c_2\mu^2,\qquad
 \widetilde c_1=c_1+2c_2\mu,
\]

not a positive intercept correction. Its exact error is
`-c2*(2*z*eta+eta^2)`. This repairs the identity; it does not establish a new
approximation or circuit gain. Also, the midpoint of the smallest and largest residual
solves an absolute-error problem. The actual relative-error contract requires
weighted interval feasibility. A claimed lost-bit lower bound must apply to
the complete downstream representation, not just one operand.

We extracted the 33 phase observations from the real binary over all 3,133,452
legal inputs. Numerical refitting found no useful gain; exact certificates then
established the stronger restricted obstruction in `invsqrt/`, using only 133
distinct actual inputs for compact replay. The claim audit also checks 518,150
actual adjacent-input collisions for the proposed complete bit-loss encoding.
An independent scalar gate interpreter replays all 133 witness inputs and
checks both the whole-turn and eighth-turn exclusions, importing neither
the obstruction checker nor its frozen evaluator.
Read its README
for the precise fixed-language and measurement-branch scope.

### DQI

Keep the field tower and trace collapse. They correctly reduce the required
quotient character to a trace over GF(8). The final sign is three CZ gates and
zero Toffolis while its operands are live; it need not be materialized as a bit.

Discard the claimed competitive multipliers and decoder speedup. The inspected
public arithmetic already has 15-AND GF(64) and 42-AND GF(4096) multiplication,
compared with the proposal's 18 and 54. Initialized outputs, arbitrary-target
XOR oracles and phase-only outputs have different interfaces. The exact
retained 34-Toffoli component has a classical character, whereas a quotient
with a quantum numerator is a stronger task. These counts cannot be mixed.

An abstract locator/evaluator encoding does not supply an 840-qubit algorithm
or its cleanup schedule. Measuring arbitrary garbage does not make cleanup
free: its record-dependent phase must be expressed using values still live.
The existing DAG now also has an exact one-gate-deletion screen. The remaining
useful direction is to change nonlinear expressions jointly with their phase
consumer, with a complete reversible implementation and interface-matched cost.

### Chemistry

Keep global tensor compensation as a search problem, with the actual host's
two Frobenius errors, normalization and SOS gap. Discard the guarantees of
automatic precision recovery and sparsity. A positive trace deficit does not
give a positive-semidefinite ordering; NNLS does not guarantee deleted columns.
At the actual dimensions, the cited conical Caratheodory bound permits all 414
squares to remain. The claimed SO(6) result does not validate this FeMoCo file.

The correct square-weight problem has kernel

\[
 K_{ij}=(x_i^T x_j)^2,
 \qquad\epsilon_2^2=\|V_{\rm ref}\|_F^2-2b^T\alpha+\alpha^T K\alpha.
\]

The current 414-by-414 kernel takes 1.37 MB, whereas the proposed explicit
fourth-order design would take 14.18 GB. This reformulation is already in the
host paper's equation 80; it is not a new speedup over the host verifier. Raw
target integrals are absent here, so no fabricated self-fitting target is used.

We tested the lawful orthogonal copy gauge on the actual data. The exact
certificate covers every single pair rotation at the source and shows less
than 9.1e-13 of possible normalization reduction. Multi-column changes,
sequences through other points, weight refits and new angle words remain open.
The new dyadic covariance checker can validate such candidates' coefficient
effects without trusting a floating declaration of orthogonality.

## The repo principle that is doing work

[REPRESENTATION_CONTRACT.md](REPRESENTATION_CONTRACT.md) states the relevant
conditions. A compressed representation is sufficient only if all inputs it
identifies have compatible accepted observations, with permitted future uses
retained. Linear relations among phase features give exact impossibility
witnesses. Invariant coefficient covariances give exact lawful transformations.
The tests are on the actual input domains, rather than generated performance
examples.

The new results tell the next search what must change. More angle calibration
in the same inverse feature language cannot remove a rotation. Deleting one
AND from the old DQI DAG cannot be repaired using the tested free sign phases.
A single chemistry copy rotation has no meaningful remaining gain. The actual
chained loader context is richer than the generic planner accepts. The next
candidate should change those representations while retaining their complete
consumer and cleanup contracts.

## Reproduce

Use the same Linux Python environment as `../structure_transport/` (Kickmix 1.0.0
and NumPy 2.5.5 in the recorded run). The optional inverse LP discovery has
additional dependencies listed in its own README; the exact inverse witness
checker does not need SciPy. Run output-producing replays into a new temporary
directory if preserving the frozen report hashes.

```sh
python verify_package.py
python invsqrt/certify_rotation_obstructions.py --output /tmp/inverse_obstructions.json
python invsqrt/independent_rotation_audit.py --output /tmp/inverse_independent_audit.json
python dqi/audit_tower.py --output /tmp/tower_audit.json
python dqi/scan_nonlinear_deletion.py --output /tmp/dqi_deletions.json
python gauge/certify_pair_gauge.py --output /tmp/gauge_certificate.json
python gauge/audit_pair_certificate.py --output /tmp/gauge_independent_audit.json
python chemistry/audit_real_factorization.py --output /tmp/chemistry_audit.json
```

The optional reviewed public-planner screen is:

```sh
python chemistry/audit_loader_context.py \
  --upstream /absolute/path/to/vqcc-tools \
  --output /tmp/loader_context.json
```

It pins commit `cd4b30f6806b13096ab0d30946f38c8c9548dfa7` and imported module
hashes, uses the real seven-bit convention, and performs read-only analysis.
The upstream source is Apache-2.0 and is not vendored into this package.

## Handoff and limits

Start with [HANDOFF.md](HANDOFF.md) for the continuing-agent entry points and
the first experiment outside each proved obstruction. The manifest binds the
new code and evidence; the older packages and all original releases remain
unchanged. New Lean formalization, full organizer verification of a new
candidate, and a better Kaggle score remain separate uncompleted milestones.

Primary references are linked in the component READMEs. The useful ingredients
have established prior art: temporary-AND uncomputation, composite-field
inversion, tensor decomposition over GF(2), DFTHC Gram contractions and
orthogonal coefficient-gauge optimization. The package's contribution is their
correct translation to the current source artifacts, the executable checks and
the new source-specific certificates.
