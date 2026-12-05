# What was actually scored

**Historical PR #8 audit.** The December 4 full-merit replay subsequently established 33.62365268872931 on a different ZIP. The unpriced constructions below do not inherit either score. See the [active guide](../README.md) and [full-merit receipt](../leaderboard_run/evidence/full_merit_replay.json).

The boundary-representation work in PR #8 has **not been priced as a complete
competition submission**. The repeated number `33.62268064917154` belongs to
the older v6 portfolio. None of the 22 changed files in its initial commit
`0aeb092` changes a scored submission member or connects the new constructions
to the generic portfolio scorer.

Calling this an "unchanged score" alongside the new constructions is
misleading: it suggests that they were evaluated and returned the old number.
Their correct status is **UNPRICED AS COMPLETE CIRCUITS**. The older score is a
baseline, not a measurement of the new mathematics.

## Exact source of the repeated number

The retained receipt is
[`priced_portfolio_v6.json`](../leaderboard_run/evidence/priced_portfolio_v6.json).
It binds a submission ZIP with SHA-256
`7a49accf40c8a8ffda4c5f36ae6a987edda360b4f06589e5d68d1757ea12c69d`.
The still-available archive was hashed again in this audit and matches.

| Component | Recorded artifact binding | Retained cost |
| --- | --- | ---: |
| Inverse square root | `invsqrt.kmb`, SHA-256 `19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1` | 60,127.75587098981 |
| DQI | `dqi.kmb`, SHA-256 `aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d` | 305,022,355,018.39233 |
| Chemistry | Host submission SHA-256 `8aef8a30f9c39f39b7de4907aababe1a58fad8bb7deac3abc3f515199eaa0635` | 244,313,545.68935582 |

The geometric mean of the three reference-cost / candidate-cost ratios is
`33.62268064917154`. This is a local organizer-metric reconstruction, not a
new official leaderboard result. The historical full component replays are
bound in the [observer reconstruction](../observer_compilation/portfolio/reconstruction.json).

## The tools have different jobs

| Tool | Actual contract |
| --- | --- |
| `leaderboard_run/rebuild_v6.py` | Reproduce the old artifact; reject changed member hashes. |
| `observer_compilation/portfolio/reconstruct.py` | Reconstruct the old portfolio from its bound component receipts; reject materially changed component costs. |
| `leaderboard_run/replay_portfolio.py` | Accept a supplied candidate ZIP, execute the organizer metric, and compute its component costs and aggregate. |

The first two are reproduction gates. They cannot establish a new optimization
result. The third is a generic scorer; it does not hardcode the old score.
The new smaller-root, Forney, and feedback representations never reached it
as a complete replacement portfolio.

## Fresh native checks in this audit

[`replay_cost_controls.py`](replay_cost_controls.py) calls the unchanged
organizer inverse verifier and native Kickmix runtime on three circuits.
It retains the 22-bit interface and runs every input from 1 through 4,096,
with 64 shots per input: 262,144 native shots for each case. The circuits use
the same explicit seed, derived from the original circuit hash and salt, to
isolate gate pricing from hash-dependent changes in measurement records.

| Circuit | Measured component cost in this diagnostic | Difference |
| --- | ---: | ---: |
| Original inverse | 60,127.93305056932 | 0 |
| Same inverse preceded by two identical CCX gates | 60,199.93305056932 | **+72** |
| Same inverse preceded by two identical CNOT gates | 60,127.93305056932 | **0** |

Each cancelling pair is the identity on every state. Native phase, input
restoration, and scratch checks passed for all three cases. The extra two
CCX gates raise the mean Toffoli count by exactly two at 36 qubits; the host
computes `Q * C`, so the cost rises by 72. CNOTs are outside this charged-gate
proxy. The parser retains both pairs, as checked by the operation counts.

These numbers are deliberately labeled a reduced-input sensitivity diagnostic;
they are not complete competition costs. The [receipt](cost_controls.json)
contains the circuit hashes, source hashes, seed policy, raw host outputs,
and exact deltas.

A separate [fresh full-budget inverse replay](fresh_inverse_baseline.json)
executes the original circuit on all 3,133,452 legal inputs, 64 shots each,
through the unchanged organizer verifier. It completed in 211.44 seconds,
passed all 200,540,928 shots, and returned cost **60,127.75587098981** with
all raw result fields equal to the retained baseline. DQI and chemistry were not rerun in
this audit; their numbers above remain historical measurements. The scope of
each run is explicit rather than silently replacing the whole portfolio with
a partial replay.

## Status of the actual candidates

| Construction | What was executed or certified | Complete-circuit pricing status |
| --- | --- | --- |
| Retained v6 | Historical native component replays; fresh full inverse replay in this audit | Existing local portfolio, `33.62268` |
| Earlier complete centered-root quotient circuit | Native organizer verification of all 200,540,928 scheduled inverse shots | 95 qubits; cost 279,961.9548656177, substantially worse than the retained inverse |
| Prior 24 inverse trajectory replacements | Emitted complete circuit; exact full-domain and symbolic-record certificate | Exact expected charged gates unchanged; 36 qubits |
| Prior cubic inverse repair | Emitted complete circuit; same exact checker | Two extra expected Toffolis; still 36 qubits |
| Prior shared four-carry frame | Emitted complete circuit; same exact checker | Four extra expected Toffolis; still 36 qubits |
| Prior chemistry basis exchange | Changed loader family; recorded native verification of 78,016 shots | Same 405 qubits and 12,872 Toffolis; cost 244,313,545.68935588 |
| New 8/9-bit-root integer maps | Independent classical integer phase checks on every legal input | **UNPRICED**; no complete reversible arithmetic path |
| New half-degree Forney reference | Exact polynomial arithmetic and independent identities | **UNPRICED**; no complete reversible decoder |
| New 35-word Fourier frame | Emitted standalone CNOT circuit and native replay | Frame gate counts known; complete feedback/mask circuit **UNPRICED** |

The previous trajectory branch contains genuine circuit transformations. Its
24-region candidate has fewer static gates, but unchanged expected executed
charged gates and unchanged peak width. Its later cubic and shared-frame
candidates are exact expected-cost losses. Those are different outcomes from
the latest new maps, which have no complete circuit price at all.
The changed chemistry family also has a [native host receipt](../trajectory_compilation/chemistry/exchanged_official.json);
its tiny cost difference from the retained value is floating-point rounding,
not a gain. These historical runs were not repeated by the present audit.

## Correction to the novelty framing

The earlier [centered-root work](../inverse_research/README.md#in-place-normalized-root-and-signed-remainder)
already used an eight-bit floor root `q=floor(sqrt(n/64))`, centered divisor
`D=8q+4`, and a degree-two Chebyshev-corrected approximation. Its
[`check_quadratic`](../inverse_research/verify_centered_root.py) implementation
and [receipt](../inverse_research/centered_root_verification.json) check exact
squared inequalities on all 3,145,728 normalized mantissas. Its worst displayed
tolerance fraction is approximately 0.632076.

Thus the latest report overstated the general eight-bit-root/quadratic
feasibility result as newly established. The latest floor-root approximation
with three global coefficients, its uniform proof, and its specified integer
phase maps differ from that earlier centered, root-bin-dependent construction.
They are alternative certified constructions, not the repository's first
demonstration of eight-bit quadratic feasibility.

The earlier centered-root program also reached a complete native design,
using a different fixed-point correction that includes a small cubic term.
Its best recorded [95-qubit quotient circuit](../inverse_research/ring_dividend_official.json)
passed full verification but cost 279,961.9548656177, versus 60,127.75587098981
for the retained 36-qubit circuit. That is a measured whole-circuit loss. The
new scalar maps do not inherit that implementation or a new price merely
because they use a related root representation.

## The implementation gap

For the new inverse map, a classical function producing an accurate phase
integer does not supply its reversible realization. The still-missing path
must compute the root/residual coordinate, perform two residual divisions,
evaluate the rounded quadratic, perform the final phase division, expose the
phase bits, and restore the input and workspace with the correct phases.

Even reusing the existing divider is a substantive step: its destructive
recurrence assumes an odd divisor, whereas the new floor root can be even.
A valid divider or a proved change of divisor representation is required.
The correlated intermediate values may permit streaming and shared storage,
but that schedule has not been built. The next performance experiment is a
complete native lowering, not another scalar accuracy certificate.

Future reports must distinguish three states explicitly: (1) a freshly priced
candidate with its own artifact hash; (2) an exact resource calculation for a
complete candidate, with native pricing still pending; and (3) an unpriced
subconstruction. The last measured portfolio is reported separately.

## Reproduce

From the repository root, with Python 3.13 and the pinned organizer data:

```sh
/usr/bin/python3.13 competitions/google-verifiable-quantum-circuit-compilation/scoring_audit/replay_cost_controls.py \
  --data /path/to/official-data --circuit /path/to/retained/invsqrt.kmb

/usr/bin/python3.13 competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/inverse/replay_baseline.py \
  --host /path/to/official-data/verifiers/invsqrt/verify_submission_invsqrt.py \
  --runtime /path/to/official-data/kickmix \
  --circuit /path/to/retained/invsqrt.kmb --max-workers 6 \
  --output competitions/google-verifiable-quantum-circuit-compilation/scoring_audit/fresh_inverse_baseline.json
```

The full inverse replay is the expensive check. The controlled changes are
scorer diagnostics and are not proposed optimizations or submission artifacts.
