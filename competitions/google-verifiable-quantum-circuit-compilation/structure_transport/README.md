# Current-circuit optimization and structure transport

The target is a better accepted Google VQCC submission. This directory starts
from the two actual notebook exports supplied by the user and the public
circuit assets they identify. It contains working circuit changes, measured
results, exact checks and the failed searches that constrain the next step.

**Current result:** the real chemistry loaders use **22.7777% fewer CNOTs** and
show **1.2133x local simulator execution speed**. An exact inverse-square-root
cleanup removes **707 unreachable instructions**. The score-relevant resources
are unchanged; these results do not establish a higher Kaggle score or a match
to the leaderboard leader. No notebook title is treated as evidence of rank 1.

## Concrete outputs

| Result | Before | After | Evidence |
| --- | ---: | ---: | --- |
| Chemistry CNOTs across 15 actual loaders | 515,158 | 397,817 | `outputs/build_receipt.json` |
| Chemistry X gates | 1,323 | 1,052 | Same exact rewrite receipt |
| Chemistry Toffolis per pass | 3,304 | 3,304 | Same receipt; no priced-gate gain |
| Simulator execution time, sum of per-loader paired medians | 0.28319 s | 0.23341 s | `chemistry/chemistry_differential_benchmark.json` |
| Invsqrt canonical instructions | 35,503 | 34,796 | `outputs/invsqrt_dead_guard_cleanup.json` |
| Invsqrt static Toffoli-like instructions | 1,764 | 1,716 | Removed instructions have identically false guards |
| Invsqrt expected executed Toffoli-like count | 1,433.75 | 1,433.75 | Exact correlated-record count; no Monte Carlo estimate |

The chemistry timing covers `Simulator.do` only, not setup, checking or the
official end-to-end verifier. It used the pinned public Kickmix runtime on this
host, three counterbalanced repetitions, every one of the 1,219 addresses and
16 measurement shots per address. Including both directions, both variants and
an extra arbitrary-word differential check, 4,680,960 shot-passes were checked.
This is a host-specific execution measurement, not a quantum-hardware timing.

`outputs/chemistry_candidate.zip` is the optimized **chemistry component**, with
licenses and notices. It is not a complete three-task Kaggle submission.
`outputs/invsqrt_dead_guard_cleanup.kmb` is an accepted local ideal-gate cleanup
of the downloaded 36-qubit inverse circuit. The DQI circuit is not replaced.

## What the supplied notebooks actually do

The complete source audit is [portfolio/REPORT.md](portfolio/REPORT.md), with
machine-readable pins and evidence in `portfolio/component_ledger.json`.

- **Konrad's export** finds 18 separately built files by full SHA-256, assembles
  them and runs all three official verifiers. Its prose describes an
  additive-FFT/six-anchor DQI selector and a chemistry refit that releases zero
  weights when KKT conditions are violated. Those generators are not embedded
  in the notebook. The saved DQI run passes with one value error, giving a
  different score from a zero-error run.
- **Apex's export** stages cached files, checks three hash prefixes and verifies
  chemistry. Its DQI and inverse verification totals are prose claims in this
  export. The actual downloaded inverse matches `4c903fac...` and has 36 qubits,
  correcting the notebook's stale 37-qubit description.
- The portfolio jump from the claimed 33.32790 to 33.40544 is almost entirely
  explained by the imported inverse replacement. The fixed-DQI calculation in
  the ledger attributes 99.9857% of the logarithmic change to that replacement;
  the chemistry refit accounts for the remaining approximately 0.0143%.

The source notebook filenames are historical labels. Every numerical claim is
tagged as saved notebook output, author narrative, our exact computation, our
timing, or an unrun official check. Full source bytes are preserved under
`notebooks/`; their cells are never executed by the audit.

## Why the chemistry transformation is lawful

The loader generator repeatedly exposes linear parities, performs a nonlinear
operation and restores its coordinates. We optimize the intervening linear
work using two exact steps:

1. Cancel identical X/CX gates through instructions with which they commute.
   Diagonal phases may be crossed only when their quantum support is unchanged.
   Measurements and resets may be crossed only on disjoint quantum support.
   A transcript checker replays every proposed cancellation independently of
   the optimizer's search state.
2. Represent each X/CX interval by its complete affine map `x -> A x + b` over
   GF(2). Change coordinates in the small set of modified rows, share spectator
   parities while restoring their borrowed pivots, and select the implementation
   only after exact equality of the full affine map is checked.

These are identities for arbitrary input states, including inputs entangled
with an external reference. They do not assume zero output words. Independent
dense operator/Kraus audits and exhaustive small affine tests check the
implementation; the actual workload benchmark checks the real 15 loaders.
The optimization uses established Clifford algebra, not a claimed new theorem
about universal quantum compilation.

The runtime benchmark also exposed an important interface issue: the published
loaders use incoming word bits as cached features. They implement the promised
previous-word/current-word transitions; they need not be generic arbitrary-word
XOR lookup tables. On arbitrary target words we compare candidate with source,
not with an invented table oracle. This is a concrete use of the repo's CO.01
discipline: preserve the relation the receiving computation actually requires.

## Exact inverse verification and impossible branches

The downloaded source's full SHA-256 is
`4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09`.
The immutable earlier checker accepts all 3,133,452 specified inputs and all
`2^1609` padded raw measurement assignments. It checks input restoration, clean
scratch, record-independent phase and the exact required approximation bounds.

The new cleanup evaluates classical guards as Boolean polynomials in the same
correlated raw records. It removes only instructions whose guard is the zero
function, plus empty conditional markers. It does not remove a branch because
the branch was absent in a sample. The cleaned circuit passes the same full
input check with `2^1560` remaining padded raw records. Expected executed costs
are counted exactly, retaining repeated-record correlations.

This is distinct from the five proposed CZ substitutions that looked valid on
discovery samples: each failed the complete check at the legal input `x=2`.
Those refusals are retained. A rare state is not an impossible state.

## Mathematical search beyond local gate edits

The repo's useful contribution is an explicit observation/continuation
contract, not an automatic translation from tensor rank to Toffoli count.
Our phase search transports a correction through the existing computation and
uses functions available at different times. It retains input, scratch,
measurement-record and phase obligations.

For a transition `s_(t+1)=sigma_t(s_t)`, changing phase increments by
`e_t -> e_t + g_t - g_(t+1) o sigma_t` telescopes to endpoint phases.
For an existing Toffoli update `q_t' = q_t XOR ab`, a quadratic phase potential
can acquire a cubic difference. Such identities can use an already-paid
nonlinear operation instead of recomputing its product. The general relational
approach has prior art, including Amy and Lunderville (POPL 2025).

The stronger implemented search uses the actual Clifford phase ring `Z/4`,
including S and inverse-S operations. A binary dependency among time-separated
wire observations can create a carry phase after division of an even integer
lift by two. [math/DYADIC_RELATION_LIFT.md](math/DYADIC_RELATION_LIFT.md) proves
the exact finite-module characterization and explains why componentwise
arithmetic on record-ANF coefficients would be unsound.

The recorded current-circuit searches found no accepted Toffoli reduction in
their tested languages. These are restricted nonmembership results, not lower
bounds on every circuit or every representation. The detailed windows,
source hashes, sampled input sets, symbolic record scope and solver tests are
retained under `math/` and `phase/`.

Two additional actual-source screens are retained:

- None of the 3,304 current chemistry CCX products is an affine combination of
  the other live wires on both actual batch-input contexts.
- The licensed source-available 34-Toffoli GF(2^12) inverse-character component
  cannot be shortened by the tested accumulated Z/CZ observation language on
  its existing nonlinear prefixes. All 4,096 field inputs and all `2^21` raw
  records were checked for the supplied component. This older component is not
  the separately compiled current 900-qubit DQI decoder.

## Reproduce and continue

Use a compatible Linux Python 3.12 environment with `requirements.txt`. From
this directory:

```sh
python build_chemistry.py
python chemistry/audit_commuting_xor.py
python chemistry/audit_affine_resynthesis.py
python chemistry/benchmark_loaders.py
python portfolio/audit_notebook_portfolios.py
python ../contextual_compilation/certify_invsqrt.py reference_inputs/invsqrt.kmb \
  --output tmp/replayed_inverse_source.json
python ../contextual_compilation/certify_invsqrt.py outputs/invsqrt_dead_guard_cleanup.kmb \
  --output tmp/replayed_inverse_cleanup.json
```

The build takes about one minute on the recorded host and reproduces all 15
optimized circuits from the pinned source ZIP without network access. It
copies the chemistry parameters unchanged. Regenerated receipts have new
timings; do not overwrite the frozen manifest and pretend it still matches.

The source host data is present in another agent's workspace but not in this
one. `evidence/official_local_replay.json` records that the official verifiers
were **not run here**. The agent with the downloaded host files can run:

```sh
python run_official.py --host-data ../data --component both
```

This compares the source and candidate with the unmodified organizer entry
points. It does not submit or search for favorable salts. A fresh authenticated
leaderboard snapshot and an actual scored submission remain separate tasks.
The reported rank-one scenario in `evidence/reported_leader_target.json`
requires a 13.6783% reduction in the product of the three costs from 33.40544,
or about 4.7847% in each cost if improvements are equal. It is a calculation
from a participant's reported snapshot, not our independent live-board read.

The next experiment should change a **priced nonlinear representation**:
for example, the actual DQI inverse-character nonlinear DAG with the Z4
observer search as its evaluator, or a jointly changed arithmetic/phase
interface. More CNOT cleanup alone cannot meet the leaderboard objective.
Keep exact semantic acceptance separate from search heuristics and price the
complete component before promoting a candidate.

See [HANDOFF.md](HANDOFF.md) for the shared-agent entry points. Original
mathematical releases and the prior `contextual_compilation/` artifact manifest
remain unchanged. No new Lean-verified result is claimed.
