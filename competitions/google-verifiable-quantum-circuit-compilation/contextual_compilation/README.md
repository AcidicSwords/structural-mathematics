# Contextual compilation for the quantum competition

**Objective: match the current top leaderboard, then improve its measured cost.**
This workspace translates the structural-mathematics repository's observation,
context and certificate principles into executable quantum-circuit research.
The target is the actual Google Quantum AI competition, including all three
components of its geometric-mean score. Verification speed is supporting
infrastructure; it is not a substitute for a cheaper accepted submission.

Start with [HANDOFF.md](HANDOFF.md). That file identifies what another agent can
run immediately, what has been ruled out, and the next algorithm-level tests.

## Concrete results

1. **Complete ideal-gate verification of an actual public 44-qubit circuit.**
   The record-polynomial interpreter checks all 3,133,452 specified inputs and
   all `2^1266` padded raw measurement assignments without enumerating those
   assignments. It proves input restoration, clean scratch and cancellation of
   every outcome-dependent phase coefficient. A separately implemented packed
   trajectory pass checks the required inverse-square-root phase intervals with
   exact integer inequalities. `certify_invsqrt.py` executes both and checks
   matching circuit, parser and domain identities before composing the results.
   In a sequential paired run, the complete older pipeline took **27.3064 s**
   and the complete new pipeline **7.4788 s**, a **3.6512x** observed speedup.
   Both included the identical all-record method; only the phase-accuracy pass
   changed. This is a host-specific verification gain, not a quantum-gate or
   official leaderboard gain. The reproducible receipt is
   `invsqrt/evidence/verification_benchmark.json`.
2. **An actual earlier-candidate improvement.** A centered cellwise Chebyshev
   quadratic gives 151 qubits and 2,721 static Toffoli-like gates, compared with
   160 and 2,947 in our previous precision-28 candidate. The `Q*T` proxy drops
   12.86%. Both exact ideal-gate semantics and the complete input tolerance were
   checked. This candidate is much more expensive than the 44-qubit public
   baseline and is not recommended as the competitive starting point.
3. **Exact rejections that narrow the search.** Twenty-six actual prefix cuts
   admit no cheaper replacement in the tested local quadratic / one-or-two
   coordinate-CCZ families. At two cuts, even all 44 available live wires do not
   span the required phase using constants, Z and CZ. The inconsistent binary
   linear systems have retained XOR witnesses from actual inputs. The four-AND
   block has degree six on its full eleven-bit local boundary, which prevents
   any sum of CCZ phases on affine parities from representing it there.
4. **Lawful DQI bridges with exact finite certificates.** The field-basis
   transfer includes the required inverse-transpose mask transformation; the
   syndrome-row mask quotient is explicit; all nonzero field trace pairings
   were checked; a root-scan-free formula was proved and its naive cost shown
   to lose. These are reusable algebra, not a new competitive decoder.

The public artifact used here is a **reference baseline**, not a verified
current leaderboard leader. Its provider reports portfolio v16 at 28.20034 and
rank 290 at the time of that report. The current top score was not recovered
from the public leaderboard page in this session. The other agent's
authenticated workspace must pin a fresh leaderboard snapshot before claiming
to match it. Historical filenames containing `frontier` identify this fixed
artifact and do not assert present-day optimality.

## The translation that makes the algorithm useful

The repository's CO.01/CO.03 principle is to preserve exactly the observations
that an allowed continuation can detect, using a representation that commutes
with the actual transitions. In these quantum circuits, basis output alone is
insufficient: relative phases, classical feed-forward, restored inputs and
clean workspace all belong to the protected interface.

The useful quantum carrier is an instrument, not a single classical function.
For branch operators `K_r`, a sufficient boundary contract is

\[
K_r\vert_{\mathcal S}=\alpha_r U\vert_{\mathcal S},
\qquad \sum_r|\alpha_r|^2=1.
\]

This preserves every state on the promised subspace, including entanglement
with an outside reference. The branch amplitudes cannot retain information
about the input. The checker uses the actual HMR phase and reset semantics to
prove this condition in its supported fragment. It does not infer quantum
correctness from agreeing output probabilities.

The record interpreter changes the representation of the verification problem:

\[
q(x,r)=\bigoplus_A f_A(x)\prod_{j\in A}r_j.
\]

Each coefficient `f_A` is an exact packed truth table on the real input domain;
the measurement variables remain symbolic. Record-dependent phases use
multilinear polynomials over `Z/8`. The exact parity lift is

\[
\bigoplus_i t_i=\sum_i t_i-2\sum_{i<j}t_it_j
 +4\sum_{i<j<k}t_it_jt_k\pmod 8.
\]

Terms of order four and above vanish modulo eight, even when the individual
terms are correlated monomials. On this circuit, the largest live quantum
polynomial has seven terms; the largest live phase polynomial has 365; the
largest intermediate record degree is four. These are measured properties of
the circuit, not assumptions about arbitrary programs. Resource caps cause
explicit refusal. Fine-angle phases may be left to the second pass only when
their activation is proved independent of the measurement record.

The second pass evaluates one fixed raw record using packed Boolean wire
values. It stores the complete phase as bit planes modulo a common power-of-two
denominator. For this artifact, the denominator is `2^65` turns. If a phase is
`p/d`, the required tolerance is decided exactly by

\[
d^2(2^{24}-1)^2\le p^2x2^{48}\le d^2(2^{24}+1)^2,
\]

with the specified wrap at `x=1`. No floating-point calculation decides
acceptance. Floating-point worst-error ratios in the reports are diagnostics.
The two passes together cover the complete domain and every measurement
record. Neither pass alone makes that complete claim.

This is exponential in the number of unconstrained input bits and can grow
badly with record-polynomial support. It is effective here because the actual
domain is finite and the actual record interactions remain sparse. The Python
code and pinned Kickmix parser are in the trust base. This is not a new Lean
proof or a proof of correctness of every quantum circuit.

## Excluded states as algebraic constraints

At a block boundary, let `D` be the exact set of reachable joint wire values.
In the Boolean ring, two sign-phase polynomials are equivalent on the boundary
exactly when their difference vanishes on `D`:

\[
P-Q\in I(D),\qquad
I(D)=\{F:F(u)=0\text{ for every }u\in D\}.
\]

Thus a phase which needs expensive nonlinear gates on the full cube can
sometimes have a cheap representative on the reachable subset. The algorithm
must acquire `D` from a certified prefix and keep correlations among wires.
Replacing joint reachability by separate wire ranges can invalidate the
rewrite. New live probes can change the available function space; their
acquisition and uncomputation costs must be included.

We implemented and tested that search on real circuit cuts. The reported
negative results are family-specific. A failed quadratic fit proves that the
listed live-wire quadratic family cannot work; it does not prove that a
different arithmetic representation, a new nonlinear feature, or a larger
region cannot improve the circuit. The evidence points toward changing the
arithmetic / cleanup boundary rather than repeatedly fitting the same local
gate pattern.

## Exact proof notes and evidence

| Topic | Files | Status |
| --- | --- | --- |
| Repo interpretation and formalization bridge | `math_bridge/CORE_AUDIT.md`, `math_bridge/THEORY.md` | Source audit and written proof; no fresh Lean build |
| Adaptive record polynomials | `math_bridge/RECORD_POLYNOMIAL_THEOREM.md`, `check_record_polynomials.py` | Implemented, independently audited, actual circuit replay |
| End-to-end ideal-gate certificate | `invsqrt/evidence/public_baseline_composite_certificate.json` | Matching full-domain record and phase checks |
| Independent oracle audits | `dqi/*audit*.json`, corresponding Python files | Exhaustive small programs, arithmetic and actual Kickmix cross-checks |
| Reachable boundary phase synthesis | `invsqrt/README.md`, `invsqrt/evidence/phase_feature_fits.json`, extended fit receipts | Exact scoped negative results retained |
| Invsqrt label-separation obstruction | `phase_contract/THEORY.md`, `phase_separation.json` | Written proof and exact integer premises |
| DQI field/character translation | `dqi/RESEARCH.md`, `algebraic_results.json` | Exact finite algebraic certificates, scoped cost analysis |

The phase intervals for distinct invsqrt inputs are disjoint throughout the
competition domain. A phase that factors solely through one retained label
therefore requires at least 3,133,452 labels. This does not impose extra ancilla
or gate lower bounds; the original input already carries those distinctions.
It tells us where compression must occur: the intermediate computation and
representation of the required phase, rather than merging distinguishable
accepted outputs.

## Reproduce the certificate

Use Python 3.12 on a compatible Linux host. From this directory:

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r invsqrt/requirements.txt
.venv/bin/python certify_invsqrt.py \
  invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb \
  --output invsqrt/evidence/replayed_composite_certificate.json
```

The pinned public package is `kickmix==1.0.0`; the organizer's downloaded binary
may have a different identity. A report from one parser binary must not be
presented as a report from another. Use the official verifier separately under
the organizer's environment and bind its digest and settings in the experiment
record. Nothing here requires downloading gated competition data again.

Meaningful independent checks:

```sh
.venv/bin/python -m unittest discover -s math_bridge -p 'test_*.py'
.venv/bin/python -m unittest discover -s invsqrt -p 'test_*.py'
.venv/bin/python dqi/audit_branch_checker.py
.venv/bin/python dqi/audit_record_polynomials.py
.venv/bin/python dqi/audit_exact_phase.py
.venv/bin/python dqi/verify_dqi_bridges.py
.venv/bin/python phase_contract/verify_phase_separation.py
```

See the task-specific README for optional generation and fitting commands.
Observed timings are host-specific measurements. Compare complete verification
pipelines on the same serialized circuit; the record-only pass omits numerical
phase accuracy and must not be compared with a full verifier as if equivalent.

## Prior art and ownership of claims

The supplied paper is Khattar et al.,
[arXiv:2610.23832v2](https://arxiv.org/abs/2610.23832v2). The following are
established precedents, not discoveries claimed here:

- [Phased outcome-complete simulation](https://arxiv.org/abs/2603.24717).
- [Measurement-based uncomputation from an error-correction perspective](https://arxiv.org/abs/2609.31605).
- [Sum-over-paths completeness for dyadic quantum fragments](https://doi.org/10.4230/LIPIcs.CSL.2023.36).
- [Exact model reduction for open quantum dynamics](https://quantum-journal.org/papers/q-2025-07-29-1814/).
- [Gu et al.'s discovered circuits and phase-only DQI recovery](https://arxiv.org/abs/2610.22367).
- [Public participant circuits and all-HMR proof wrappers](https://github.com/nasir26/vqcc-kaggle/tree/2d3f1d617fbdfceca11bf119984bc66e502c0a10).
- [Existing chemistry refit and gauge optimizers](https://github.com/manwithacat/vqcc-tools).

Third-party public code and circuit bytes retain their license and provenance
beside the files. Official host data, credentials, the downloaded full public
portfolio ZIP, environment caches and unrelated upstream checkouts are not part
of the committed research package. Original mathematical releases and central
proof ledgers are unchanged.
