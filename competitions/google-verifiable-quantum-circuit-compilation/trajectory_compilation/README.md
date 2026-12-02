# Compile the trajectory through known encodings

**Next topic:** the [boundary-representation continuation](../gemini_boundary_audit/README.md)
on `research/quantum-boundary-representations` proves smaller-root quadratic
phase maps, certifies the half-degree Forney inverse, and constructs the
35-word finite-field spectral frame. Its whole-circuit cost remains separate
from those new algebraic and scalar results.

**Later continuation:** the [correlated-representation investigation](continuation/README.md)
preserves this checkpoint and extends it with a verified cubic carry repair,
an actual degree-six carry recurrence, the eight-layer DQI rational transfer,
and an independently checked six-plus-six receiver. It reports the new exact
results and the remaining whole-circuit cost gap separately. The historical
24-region result and first quadratic obstruction below describe the recovered
checkpoint, before that continuation.

This checkpoint turns the proposed use of history and residual information
into source-bound compiler constructions on the actual competition circuits.
**It has not improved the complete competition cost or matched the dated
leaderboard target.** The retained portfolio and submission bytes remain the
current candidate; exact new compiler results and unsuccessful cost searches
are distinguished below.

The starting source is commit
`28a4794e2f9971fd0fee7866bf1eadddf295cf85`, on top of the observer-compilation
work. The [previous checkpoint](../observer_compilation/README.md) gives the
recovered data, complete native replays, existing fixed-mask phase compiler,
and verifier memory repair. This directory adds work rather than relabeling
those earlier results.

## Actual retained performance

| Component | Qubits | Local organizer cost | New charged-cost gain in this checkpoint |
|---|---:|---:|---:|
| Inverse square root | 36 | 60,127.75587098981 | None |
| DQI | 900 | 305,022,355,018.39233 | None |
| FeMoCo chemistry | 405 | 244,313,545.68935582 | None |

The local combined score remains **33.62268064917154**. It is not an official
Kaggle score. The retained 2 December 2026 18:18 UTC leaderboard snapshot
records **35.16799**; no new live ranking is asserted here. Matching that
snapshot requires about a **12.6115% reduction in the component-cost
product**, so a resource-neutral local identity does not satisfy the goal.
See the exact prior [portfolio reconstruction](../observer_compilation/portfolio/reconstruction.json)
and [frontier receipt](../leaderboard_run/evidence/frontier_v6.json).

## New exact results

### A. Replace complete measured layers by direct reversible updates

The [inverse compiler](inverse/README.md) replaces **24 actual intervals**:
23 universal one-product contractions and one contraction valid on the
complete reachable chart. It implements the logical update directly in a
changed coordinate frame, rather than allocating and later erasing its
temporary product.

The composed circuit passes the unchanged exact checker on all **3,133,452
legal inputs** and all **2^1533 padded measurement assignments**, handled
symbolically. It restores inputs and final scratch and meets the exact
phase interval. Its expected paid counts are unchanged: 1433.25
Toffoli-like gates, 4.5 T-like gates, and 33 fine rotations. Later carry
peaks still require 36 physical qubits.

The first remaining peak has a live deferred measurement record. A proposed
earlier fair-record preparation is mathematically valid only when its value
map and branch phase can also be implemented. The tested single-transition
quadratic quotient cannot do that at this source point. That scope is
recorded so future work can address the complete carry trajectory.

### B. A hidden convolution inside the actual DQI arithmetic

The [DQI certificate](dqi/correlated_map.json) identifies one native
126-Toffoli block as three products over F=GF(4096). In its recovered
coordinates they are

\[
ab,\qquad cd,\qquad(a+kb+kd)(a+c+d),
\]

with modulus `0x19b1` and nonzero k=`0x3cd`. An invertible linear change of
the four field inputs turns this into the coefficients of

\[
(u_0+u_1z)(v_0+v_1z)
=p_0+p_1z+p_2z^2,
\]

plus binary-linear corrections. Specifically,

\[
u_0=a,\quad u_1=c+d,\quad v_0=b,
\quad v_1=k^{-1}c+(1+k^{-1})d,
\]

and the native outputs become

\[
p_0,\quad
p_2+\frac{1+k}{k^2}u_1^2+v_1^2,\quad
k(p_0+p_1+p_2)+(u_0+u_1)^2.
\]

Squaring over a binary field is F₂-linear. These corrections therefore
need Clifford operations rather than new nonlinear products. The exact
certificate checks the field arithmetic, the source tensors, and the
coordinate transformation. It exposes a coupled multiplication problem
that was obscured by treating the three products separately. It does not
by itself reduce 126 Toffolis; the bounded joint-decomposition search and
its outcome are retained in the DQI directory.

### C. A real history chart removes a local DQI scratch lifetime

The [frame compiler](frames/README.md) streams the complete 3.3 GB canonical
DQI source and certifies a twelve-bit local input chart. A replacement at
the first width peak agrees on all 4,096 chart inputs and both measurement
outcomes, with zero residual phase and a checked record overwrite. It uses
one Toffoli in place of one and removes that temporary scratch lifetime.
The complete circuit has 682 entries at its 900-value peak, so this local
success does not establish a smaller complete circuit.

### D. A physical receiver combines separated inverse phase information

Four fine-phase features occurring at different source positions can be
made simultaneously available with **one shared temporary AND**, with exact
measurement cleanup. The [receiver proof](inverse/fine_receiver_chart.json)
covers every legal input and symbolic record. The [phase searches](phases/README.md)
then price actual accuracy and synthesis costs in that physical language.
None of the tested smaller receivers meets the complete accuracy/cost goal.

### E. Chemistry now has a complete changed-interface compiler

The [chemistry compiler](chemistry/README.md) implements a changed nonlinear
product basis and emits a complete family of actual loaders. The unchanged
official host accepts all **78,016 shots**. Its cost is unchanged, at
244,313,545.68935588 in this replay, with 12,872 Toffolis and 405 qubits.
The tiny floating difference from the retained cost is not a discrete
improvement. Pair-exchange and coupled product-basis searches are retained
with exact scopes; neither yielded a cheaper family.

## The mathematical contract

The [written proofs](THEORY.md) use an isometry E_t describing the current
encoding and require a physical transition V_t to satisfy

\[
V_tE_t=E_{t+1}U_t.
\]

This preserves the logical computation without demanding clean intermediate
scratch. The measured version additionally preserves every branch map and
its phase. On Boolean reachable charts, the synthesis method seeks a
function invariant under a quotient direction, yielding a reversible
ambient extension. Encoder changes, decoder cost, delayed phase repair,
and live records remain explicit obligations.

This is a concrete application of the repository's distinction between a
raw representation and the observations it must preserve. It does not
transfer a single-probe equality into full operator equality, and it does
not infer quantum coherence from classical output samples.

## Verification and reuse

- Exact finite source identities, complete-input proofs, symbolic record
  proofs, numerical optimization, and native sampled replays have separate
  receipts and stated scopes.
- The [independent review](review/README.md) covers the frame and quotient
  compilers. It found a branch-only classical-write bug and a bounded-suffix
  liveness gap; both were corrected. Output-write failures are now refused.
- Source extraction is bound to the complete canonical bytes, compiler,
  snapshot, interval, and unchanged-source checks.
- `python tools/preflight.py` passed, preserving all 166 original payloads
  and replaying the affected retained reference gates. Lean is unavailable
  in this environment, so there is no fresh Lean kernel claim.
- No changed submission was promoted or sent to Kaggle. Resource-neutral
  research circuits remain separate from the retained portfolio.

The next successful step must cross a whole-circuit cost threshold: a
different carry encoding that removes all relevant width peaks, a cheaper
joint binary decomposition with a correct DQI cleanup schedule, or a
chemistry interface that reduces paid products after including its complete
construction and return path. The supplied source-bound compilers and
failure receipts make those questions concrete and reproducible.
