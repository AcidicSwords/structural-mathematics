# Compile the observation: current state and exact new work

This checkpoint starts from competition commit
`a53d1959b9c44ce1a2eab8ccac6b3b11b0544cb1`. The retained portfolio has a
**local organizer score of 33.62268064917154**. The research below adds an
executable DQI phase compiler and a complete algebraic representation of the
actual native scan phase. **It has not yet produced a cheaper complete
submission.** This distinction is part of the result, rather than an omitted
last step.

The useful change of representation is precise: pull the required phase
functional backward through the polynomial computation, and compile the
resulting contraction. The compiler need not materialize every intermediate
value that the original decoder used. Register restoration, phase, admissible
inputs, measurement branches, and the organizer's price remain obligations.

## 1. What changed overnight

The prior checkpoint was `ac87728418995abb3a3b8e526545e1054d94d598`.
The updated competition head contains eleven additional reachable commits.
There is no difference in `formal/`, `math/`, `docs/`, `research/`, or `tools/`
between those checkpoints. The overnight additions are competition results,
including local Lean work in the competition workspace; they are not a new
core theorem release.

The [retained v6 handoff](../leaderboard_run/HANDOFF.md) is the current
portfolio authority. Earlier returning-work entries describe earlier versions.

| Component | Retained construction | Local organizer cost |
| --- | --- | ---: |
| Inverse square root | Flouro's 36-qubit circuit with the H1 return fold | 60,127.75587098981 |
| DQI | Seventh gauge anchor on the public 900-qubit six-anchor decoder | 305,022,355,018.39233 |
| FeMoCo | Flouro's 15 loaders, repository Clifford rewrite and parameter refit | 244,313,545.68935582 |

The main score increase came from adopting the public Flouro inverse and
chemistry designs. With our DQI and those two unmodified components the local
score was 33.62247160109218. Our chemistry refit then saved 4,557.09464 cost
units. Its separate removal of 121,489 CNOTs helps execution but is not a
charged-gate saving in this metric. The seventh DQI anchor saved an average
of 0.6840625 charged gates over 102,400 matched shots. These are measured
contributions of different sizes, not evidence of one large new theorem.

The dated leaderboard snapshot in
[frontier_v6.json](../leaderboard_run/evidence/frontier_v6.json) recorded
35.16799 on 2 December 2026 at 18:18 UTC. This is not a new live leaderboard
query. Tying that number, with the recorded reference costs, requires a
component-cost product at most **0.873885161682693** times v6, a reduction of
about **12.6115%**. If only DQI changes, its cost must reach at most
**266,554,510,032.0836**. There is no official Kaggle score for our portfolio.

### Correctness is narrower than the organizer replay

Both retained DQI parents have known sparse-input failures: all 64 probes at
each tested weight 1 through 17 failed restoration, and 34 of 64 weight-zero
probes failed phase. The recorded probes at weights 18 through 23 passed.
Those are exact counterexamples to a universal decoder-correctness claim.
They coexist with a passing organizer-distribution replay; the distribution
rarely exercises these cases. The new phase primitive does not repair the
preceding decoder. See the retained
[sparse challenge](../leaderboard_run/evidence/sparse_portfolio.json).

The selected inverse circuit has a full all-input, 64-shots-per-input host
replay. A previous source has a stronger all-record certificate; that proof
must not be silently transferred to the selected H1-fold bytes.

## 2. What was executed again in this checkpoint

The official native runtime and all needed verifier/data files were recovered
from public releases and compared against the retained digests. In particular,
the 128,128,348-byte FeMoCo FCIDUMP and fixed shifts match the old evidence.
The official Kickmix extension requires Python 3.13 here; an independently
installed package with a different binary is not treated as the same runtime.

| Replay | Actual scope | Result and evidence |
| --- | --- | --- |
| Inverse | All 3,133,452 inputs, 64 shots each: 200,540,928 shots | Every raw organizer field matches v6; [receipt](inverse/baseline_replay.json) |
| Chemistry | All 1,219 addresses, 64 shots each: 78,016 shots | All 16 rebuilt files byte-identical; cost 244,313,545.68935588; [receipt](baseline/chemistry_v6_replay.json) |
| DQI rebuild | Actual parent, selector maps, complete affine-prefix check | Required output digest `aa5449df…`; [build receipt](baseline_dqi/build_receipt.json) |
| DQI host | Full 102,400 organizer shots on the rebuilt bytes; streaming final depth diagnostic | Zero value/phase errors; cost exactly 305,022,355,018.39233; [fresh replay and scope](baseline_dqi/README.md) |
| Core preservation/reference gate | 166 original payloads, 85 source/dependency records, exact retained reference fixtures | `python tools/preflight.py`: PASS; no Lean build requested |

The fresh chemistry cost differs from v6 by `5.960464477539063e-08`, about
`2.44e-16` relative. Its discrete resource counts, component bytes and
submission digest match. The floating differences are retained, not rounded
away in the receipt. The core's earlier 906-theorem status is inherited;
Lean/Mathlib was not available for a fresh kernel build in this environment.
No new result here is labeled Lean-verified.

### A real verification memory failure and its exact repair

Two attempted native DQI replays ended with exit 137 and no returned result.
An isolated probe then reproduced the failure in `Circuit.reaction_depth()`
alone. Circuit loading, canonical hashing and operation statistics completed.
The native wrapper materializes every operation before running a recurrence
which needs only per-wire X/Z depths, per-bit classical depths and a condition
stack. This is the already reported upstream
[Qualtran issue 1993](https://github.com/quantumlib/Qualtran/issues/1993), with
an existing [streaming fix proposal](https://github.com/quantumlib/Qualtran/pull/1994).
It is not a newly discovered algorithm.

The new [source-bound streaming port](metadata/README.md) reads the canonical
export of the **actual seven-anchor KMB**, checks all operation counts, and
computes reaction depth **40,915** for its **147,255,924 operations**. Its
process uses **7,040 KiB (6.875 MiB)** and **30.83 seconds** in the final run,
including reading the
3.3 GB textual export. The native routine was killed on this approximately
9.7 GiB machine; a precise finite speedup or memory ratio to an uncompleted
native call is not claimed. Exporting the KMB remains a separate roughly
1.1 GiB process.

The recurrence is identical to the pinned upstream one, including conditional
resets, frozen nested guards, ordered updates and the final-array maximum.
Native comparisons and an independent source review are retained. This is
an exact change in how a sufficient state is evaluated: after each operation,
the streamed state equals the materialized fold's state by induction.

The DQI recovery substitutes **only this final diagnostic method**. The
organizer source, simulator, input sampling, measurement seeds, full shot
budget, acceptance predicates and score expression stay unchanged. Every
batch result is checkpointed. The receipt records this modification explicitly;
it is not described as an entirely unmodified native-runtime replay.

## 3. The new DQI compiler

The native decoder has a source-bound boundary after canonical KMX line
93,045,000. Two disjoint 420-wire banks represent polynomials over
`GF(4096)` with modulus `0x1053`:

\[
D(X)\text{ monic of degree }35,\qquad \deg N<35.
\]

The earlier work identified the following forward conversion and scan as
40,361 plus 44,286 static charged gates. Those counts identify a real interval
to replace. They are not the cost of a complete reversible splice or its
expected dynamic price.

For a polynomial in characteristic two, split even and odd powers **including
coefficient square roots**:

\[
D=D_0^2+XD_1^2,\qquad N=N_0^2+XN_1^2.
\]

Define the two Cartier numerator maps

\[
C_0(N)=N_0D_1+N_1D_0,\qquad
C_1(N)=N_0D_0+XN_1D_1.
\]

These classical operators decimate the Laurent moments of `N/D`. The new
contribution is their source-bound phase compilation, not the invention of
the Cartier operator. If `N/D = sum s_j X^(-j-1)`, the two outputs have
moments `sqrt(s_(2j))` and `sqrt(s_(2j+1))`, respectively.

For a specified classical vector \(\lambda\), the implemented quantum contract
is

\[
|D,N\rangle\longmapsto
(-1)^{\operatorname{Tr}\sum_{i=0}^{34}
\lambda_i[C_b(C_a(N))]_i}|D,N\rangle,
\qquad a,b\in\{0,1\}.
\]

Every input bit is restored, including for singular or repeated-root `D`.
No inversion or reversible implementation of either value map is assumed.

| Resource | Exact generated result |
| --- | ---: |
| CCZ gates | At most 2,856; all four retained instances use 2,856 |
| Clean or dirty helper qubits | 0 |
| Measurements/HMR | 0 |
| Logical polynomial inputs | 840 qubits |
| Complete native wrapper | 900 original physical wires; other 60 unchanged |
| Native trajectories checked across logical and physical versions | 14,348 |

The compiler takes the adjoint of the outer operation under the **ordinary
coefficient pairing**. After exact interpolation, the existing rank-42 field
product tensor reduces each contraction to

\[
a(N)b(D)(c(D)+\epsilon).
\]

A reversible binary basis change places the overlapping `D` covectors on
two existing wires, a single CCZ applies the cubic phase, and reversing the
basis change restores all bits. Dependence of the covectors reduces the term
to zero or a free quadratic phase. There are 68 field-product contractions,
so the bound is \(68\cdot42=2856\). The first-branch-one case uses the
leading coefficient at infinity and saves a product at the finite point zero;
it has the same count.

The exact checker propagates affine forms through every emitted phase block,
checks the entire relevant Boolean span, and checks restoration. Separate
finite basis checks verify field multiplication, interpolation and the
receiver adjoint. Native tests include actual source inputs and singular
cases; deleted-CCZ mutations are rejected. The circuit uses about 2.4 million
logical instructions because the Clifford basis changes are large. The
competition's charged-gate model and ordinary execution time are distinct.

This primitive currently specializes a **classical coefficient vector**. The
complete physical mask has a locator-dependent coefficient receiver. Treating
that receiver as a fixed vector would change the function. Therefore 2,856
must not be compared to 84,647 as if it already replaced the complete native
interval. The precise obstruction and all source bindings are in
[the DQI derivation](dqi/README.md), with
[compiler](dqi/cartier.py) and [native receipt](dqi/verification.json).

## 4. The entire actual scan phase has a finite degree-12 representation

The complete scan receiver was reconstructed from the native CCZ events and
their local CNOT frames. It is a dense field polynomial `M`: degree 4,094,
with 4,093 nonzero coefficients. The reference compares against the actual
scan signs on all 1,536 retained source trajectories. Independently,
6,291,456 physical moment values agree.

Here `Tr` is the absolute `GF(4096)/GF(2)` trace. Each effective mask value
is the trace-dual multiplier of the actual binary phase functional after its
native local CNOT frame; raw twelve-bit mask words are not silently identified
with field-trace coefficients. The source witness fixes a classical mask and
zero HMR outcomes in the preceding decoder.

Set

\[
a(t)=t^{34}N(1/t),\qquad b(t)=t^{35}D(1/t),\quad b(0)=1.
\]

Because the coefficient field has 4,096 elements,

\[
\frac{a(t)}{b(t)}
\equiv a(t)b(t)^{4095}
=a(t)\prod_{i=0}^{11}b(t)^{2^i}\pmod{t^{4096}}.
\]

The phase is the trace of the classical `M` coefficients contracted with the
needed coefficients of this product. Each Frobenius factor is binary linear
in the denominator coefficients. The largest required moment index is 4,094.
Choosing a nonconstant term from all twelve factors would require degree at
least \(1+2+\cdots+2048=4095\), so every contributing term contains at
most eleven denominator factors and one numerator factor. Hence the complete
phase has **Boolean degree at most 12**, and is linear in `N`.

For the actual retained mask, a nonzero twelfth Boolean derivative shows that
this particular extension to all monic degree-35 locators has degree exactly
12. The witness is generally outside the physical decoder locus. It is not
a circuit-size lower bound, nor a lower bound for all equivalent extensions
on valid inputs. The complete mask, independent checks and witness are in
[dqi/full_mask_verification.json](dqi/full_mask_verification.json) and
[native_mask_coefficients.npz](dqi/native_mask_coefficients.npz).

This is a full representation of the actual fixed scan receiver, not a full
competitive circuit. A low degree can still have too many terms. The new
two-step primitive gives an executable way to contract terminal parts; the
remaining algorithmic problem is a small **shared factorization** and a
reversible schedule for the locator-dependent part. The original input mask
is supplied as classical runtime data, so a submission must handle that
interface too. Existing prefix phases, gauge repairs, and sparse-decoder
failures remain separate obligations.

The free syndrome gauges can be tested exactly rather than searched as a
handful of anchors. On the checked physical charts, the native residues obey
\(w_\beta=e_\beta\beta C_{34}(\beta)^2\), and the original syndromes are
\(S_{k-1}=\sum e_\beta\beta^k\). Thus adding
\(a_kX^{k-1}/C_{34}^2\) to the scan receiver costs only the supplied linear
syndrome-phase repair. The full 70-direction degree-reduction test, its exact
witnesses, and its restricted scope are in [mask_gauge](mask_gauge/README.md).
The 239-by-70 necessary-condition matrix has rank 68 and augmented rank 69.
An eight-term witness already proves inconsistency on twelve of those rows.
Thus none of these gauges lowers this extension's degree to eleven. This
does not prohibit a cheaper degree-12 circuit or another valid-input extension.

## 5. What the other two components now rule in or out

### Chemistry: the gauge is affine, but the native features are rigid

The exact projector-preserving tree gauge becomes an affine binary operator
in lower-neighbour Gray coordinates. It has rank **91,425**, one independent
top-Gray choice for each actual angle word. Negation changes at most one
lower Gray bit, selected by the word's exact 2-adic valuation. All
5,929,216 cyclotomic coefficients of the transformed orbitals were checked.

This analysis uses words recovered from the actual circuits: **1,246 words
in the public NPZ differ from those circuit outputs**. The earlier NPZ-only
experiment remains explicitly labeled and preserved.

The canonical gauge makes the top two binary bits equal without changing
angular resolution. The organizer nevertheless requires distinct register
IDs and charges the declared persistent words. That equality is useful for
compiler design, but does not itself remove priced qubits.

The exact paid-feature audit then asks whether this gauge can be absorbed
into the existing loader. Even granting arbitrary XOR readouts, inactive
angles and all windows together, all **1,682 terminal output CCXs** are
forced in that unchanged predicate library. The larger stationary-cache
compatibility system has **1,285 parameters and zero kernel**. A successful
compiler in this direction must change nonlinear predicates, the cache
schedule, the tree, or the batch layout. No global optimality is implied.
See [chemistry/README.md](chemistry/README.md).

The inherited normalization floor is within about 0.168% of the current
normalization at fixed resources. Thus refitting that scalar alone cannot
close the recorded 12.6115% portfolio-product gap. The current 405-qubit,
12,872-Toffoli chemistry circuit remains selected.

### Inverse: change the arithmetic representation, not the output contract

The inherited full-phase separation bound still requires 22 bits for a
classical sufficient statistic. The new extension allows arbitrary
input-dependent eighth-turn corrections and binds the separation to the
actual host rounding. It still forces **3,133,388 distinct labels**. This is
not a quantum-width or Toffoli lower bound; a direct phase implementation
need not store that statistic separately.

A separate exact Chinese-remainder representation replaces an extended
quotient by an 18-bit remainder and an odd modular inverse in the research
arithmetic design. Its complete phase continuation agrees on every one of
the **3,133,452 inputs**. It has not been compiled into a cheaper circuit.
The existing arithmetic design already reuses most of its temporary output
bits, so a reduced mathematical representation is not automatically a large
physical width saving. See [inverse/README.md](inverse/README.md) and
[the division derivation](inverse/WINDING.md).

The native DQI wire audit supplies a similar boundary: all qubits 840 through
899 are declared syndrome inputs. The sixty scratch wires are dispersed
among smaller IDs and each participates in operations outside the simple
rank-one no-scratch macro. The full operand census in
[width/README.md](width/README.md) rejects a literal sixty-wire deletion;
it does not prove a global width optimum.

## 6. How this uses the repository's mathematics

| Existing result | Lawful use here | Additional obligation |
| --- | --- | --- |
| [CO.01 contextual realization](../../../math/OBSERVATION.md) | State exactly which continuation observes the replacement; preserve that behavior and all required restored registers. | An attained quotient does not come with a cheap algorithm automatically. |
| CO.03 detector pullback | Pull linear receivers backward through a computation; prove the intertwining identity. | The D-dependent nonlinear maps need their own exact algebra; no finite-horizon theorem is imported without its hypotheses. |
| [FI.05 and OC](../../../math/INTERFACES.md) | Track shared probes, common witnesses and distinctions invisible to a specified receiver. | Probe equivalence of operator families is not equality of individual quantum unitaries. No DVR or rank-compression theorem gives the gate count here. |
| [ContextualDegree](../../../formal/SpectralCertificates/ContextualDegree.lean) | Use exact Boolean mixed differences to expose interactions; retain the actual carrier and tied inputs. | The new degree-12 result is a written field-algebra proof plus exact checks, not a new Lean instantiation. Degree does not bound size. |
| [Research calculus](../../../math/RESEARCH_CALCULUS.md) | Bind every implication to actual source bytes, premises, witnesses and consuming interface. | A receipt on one public decoder is not authority for another decoder or a different mask. |

The mathematical target is therefore an optimization over equivalent phase
representations on a specified source locus, with a separately measured
reversible implementation cost. The first unresolved implication is now
concrete: **turn the complete source-bound mask contraction into a cheap
factorized phase circuit, implement its runtime-mask interface, then splice
and price it while preserving all registers and phases.** A proof that the
existing all-monic extension cannot lose a degree under one gauge family
does not exclude another extension on the valid-input locus.

## 7. Handoff and reproduction

The [local statement ledger](CLAIMS.md) assigns identifiers, hypotheses,
implementation routes, evidence and counterexamples to the new application
claims. It does not change the core Lean ledger. The independent bounded
[phase-block review](review/README.md) checks the overlapping-covector
construction with a separate plain-bit simulator.

The subdirectories contain their own executable commands, exact hypotheses,
source hashes, receipts and breakers. Start with the retained v6 handoff to
restore the public assets, then the three baseline replay scripts. Large
native exports and generated circuits are reproducible intermediates rather
than tracked repository payloads.

The [portfolio reconstruction](portfolio/README.md) joins the three fresh
component receipts and checks every archive member and the complete ZIP hash.
Run `python competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/verify_checkpoint.py`
to check this checkpoint's retained file bindings. That lightweight check is
file preservation, not another proof or native simulation.

The current best portfolio remains v6. No Kaggle submission, new official
score, global circuit optimum, or new Lean theorem is asserted by this
checkpoint. The next contributor has the actual dense receiver, a complete
exact phase reference, a costed terminal compiler, and explicit restrictions
that prevent repeating several false shortcuts.
