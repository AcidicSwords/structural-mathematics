# Exact Gray gauge and the current chemistry compiler boundary

This work exposes the existing projective angle gauge as an exact affine
operator, then tests its compatibility with the **actual Flouro circuits**.
It establishes a useful restriction on the next compiler, but **does not
demonstrate a lower chemistry score or a paid-gate reduction**. The retained
chemistry contribution remains the weight/offset refit and CNOT cleanup
documented in [AARON_BUNDLE.md](../../chemistry_research/AARON_BUNDLE.md).

All new files are confined to this directory. Existing evidence and source
archives were not edited. The gauge construction itself predates this work:
see [projective_words.py](../../leaderboard_run/projective_words.py). The
addition here is its explicit sparse GF(2) operator, exact source-bound
cyclotomic verification, and its composition with the paid-feature spaces of
the real compiler. No independent mathematical novelty or Lean formalization
is claimed.

## Results

| Question | Exact result on the actual receiver words |
| --- | --- |
| Can one prescribe the top lower-neighbour Gray bit of every angle? | Yes: an affine operator of rank **91,425** over GF(2). |
| How much does negating an angle disturb the other Gray coordinates? | At most **one lower Gray bit**, selected by the exact 2-adic valuation of the source word. |
| Can the top two binary bits be made equal everywhere? | Yes, at unchanged angular resolution; **31,352** words change and **583** complete orbital rows change sign. |
| Is that an exact projector equivalence? | Yes: **5,929,216 integer cyclotomic coefficients** of all 1,219 by 76 orbital outputs agree after the recorded row signs. |
| Can equal top bits share a physical output qubit? | The actual organizer register validator rejects this: **“the selection and word registers overlap.”** |
| Can an unchanged-library terminal output CCX be deleted by changing inactive angles and jointly remixing all windows? | None of the **1,682** terminal output CCXs can be deleted in the stated linear readout model. |
| Can stationary cache recoding unlock a different cheap word table in that library? | The complete **1,285-parameter** compatibility system has **zero kernel**. The first window leaves 33 directions, and the all-window constraints eliminate all 33. |

These results concern the source with **3,225 forward ANGLE CCXs**. They do
not show that 3,225 is a global optimum. The native paid predicates, the
stationary five-function cache, and the word/tree layout are material
hypotheses in the obstruction.

## The source correction that matters

The public Flouro archive contains an `angle_words` array which is not the
array recovered from its KMBs. The two differ at **1,246 words**. The
organizer consumes the recovered circuit outputs. Treating the NPZ field as
authoritative therefore tests the wrong receiver input.

The initial NPZ-only gauge calculation is preserved as
[npz_only_gauge_audit.json](npz_only_gauge_audit.json). It is an exact
calculation on those NPZ words, but is **not** the actual circuit audit.
The subsequent files explicitly bind the recovered words:

| Object | SHA-256 |
| --- | --- |
| Public Flouro NPZ | `9868aa694cf6d3145ddeb2a1976e61725595bfbf69957fc1a2d5d1aed2020f2c` |
| Recovered integer word array, little-endian int64 | `54ba0f233dcad63ec8da95f476bd675a96157f04b768b5f5b6a28562462f7205` |
| NPZ rebuilt with the recovered words | `c44af2a777e75f3b282d1308f89c96e23cb7b7ff053491a6f6fe18c4ab85746a` |
| Official Kickmix binary | `c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e` |
| Organizer `scoreinfra/circuits.py` | `fc027b52fdcebe14404f403a089122485d097ed65d03e6d989623d620b1ab68c` |

[recover_actual.py](recover_actual.py) uses that organizer implementation
and runtime under Python 3.13. The recovery was run with 64 shots per address,
**78,016 shots**, seed `202612021`. It passed the forward and reverse word,
selection, scratch and sampled phase checks, with **6,450 two-pass ANGLE
Toffolis**. This is circuit recovery, not a new full FeMoCo score. The fixed
seed is recorded; it is not presented as the organizer's submission-digest
seed. The source NPZ and all 15 KMB hashes are in
[recovered_source_audit.json](recovered_source_audit.json).

## 1. Carrier and protected observation

There are 1,219 valid addresses, 75 tree rotations per address, and 7 bits per
rotation word. The angle is

\[
\theta(w)=\frac{2\pi w}{128}=\frac{\pi w}{64}.
\]

The declared split tree starts from the orbital vector \(e_0\). A node with
input amplitude \(x\) produces \(x\cos\theta\) and \(x\sin\theta\). The
protected observation is the complete rank-one orbital projector \(u u^T\)
of each address. A single common sign on every final component preserves
this observation. Independent signs on nonzero final components generally
do not.

Let \(p_i,l_i,r_i\in\mathbf F_2\) be sign bits at an incoming node and its
left and right continuations. For period \(P=128\), the existing gauge is

\[
w_i'=(-1)^{l_i\oplus r_i}w_i+
\frac P2(p_i\oplus l_i)\pmod P.
\]

It satisfies the exact local identities

\[
\cos\theta(w_i')=(-1)^{p_i+l_i}\cos\theta(w_i),\qquad
\sin\theta(w_i')=(-1)^{p_i+r_i}\sin\theta(w_i).
\]

The input root sign is zero. All leaf signs are one common row sign. Thus
the local identities telescope through the tree to an exact equality
\(u'=\pm u\), including zero sine and cosine values. This gauge family
does not exhaust every possible equivalent word table: an angle with
zero incoming amplitude can be changed arbitrarily.

## 2. An affine operator, with a sparse Gray description

This directory uses the explicitly **lower-neighbour** Gray convention

\[
\gamma_0(w)=w_0,\qquad
\gamma_j(w)=w_j\oplus w_{j-1}\quad(1\le j<7).
\]

It must not be confused with the usual upper-neighbour convention. The
cached readout in these source circuits is
\(b(w)=\gamma_6(w)=w_6\oplus w_5\).

Fix an actual source address. Its 75 requested changes are
\(\delta_i=b(w_i')\oplus b(w_i)\). Define

\[
c_i=b(-w_i)\oplus b(w_i).
\]

This is a fixed source coefficient, not an optimization variable. In the
seven-bit case it is one exactly for the quarter-turn words 32 and 96.
Write \(S_v\) for a linear form in the 75 variables \(\delta_i\). Set leaf
forms to zero and, backwards through the tree, set

\[
S_i=\delta_i+S_{\operatorname{chosen}(i)},\qquad
\operatorname{chosen}(i)=
\begin{cases}
\text{left child},&c_i=0,\\
\text{right child},&c_i=1.
\end{cases}
\]

Normalize all signs by the root form:
\(p_v=S_v+S_{\rm root}\). Then the root sign is zero and all leaves share
\(S_{\rm root}\). The reflection form at angle \(i\) is

\[
F_i=S_{\rm left(i)}+S_{\rm right(i)}.
\]

For a nonzero integer word, negation modulo \(2^7\) flips precisely the
binary positions strictly above its least significant one:

\[
w_j\oplus(-w)_j=[v_2(w)<j].
\]

For word zero the difference is zero. Adjacent XORs therefore cancel every
flip except the boundary. The resulting **exact affine operator** is

\[
\begin{aligned}
\Delta\gamma_{i,0}&=0,\\
\Delta\gamma_{i,j}&=F_i(\delta)\,[v_2(w_i)=j-1],\quad 1\le j\le5,\\
\Delta\gamma_{i,6}&=\delta_i.
\end{aligned}
\]

Every coefficient is known from the source word table and tree. No product
of unknown gauge variables occurs. This is what makes joint compiler
constraints into finite linear algebra rather than a search over arbitrary
angle assignments. The 75 top-Gray output coordinates give an identity
minor, so each address has operator rank 75. The 1,219 independently chosen
addresses give total rank **91,425** in 639,975 output bit coordinates.

This identity also says what the gauge cannot do. It preserves the least
significant bit of every word. It cannot make the existing seven-bit
rotation grid into a six-bit grid by making all words even.

## 3. Exact verification of the operator and canonical representative

[gray_gauge.py](gray_gauge.py) exposes `sign_masks`, `gray_masks`,
`binary_masks` and `apply`. [check_gray_gauge.py](check_gray_gauge.py)
checks every one of the 75 basis directions at every actual address against
the separate signed-modular-word implementation in `projective_words.py`.
It also checks the formal coefficient masks and the root/leaf conditions.

The independent trigonometric reference uses

\[
\mathbf Z[z]/(z^{64}+1),\qquad z=e^{i\pi/64}.
\]

In this exact cyclotomic ring,

\[
2\cos\theta(w)=z^w+z^{-w},\qquad
2\sin\theta(w)=z^{w-32}-z^{-w-32}.
\]

All 128 word values and all eight local sign configurations are checked:
**1,024 scalar cases**. For the canonical choice
\(\delta_i=b(w_i)\), every new top Gray bit is zero, so \(w_6'=w_5'\).
The resulting words represent the signed range \([-32,31]\) at the
**same** resolution \(\pi/64\). This is a different encoding choice,
not the earlier six-bit coarsening experiment.

The full actual tree is then evaluated twice using integer polynomial
coefficients and recorded powers-of-two denominators. Its maximum leaf
denominator exponent is seven, safely within the checked int64 bound.
All **5,929,216 coefficients** agree up to the common row signs. A deliberate
one-word nongauge perturbation is rejected, as is a non-Boolean delta.
See [gray_gauge_audit.json](gray_gauge_audit.json).

There is no direct qubit saving from this encoding in the competition.
The organizer requires every public register occurrence to refer to a
distinct physical qubit. `recover_actual.py` deliberately constructs the
proposed top-bit alias in memory and records the actual rejection. Moreover,
the organizer prices the persistent words as \(J\,b_{\rm rot}\), independent
of whether a bit value is constant or duplicates another bit. Borrowing
such a known value internally would require a new measured compiler; the
existing source already uses the top Gray bits as cached nonlinear functions.

## 4. Actual paid-feature compatibility

For loader \(k\), let \(\mathcal F_k\) be the span over GF(2) of its constant,
address bits, unchanged incoming cache functions and actual CCX-product
truth tables. These are evaluated on **both** promised incoming words,
the previous and current batch. Every paid product agrees across the two
directions. The source outputs, unchanged selection, and zero scratch are
checked on all 2,438 contexts per loader.

The output model permits arbitrary XOR readouts from these paid truth
tables, even when physical liveness would prevent using a feature at a
desired time. It is therefore a relaxation favourable to a candidate.
It does not replace a paid predicate by a different nonlinear function.

### All inactive words and all windows jointly

The actual tree has **2,329** zero-input angle nodes and **9,585** zero final
components. The audit permits arbitrary changes to all inactive angle words,
while protecting every active source word.

A transition feature introduced in window \(k\) changes the accumulated
word in every later window. Projecting that suffix contribution onto all
active words gives the correct joint observation matrix; checking each
window independently would miss this coupling. For each of the five word
positions, the resulting matrix has **3,475 columns and rank 3,475**.
Its zero kernel means the observed outputs uniquely force the coefficients.
All **1,682 terminal output CCXs** have a coefficient forced to one in at
least one protected plane. None can be eliminated through this relaxation.
See [feature_boundary.py](feature_boundary.py) and
[feature_boundary_audit.json](feature_boundary_audit.json).

For comparison, making the top Gray bit zero everywhere introduces between
5 and 25 independent residual directions per window outside these fixed
native feature spaces. Equal or constant output bits do not make the
remaining angle data cheap automatically.

### Joint gauge and cache recoding

The sharper test allows the five stationary cache functions themselves to
change. The boot loader has an independent **257-dimensional** feature
space. Each of the five cache deltas may be any function in it, giving
**1,285** independent GF(2) parameters. This covers every stationary new
cache expressible by unchanged boot predicates, not only the 85-parameter
affine family made from the constant, 11 address bits and five old caches.

The actual affine gauge maps those parameters into the changed output
planes. Requiring the first five active angles to remain representable in
the original boot feature space gives rank **1,252**, leaving **33**
directions. The full-tree/all-window constraints on those directions have
rank **33**. The final compatibility kernel is **zero**, even when the old
cache functions are granted free at later windows and all inactive angles
may change arbitrarily. The 85-parameter affine subfamily already has rank
85 in the first window.

The first-stage kernel vectors are retained and replayed exactly. Separate
row elimination checks rank/nullity witnesses and a nonsingular minor for
the final 33 directions. See [cache_kernel.py](cache_kernel.py) and
[cache_kernel_audit.json](cache_kernel_audit.json).

This is the concrete structural consequence: **a successful stationary
cache gauge compiler must change the nonlinear predicate basis**. Relabeling
the existing predicates and remixing the output planes cannot achieve the
desired paid-gate saving in this source. Nonstationary cache schedules,
different split trees, different window sizes, and new factorizations of the
Gray-selector functions remain outside this obstruction. None is asserted
to improve the score here.

## Reproduction

Run from the repository root. `SOURCE` denotes an extracted public Flouro
`dfthcsos` directory. `HOST` is the matching organizer `verifiers` directory.
`KICKMIX` is the directory containing the pinned official `kickmix.so`.
Use Python 3.13 for that binary; Python 3.12 cannot load its ABI. Recovered
parameters are temporary reproducible data, not modifications to the source.

```bash
export PYTHONPATH="$KICKMIX:$HOST"
CHEM=competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/chemistry
/usr/bin/python3.13 "$CHEM/recover_actual.py" "$SOURCE" /tmp/recovered_chemistry.npz --output /tmp/recovered_source_audit.json
/usr/bin/python3.13 "$CHEM/check_gray_gauge.py" /tmp/recovered_chemistry.npz --output /tmp/gray_gauge_audit.json
/usr/bin/python3.13 "$CHEM/feature_boundary.py" "$SOURCE" --actual-words /tmp/recovered_chemistry.npz --output /tmp/feature_boundary_audit.json
/usr/bin/python3.13 "$CHEM/cache_kernel.py" "$SOURCE" --actual-words /tmp/recovered_chemistry.npz --output /tmp/cache_kernel_audit.json
```

Every audit records its source/code hashes and exact scope. Timing fields
are observations, not performance claims. The circuit phase verification
uses the recorded organizer samples; the affine identities, rank tests and
cyclotomic orbital checks use exact arithmetic. No candidate circuit or
submission archive was emitted by these experiments.
