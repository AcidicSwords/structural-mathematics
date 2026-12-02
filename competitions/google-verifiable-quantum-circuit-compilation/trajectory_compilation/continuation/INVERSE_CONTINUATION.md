# Inverse continuation: an exact cubic extension and a factored degree-six carry

**2 December 2026. Status: exact source-bound compiler result; no charged-cost improvement.**

The previous trajectory checkpoint contracted 24 inverse layers, but stopped at
the first remaining width peak because its chosen quotient had no quadratic
representative. This continuation constructs and verifies that missing local
extension, proves its exact contextual degree, and follows its carry relation
through the next three transitions. The complete candidate remains wider and
more expensive than necessary for a promotion: it still has 36 qubits and adds
two expected Toffoli-like gates. The retained submission is unchanged.

## Source, observation and evidence

The source is the retained Flouro inverse circuit, SHA-256
`19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1`.
All runners reject a different source or native Kickmix runtime. The runtime
SHA-256 is
`c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e`.

The protected computation acts on every legal integer input
`1 <= x <= 3,133,452`. It must preserve the prescribed inverse-square-root
phase, restore the input register and return scratch to zero. The measured
version also has to preserve its branch phases and the classical records that
later control operations. All cuts below are zero-based native canonical-text
instruction indices, including register declarations. The packing report uses
one-based source lines; its convention is retained in the guard evidence.

The executed records are:

- `inverse_cubic.py` and `inverse_cubic_receipt.json`: the exact cubic identity,
  finite dual degree obstructions, physical construction, composition with the
  24 earlier replacements, complete all-input/all-record verification, and
  exact expected paid counts.
- `inverse_carry_recurrence.py` and `inverse_carry_recurrence_v2.json`: the
  four source-bound carry identities, displayed degree-six observer, and
  three-element carry operator semigroup. The revised runner pins the runtime
  and records imported project Python/checker hashes. The previous runner and
  receipt remain preserved as version-one research artifacts.
- `inverse_peak_guards.py` and `inverse_peak_guards.json`: reconstruction of
  the original 24-region composition, exact correlated guard expectations at
  all 285 retained width peaks, and the scoped cost obstruction.

No original source archive, retained candidate or independent checker was
edited. The 166-file release integrity check passed before this investigation.
These are executed exact Python checks and written implications, not new Lean
declarations, an organizer replay of the new candidate, or a Kaggle result.

## 1. The first failed quadratic quotient has an exact cubic solution

At source cut 6138, the layer starts with `CCX q23 q25 q35`. Its clean temporary
target is q35. The source then mixes the result into the retained coordinates
and measures the previous carry q24 into live record b260. The earlier
quadratic-language attempt stopped here.

The extracted value map, after identifying the old carry slot with the new
output slot, has the form

\[
F(x)=Ax+v f(x),\qquad w=A^{-1}v=\mathtt{0x1800000},
\]

on the 35 coordinates other than the clean temporary. The direction w changes
q23 and q24 together. Define the invariant quotient coordinate and four other
live coordinates by

\[
r=q_{24}+q_{23},\quad a=q_8,\quad b=q_9,\quad c=q_{29},\quad s=q_{25}.
\]

All additions here are over F2. The preceding trajectory forces

\[
q_{24}=H=a+b+ab+ac+bc.
\]

Consequently the source product f=q23*q25 agrees with

\[
\boxed{g=s(r+H)=s\bigl[r+a+b+c+(a+c)(b+c)\bigr].}
\]

The second equality uses c²=c. Every variable in this expression is invariant
under the proposed update direction. The runner checks the identity on all
3,133,452 legal inputs, using the retained exact record-polynomial interpreter.
At this source cut the quantum coordinates contain no measurement-record
variables; `chart_at` checks that premise rather than assuming it.

### Reversible extension proof

Let pi be the quotient by the span of w. Since g depends only on pi(x),

\[
T(x)=x+w g(\pi x)
\]

is an involution on the entire ambient Boolean cube: pi(T(x))=pi(x), and
applying T twice XORs the same direction twice. Thus A*T is a permutation of
the ambient cube. On the reached chart g=f, so it has exactly the required
source value map. This is an explicit ambient reversible extension; no
irreversible assignment or implicit reset is being used.

### The minimum contextual degree is exactly three

A retained 170-input dual witness annihilates every constant, linear and
quadratic quotient monomial, while its parity on the target f is one. A
quadratic representative would have target parity zero by linearity, a
contradiction. The displayed cubic attains degree three, so three is the
minimum degree **for this specified quotient and its linear coordinates**.

The witness was discovered inside a deterministic 17,404-input sample, but
its rejection is exact: impossibility on that finite subset implies
impossibility on the complete domain. Successful identity acceptance uses
the full domain separately. The receipt retains the witness inputs and the
checked zero/one parity conditions, rather than labelling a failed optimizer
as a proof.

This result does not lower-bound arbitrary circuits or different nonlinear
encodings. It pinpoints the limitation of the earlier quadratic language.

### The quotient does not lose any legal input distinction

Complete enumeration finds 3,133,452 distinct reached 35-coordinate states
and 3,133,452 distinct quotient values. The quotient is injective on the
reached chart. Thus the quadratic obstruction is not an information-loss
obstruction. A quotient representative exists; the question is its physical
construction and price.

## 2. Physical realization preserves the live measurement history

After a CNOT exposes r on q24, use q24 itself as a dirty intermediate:

1. Add a+b+c into q24 and expose a+c and b+c on q8 and q9.
2. Apply `CCX q8 q9 q24`.
3. Apply `CCX q25 q24 q23`.
4. Undo the first Toffoli and the affine preparation.
5. Undo the quotient frame and apply the extracted affine output map.

The middle update adds exactly g to the required direction. The first and
third Toffolis restore the dirty intermediate. This takes three Toffolis,
compared with the source's one, and introduces no clean helper. The resulting
zero/value wire exchange lets the existing packer remove this local temporary
lifetime.

The original HMR is not silently deleted. The compiler obtains a fresh fair
record by `HMR q22 b2142` at the source entrance, where q22 is clean. At the
original transition it applies `Z q24 if b2142`, giving the exact original
branch phase (-1)^(m*q24). After the reversible value map it writes the saved
outcome into b260. Every later consumer of b260 therefore sees the intended
record. On this reached code the retained value map is injective, as proved
by the reversible extension, so the functional X-measurement has the stated
input-independent fair branch amplitude. This is the branch-map contract,
including phase, not merely equality of classical output samples.

The new interval is disjoint from the 24 earlier source-bound replacements.
Their original block hashes are checked before composition. The entire
result is independently checked after packing; local reasoning is not used
as a substitute for that gate.

## 3. Complete verification and the actual resource result

The unchanged composite checker accepts the complete new circuit over every
legal input and every padded raw measurement record. Its report binds the
native parser, exact record interpreter, exact phase checker, candidate bytes
and imported source versions. It checks input restoration, final scratch,
record independence and the prescribed exact dyadic phase interval.

The new packed circuit SHA-256 is
`a4a5dcb710af81dd5771428c61e1d3f602b9be54085a4e160b29bfef54779efe`.

| Quantity | Previous composition | New composition |
|---|---:|---:|
| Verified replacement regions | 24 | 25 |
| Physical qubits | 36 | 36 |
| Entries at the 36-qubit peak | 285 | 284 |
| Exact expected Toffoli-like count | 5733/4 = 1433.25 | 5741/4 = 1435.25 |
| Exact expected T-like count | 9/2 | 9/2 |
| Fine rotations | 33 | 33 |

The first remaining peak is the next carry. The new circuit therefore has
no global width saving and pays two extra unconditional Toffolis. At unchanged
phase synthesis price its exact expectation increases by 36*2=72 cost units.
That is a cost-model consequence, not a fresh sampled organizer measurement.
The compiler correctly marks `priced_improvement: false`.

The all-record ideal-gate certificate does not certify physical synthesis
noise or establish a new official competition score. No full organizer run
was spent on a candidate already known to have a worse charged expectation.

## 4. Four carries give a real degree-six observer without expanding it

After one source carry step, let a be its retained addend and s its updated
sum bit. If c is its prior carry, the next carry is

\[
\boxed{c'=a(1+s)+(1+a+s)c=(a+c)(a+s)+c.}
\]

To verify this directly, let b=a+s+c be the original other input. The usual
carry polynomial ab+ac+bc becomes the displayed expression after substitution.
The runner checks all eight scalar triples independently as well as the
actual complete-input trajectory.

Start with C=H from Section 1. Apply the recurrence successively to the source
pairs (q23,q25), (q10,q31), and (q11,q0). At each next cut the quotient observer
is the other product control times r+C. The complete source checks give:

| Source cut | Displayed ambient observer degree | Expanded ANF terms |
|---:|---:|---:|
| 6138 | 3 | 6 |
| 6147 | 4 | 18 |
| 6156 | 5 | 54 |
| 6165 | 6 | 162 |

These are exact degrees and term counts of the displayed polynomials. Their
restrictions to reached charts can have different representatives. The first
minimum contextual degree is proved to be three. Separate finite dual
witnesses of sizes 1620, 1680 and 1698 show that no cubic representative exists
in the next three specified quotients. They establish degree at least four
there, not minimum degrees five and six at the final two cuts.

The recurrence keeps the shared prefix C factored. Expanding it into 6, 18,
54 and 162 monomials discards that sharing. There is an exact connection to
operator words: with p=1+a+s and g=a(1+s), each carry step is c -> g+pc.
Because pg=0, only three maps occur:

\[
\{c\mapsto0,\ c\mapsto c,\ c\mapsto1\}.
\]

Their closed composition law is

\[
(p_2,g_2)\circ(p_1,g_1)=(p_2p_1,\ g_2+p_2g_1).
\]

This is the established generate/propagate/kill carry structure, recovered
and checked here on the actual source. It is a precise triadic operator
description. The retained source already exploits the one-product recurrence;
this continuation does not claim a new 162-to-one gate reduction. The remaining
opportunity is how a changed encoding can carry that history across several
steps and restore it more cheaply. The unrelated ABCABC circuit exponent
cannot be transferred merely because one observer has degree six.

## 5. Exact correlated guards reject independent local repair as the answer

`inverse_peak_guards.py` reconstructs the previous 24-region composition from
the pinned source and retained block manifests. It verifies its full text
hash, binds every peak to its actual instruction, and traces each classical
guard as a Boolean polynomial in independent padded HMR outcomes. The exact
probability calculation preserves correlations between record expressions.

| Probability of executing the peak | Number of peak entries |
|---:|---:|
| 1 | 262 |
| 1/2 | 21 |
| 1/4 | 1 |
| 3/4 | 1 |

Hence the expected executed peak count is

\[
262+21/2+1/4+3/4=547/2.
\]

A hypothetical independent replacement that adds two Toffolis under each
same source guard adds exactly **547 expected Toffolis**. The probability
calculation uses one explicit data input because these classical guards
depend only on records; it does not extrapolate data-dependent branch
probabilities from that sample.

At unchanged phase margin and fine rotations, reducing the retained inverse
from 36 to 35 qubits allows fewer than C/35 additional Toffoli-equivalents,
where C is its original equivalent-gate count. The retained sampled host
value gives approximately **47.72044117**. The small distinction between the
sampled and exact baseline gate expectations has no bearing on the large
gap to 547.

This excludes the specified independent same-guard repair strategy. It does
not exclude a whole-trajectory construction that changes predicates, shares
restoration, eliminates later repairs, or uses a different frame.

## Reproduction

Use Python 3.13 and the pinned official Kickmix binary. The complete checker
also queries installed-distribution metadata. For the recovered standalone
binary, the previously documented metadata-only `kickmix-0.1.dist-info`
directory supplies its observed version; no native code or checker is changed.
Every output path below must be new, and the compiler work directory empty.

```sh
python3.13 inverse_cubic.py --repo "$REPO" --source "$INVERSE" \
  --runtime "$RUNTIME" --metadata "$METADATA" \
  --work "$NEW_WORK" --output "$NEW_CUBIC_RECEIPT"

python3.13 inverse_carry_recurrence.py --repo "$REPO" --source "$INVERSE" \
  --runtime "$RUNTIME" --output "$NEW_RECURRENCE_RECEIPT"

python3.13 inverse_peak_guards.py --repo "$REPO" --source "$INVERSE" \
  --runtime "$RUNTIME" --output "$NEW_GUARD_RECEIPT"
```

The next qualifying implementation must reduce the complete accepted cost.
These results make that question narrower: information is retained by the
quotient, the first local extension exists, later local degree rises, and a
uniform independent repair is too expensive. A shared carry encoding must
be evaluated together with its live record phases and return path.
