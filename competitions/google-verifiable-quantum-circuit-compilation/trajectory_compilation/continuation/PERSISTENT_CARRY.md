# A persistent carry frame across four native inverse-square-root cuts

## Result and limits

The native interval `[6128,6172)` admits an exact replacement that keeps one
carry frame across four successive transitions. It never accesses `q35`,
preserves the original four measurement records and their phases, and uses
at most 35 physical slots within this interval. The interval has 23 untouched
spectator slots and an active-interface peak of 12, down from 13.

The complete candidate composes this replacement with the 24 previously
verified disjoint contractions. The retained lifetime packer reports **281
remaining entries at width 36, down from 285**. Complete width is still 36.
The replacement costs four additional unconditional Toffolis, compared with
the eight additional Toffolis a hypothetical two-extra-gate repair at each
of these four transitions would charge. Only the first such local cubic
repair has been constructed; this comparison does not assert three more
equally cheap local extensions.
It does not improve the complete charged expectation.

The producer is `persistent_carry.py`; the integrated final receipt is
`persistent_carry.json`. The successful first construction's receipt and
matching producer are retained as `prior/persistent_carry_run3.json` and
`prior/persistent_carry_run3.py`. The integrated independent review is
`persistent_carry_review_v2.json`.

## Protected interface

Indices are zero based in the canonical native text, including register
declarations. The protected source binary is `invsqrt.kmb`, SHA-256
`19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1`.
The half-open interval `[6128,6172)` is 44 instructions, with SHA-256
`b248d9564b78636ea9e2dda27311be880ed53f0fdc72b9785777d8851633d25a`
when its lines are joined with a final newline.

The eleven independent data inputs occupy
`q8,q9,q29,q23,q25,q10,q31,q11,q0,q34,q1`.
The premise is that `q24=q35=0` on entry. All other 23 slots are arbitrary
spectators. The result restores all required data and sum outputs, puts the
final carry in `q24`, leaves `q35=0`, and preserves records `b260` through
`b263`. The source interval is unconditional. The independent review checks
the clean-entry premise on the complete actual source chart, rather than
assuming it from the isolated local circuit.

The four old peak creations are at cuts 6138, 6147, 6156 and 6165. Their
record bits are subsequently live: dropping or relabelling these records is
not a valid local contraction. The replacement samples the same four bits
on a clean wire and applies their original carry-dependent phase signs.

## The reversible map

Write all additions below in the Boolean ring. Let

\[
 M(a,b,c)=ab+ac+bc.
\]

The in-place primitives have these exact gate schedules:

| Primitive | Gates in chronological order | Effect on a correctly paired input |
|---|---|---|
| `MAJ(a,b,c)` | `CX a b; CX a c; CCX b c a` | `(a,b,c)` becomes `(M(a,b,c),b+a,c+a)` |
| `UMA(a,b,c)` | `CCX b c a; CX a c; CX c b` | After `MAJ`, restores `a,c` and writes `a+b+c` in `b` |
| `TOP(a,b,c,o)` | `CX a b; CX a c; CX a o; CCX b c o; CX a c; CX c b` | Restores `a,c`, writes the sum in `b`, and XORs `M(a,b,c)` into `o` |

For the first identity,
`a+(b+a)(c+a)=ab+ac+bc`. For the second, the first Toffoli recovers `a`,
a CNOT recovers `c`, and the final CNOT gives the sum in `b`. The top identity
is `MAJ; copy carry to o; UMA`, with the two conjugated Toffolis replaced by
one. These are the standard MAJ/UMA ingredients of the Cuccaro–Draper–Kutin–
Moulton ripple-carry adder. The new work here is their source-bound use with
these existing measurement records and the complete continuation check;
no new general adder theorem is claimed. See [Cuccaro et al., 2004, Sections
2–3](https://arxiv.org/html/quant-ph/0410184v1).

Define the five source carries from the eleven entry bits:

\[
\begin{aligned}
C_0&=M(q8,q9,q29),\\
C_1&=M(q23,q25,C_0),\\
C_2&=M(q10,q31,C_1),\\
C_3&=M(q11,q0,C_2),\\
C_4&=M(q34,q1,C_3).
\end{aligned}
\]

Here the symbols on the right denote the entry values, not their later
physical contents. The native circuit writes the four sums in
`q25,q31,q0,q1`, the seed sum in `q29`, and `C4` in `q24`.
Its measurement contribution to the branch sign is exactly

\[
(-1)^{b260 C_0+b261 C_1+b262 C_2+b263 C_3}.
\]

The replacement is:

```text
HMR q24 b260; HMR q24 b261; HMR q24 b262; HMR q24 b263
MAJ(8,9,29)
Z q8  if b260; MAJ(23,25,8)
Z q23 if b261; MAJ(10,31,23)
Z q10 if b262; MAJ(11,0,10)
Z q11 if b263; TOP(34,1,11,24)
UMA(11,0,10)
UMA(10,31,23)
UMA(23,25,8)
inverse(MAJ(8,9,29))
CX q8 q29; CX q9 q29
```

`inverse(MAJ)` means the literal reversed three-gate schedule, not `UMA`.
During the forward traversal, each required carry is already available in
an addend wire when its conditional Z is applied. The reverse traversal
restores the addends and writes the source sums. The two final CNOTs write
the seed sum. All nonlinear carries are retained in the same reversible
frame until their remaining uses finish.

Both native and replacement branches contain four unconditional HMR sites,
so every padded record has the same amplitude normalization, `2^-2`.
Equality of the final basis map and its record-dependent sign therefore
gives equality of the complete local Kraus map for every record. Linearity
extends this statement to coherent superpositions on the admitted entry
subspace, including arbitrary entanglement with the spectator wires. The
independent review also confirms that each post-erasure data map is
injective on all 2,048 local inputs.

## Exact verification and complete resource result

The producer enumerates all `2^11` independent local data assignments and
all `2^4` raw records simultaneously: **32,768 exact branch comparisons**.
It compares all 36 final wire values, every written classical record and
the exact branch sign. Untouched spectators tensor with the identity.
The independent reviewer uses a separately written scalar-data executor
with four symbolic phase coefficients and checks the actual source entry
chart.

The final run also reconstructs the existing 24-replacement comparison
byte for byte: its packed binary SHA-256 is
`b9759f176ccb41affb00c4928b970374544659475fb036c47d6b514ccbd26d2b`.
The new composed packed binary is
`36386498d2529358f4740db01ffef7b9fdf7d18d8f7c8818968f0fd2cabb1d49`.

| Quantity | Retained 24-region comparison | Plus persistent carry region |
|---|---:|---:|
| Verified replacement regions | 24 | 25 |
| Complete physical width | 36 | 36 |
| Entries at width 36 | 285 | 281 |
| Exact expected CCX | 5503/4 = 1375.75 | 5519/4 = 1379.75 |
| Exact expected CCZ | 7/2 | 7/2 |
| Exact expected CSWAP | 54 | 54 |
| Exact expected Toffoli-like total | 5733/4 = 1433.25 | 5749/4 = 1437.25 |
| Exact expected T-like count | 9/2 | 9/2 |
| Fine rotations | 33 | 33 |

The complete composed candidate passes the unchanged composite exact
checker on **all 3,133,452 prescribed inputs** and **all `2^1533` padded raw
records** in the packed artifact. It restores the input, clears scratch,
has record-independent phase, and satisfies the exact required phase
inequalities. The diagnostic worst error ratio is unchanged,
`0.9988234117627144` at `x=484`. The unpacked single-region artifact exactly
matches the previously verified run3 bytes, whose unshortened syntax has
`2^1606` padded records; these record counts belong to different artifacts.

With the same phase synthesis charge, the current inverse cost model gives
an exact expectation increase of `36*4=144` cost units. This is a model
consequence of four extra unconditional Toffolis at unchanged width and
rotations, not a fresh sampled host run. A full organizer run was not
performed for a candidate already known to be more expensive. The exact
ideal-gate certificate makes no new synthesized-gate error or official
score claim.

## What the construction resolves and what it does not

The persistent frame halves the extra arithmetic for this four-step
repair relative to a uniform two-extra-gate-per-step budget: nine Toffolis
in the replacement versus five in the native interval, instead of that
hypothetical budget's `5+4*2=13`. This is a
physical schedule, with entry, exit and record costs included. It confirms
that cross-step reuse is available even when all record consumers survive.

It does not make restoration free. For this template with `n` transitions
after a three-bit seed, the native circuit uses `n+1` products. The
persistent schedule uses `2n+1`: one seed MAJ, `n-1` forward MAJs, one top
product, `n-1` reverse UMAs and one inverse seed MAJ. Its overhead is `n`,
not a constant entry/exit charge. Removing the reverse updates would leave
the data in a different frame at the interval boundary. This is an exact
count for this template, not a lower bound on all possible encodings.

The retained guard analysis gives 273.5 expected executed peaks over the
whole earlier composition. Extrapolating even one additional Toffoli per
such peak would greatly exceed the roughly 47.72 additional Toffoli-
equivalent allowance for a 36-to-35 width reduction at unchanged rotation
price. That extrapolation is only a cost obstruction to this rate of
repair; no global application of the present template was built. A
competitive next construction must absorb restoration in later arithmetic,
share more than one stage's repair, or alter the complete boundary frame
while preserving the protected outputs and records.

The degree-six recurrence evidence remains useful: it says what the next
observer needs without expanding the carry. The present result provides
one exact implementation of that retained state. Degree compression alone
does not imply a reduction in the paid circuit cost.

## Reproduction and evidence preservation

Run `persistent_carry.py` using Python 3.13, with `--repo`, `--source`,
`--runtime`, `--metadata`, `--work` and `--output` pointing to the checkout,
pinned native binary, runtime directory, runtime metadata directory, new
work directory and new receipt path respectively. Add `--whole-circuit`
for the complete domain-and-record certificate. To reproduce the final
composition, pass both retained receipts with repeated `--manifest`:

```text
trajectory_compilation/inverse/receipts/universal_contractions.json
trajectory_compilation/inverse/receipts/contextual_341.json
```

The receipt paths are relative to the competition directory. Supply
`--packer` to reuse the retained lifetime-packer binary; otherwise the
producer compiles the pinned `trajectory_compilation/frames/lifetime_pack.cc`
source with the system C++ compiler. The receipt binds both source and
binary. This run used binary SHA-256
`bf032af056d584d33725764be254224809f18351d0c14eee4be48834b9c3355c`.

The producer pins the native source, runtime, source interval and packer
source; binds imported repository checkers and both prior manifests;
verifies that every protected input remains byte-identical at exit; and
refuses an existing output directory or receipt. It writes the single
replacement, composed comparison, composed candidate and their packed
forms without altering the originals. The receipt's `start/end` fields
are inclusive for compatibility with the retained assembler; its explicit
`source_zero_based_half_open_interval` is `[6128,6172)`.

Final producer SHA-256:
`59b3aaf01dfbcc6cd809eac6c2b1ea8cab7152e8394fd1732a265f6f6a6c8968`.
Final receipt SHA-256:
`4ee0328b5584b7f3e72c72c1a68d1cff510f5b13a990fbe97e46d86c9687343c`.
