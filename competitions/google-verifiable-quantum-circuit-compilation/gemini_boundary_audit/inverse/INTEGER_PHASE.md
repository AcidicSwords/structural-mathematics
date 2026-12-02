# Eight-bit roots and a quadratic integer phase

The claimed ten-bit lower limit for a degree-two inverse-square-root
approximation depends on the particular Taylor representation. Changing the
quadratic coefficients removes that restriction. The accompanying continuous
[approximation proof](approximation.md) supplies the mathematical reason. This
file supplies three **fully specified integer arithmetic maps**, and an
independent exact check of their phase on every legal competition input.

No complete reversible circuit is supplied here. These maps demonstrate that
the approximation boundary can be crossed with a different representation;
they do not establish a smaller total circuit. The distinction matters because
coefficient precision and temporary values also consume resources.

## 1. The representation and its exact integer implementation

For `1 <= x <= 3,133,452`, let

\[
s=\left\lfloor\frac{22-\operatorname{bitlength}(x)}2\right\rfloor,
\qquad n=4^s x\in[2^{20},2^{22}).
\]

Choose a root width `k`, put `a=22-2k`, and define

\[
r=\left\lfloor\sqrt{\lfloor n/2^a\rfloor}\right\rfloor,
\qquad R=n-2^a r^2,
\qquad u=\frac{R}{2^{a+1}r^2}.
\]

Then

\[
\frac1{\sqrt x}=\frac{2^{s-(11-k)}}r(1+2u)^{-1/2}.
\]

The exact range is

\[
2^{k-1}\le r<2^k,\qquad
0\le u<\frac1r+\frac1{2r^2}
\le h_k:=2^{-(k-1)}+2^{-(2k-1)}.
\]

The extra `1/(2r^2)` must be included. Using only `u <= 1/r` would omit part of
the top of each floor-root interval.

For fractional precisions `P,Q` and phase precision `L`, compute the following
integers. Every `round` means nearest integer with ties toward positive
infinity, including for negative values:

\[
\begin{aligned}
d&=\left\lfloor\frac{R2^{P-a-1}}r\right\rfloor,\\
U&=\left\lfloor\frac{d+\lfloor r/2\rfloor}r\right\rfloor,\\
V&=B+\left\lfloor\frac{CU+2^{P-1}}{2^P}\right\rfloor,\\
H&=A+\left\lfloor\frac{UV+2^{P-1}}{2^P}\right\rfloor,\\
p&=\operatorname{round}\left(\frac{H2^{L+s-(11-k)-Q}}r\right),
\qquad \theta(x)=\frac p{2^L}\pmod1.
\end{aligned}
\]

When the exponent in the final numerator is negative, its power of two is put
in the denominator before rounding. The first two divisions both use the same
`k`-bit divisor `r`; a squared divisor is not formed. The scalar root residual
still uses `r^2`, and its coherent implementation is a separate cost.

`U/2^P` approximates `u`. `H/2^Q` evaluates a fixed quadratic, with every
truncation included in the specification. There is no cubic or quartic runtime
stage and no input-indexed coefficient table.

## 2. The three concrete parameter sets

| Integer map | `k` | `P` | `Q` | `L` | `(A,B,C)` |
| --- | ---: | ---: | ---: | ---: | --- |
| `root9_phase35` | 9 | 27 | 30 | 35 | `(1073741819, -1073718940, 1594979306)` |
| `root8_phase36` | 8 | 30 | 32 | 36 | `(4294967138, -4294603703, 6318153055)` |
| `root8_phase35_weighted` | 8 | 31 | 35 | 35 | `(34359737221, -34356994308, 50568257590)` |

The first two sets round the coefficients of the rational quadratic

\[
\begin{aligned}
A_*&=1-5h^3/64+245h^4/1024,\\
B_*&=-1+45h^2/32-245h^3/64,\\
C_*&=3/2-15h/4+245h^2/32.
\end{aligned}
\]

Here `h=h_k`. This quadratic is the degree-two projection of the degree-four
Taylor polynomial in shifted Chebyshev coordinates. Higher-degree *analysis*
therefore produces a degree-two *evaluation*. The discarded components are
bounded in [the rational proof](approximation.md).

The third set adjusts only those three global coefficients to the actual
phase intervals and the final rounding budget. A floating linear program was
used to propose them; no solver output is trusted for acceptance. Their
standing is the independent exact finite-domain certificate. The continuous
bound for the first polynomial is not silently transferred to this different
polynomial. The discovery used a cutting-plane linear program for a weighted
absolute-error envelope, reserving half of the final phase lattice spacing
before quantization. It is a proposal method, not an optimality proof. The
three fixed integers above and the exact checker completely reproduce the
accepted map without rerunning a numerical optimizer.

## 3. What the exact replay establishes

The producer uses NumPy signed-integer arithmetic and a bit-by-bit integer root
algorithm. The independent checker does not import it. It uses Python
arbitrary-precision integers, `math.isqrt`, a separately written scalar
pipeline and an independently pinned coefficient table.

For each `x`, with `D=2^L` and `E=2^24`, acceptance is the pair of integer
inequalities

\[
[D(E-1)]^2\le p^2xE^2\le[D(E+1)]^2.
\]

Since `p>0`, these are exactly the desired real relative-error inequalities
for the selected positive lift of the phase. At `x=1`, the circuit would
observe this lift modulo one turn. The checker also applies the exact
nearest-target and floored-tolerance convention from the existing
[host-rounding contract](../../observer_compilation/inverse/README.md), checks
the complete phase-vector digest against the independent producer, and rejects
changed readouts.

The [executed exact receipt](integer_phase_audit.json) records every witness,
source digest and exact margin. The results are:

| Map | Legal inputs checked | Real and integer phase failures | Worst fraction of integer host tolerance | Fine binary phase positions |
| --- | ---: | ---: | ---: | ---: |
| Nine-bit root, 35-bit phase | 3,133,452 | 0 | about 0.56921 | 32 |
| Eight-bit root, 36-bit phase | 3,133,452 | 0 | about 0.84002 | 33 |
| Eight-bit root, weighted 35-bit phase | 3,133,452 | 0 | about 0.99394 | 32 |

The nine-bit map has substantially more synthesis margin. The weighted
eight-bit map spends almost all of its error allowance to keep the final
phase lattice at 35 bits. Preserving both results exposes that tradeoff rather
than calling the smallest divisor automatically best.

The residual budget is measured after every stated integer rounding. It is
not the ideal-polynomial remainder alone:

| Map | Exact minimum host phase margin, in units of `2^-64` turns | Margin witness `x` | Conditional fine-rotation charge |
| --- | ---: | ---: | ---: |
| Nine-bit root, 35-bit phase | 269,426,403 | 3,090,683 | 218.65748 |
| Eight-bit root, 36-bit phase | 99,755,398 | 3,109,425 | 232.31805 |
| Eight-bit root, weighted 35-bit phase | 3,781,162 | 3,109,663 | 246.23151 |

The last column evaluates the stated competition synthesis model
`M * (0.56*log2(1/epsilon)+5.3)/4` with
`epsilon = pi * margin_turns / M` and `M=L-3`. It is a numerical diagnostic
for the fine-rotation portion, conditional on those phase bits being
available; it includes no arithmetic or cleanup cost. In particular, the
32-position eight-bit map has a larger synthesis charge than the
33-position eight-bit map because its remaining error budget is much smaller.
No baseline synthesis comparison is asserted without matching the source's
actual observation functions and pricing convention.


## 4. What the numbers price, and what remains to construct

A binary phase word with denominator `2^L` has `L-3` positions below an eighth
turn. If that entire word is coherently available, those positions admit that
many fine `Z_POW` rotations. This statement does not supply the word or price
its computation and erasure. The checker gives a conditional rotation-synthesis
charge from the actual residual margin; it is not a complete circuit score.

The values in the concrete maps have these observed maximum widths:

| Map | Root | Residual | First quotient | `U` | `H` | Largest Horner product magnitude |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Nine-bit root | 9 | 14 | 28 | 20 | 30 | 50 |
| Eight-bit root, 36-bit phase | 8 | 15 | 31 | 24 | 32 | 56 |
| Eight-bit root, weighted 35-bit phase | 8 | 15 | 32 | 25 | 35 | 60 |

These are scalar value widths, not simultaneous live quantum-register counts.
For example, a 35-bit phase denominator is not a proof that the phase must be
stored in a 35-qubit register, and an eight-bit root does not prove a
35-qubit complete circuit. A streaming implementation may avoid retaining
large intermediate products. A naive reversible implementation may retain
more than these values. Both need an actual schedule.

A constant rounding bias also does not automatically cost zero Toffolis.
Adding one to three unknown bits sends the high bit `c` to `c XOR (a AND b)`;
X and CNOT alone cannot implement that nonlinear carry. A bias can be free
when injected into known constant bits or absorbed into an already required
arithmetic operation. The conditions must be checked at the insertion point.

The next implementation obligation is precise: build the two divisions that
form the residual coordinate, the quadratic evaluation, and the final division
and phase emission while restoring the original
input and clearing scratch, and preserve the branch-dependent phases of any
measurement cleanup. Compare the complete cost with the existing 36-qubit
circuit. The scalar results remove the claimed approximation barrier; they
leave reversible scheduling as the next constructive problem.

## Reproduction

From this directory:

```sh
python fixed_point.py
python check_fixed_point.py
```

The producer needs NumPy. The checker needs only the Python standard library.
The producer's floating ratios are diagnostics. All acceptance decisions,
normalization, roots, quotient rounding and hash comparisons are exact integer
operations. Neither program submits to Kaggle or runs the organizer's complete
register-and-phase verifier.
