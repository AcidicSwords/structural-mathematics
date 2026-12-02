# Moving inverse arithmetic into a cyclic remainder coordinate

The existing 95-qubit research circuit already applies the normalization exponent
after division, through a 26-bit cyclic quotient register. This note targets a
different stage: the earlier computation of the correction
\(T=\operatorname{round}(2^{22}R/m^2)\). The retained implementation obtains it
from two streamed divisions by \(m\), with 23 appended precision bits and two
flush steps. See the actual
[in-place generator](../../inverse_research/inplace_integer_dividend.py),
[cyclic quotient generator](../../inverse_research/ring_integer_dividend.py), and
[integer model](../../inverse_research/verify_integer_dividend.py).

Those are logical stream digits. The present pipeline already reuses its first
nineteen zero outputs and needs only six additional zero wires for this stream.
Eliminating the appended digits algebraically does not establish a saving of
23 physical qubits.

## Exact division identity

Let \(d\) be a positive odd integer, \(b\ge1\), and \(A\in\mathbb Z\).
Write \(A=dq+r\), with \(0\le r<d\). Since \(d\) is invertible modulo
\(2^b\),

\[
\left\lfloor\frac A d\right\rfloor\equiv
(A-r)d^{-1}\pmod{2^b}.
\]

This is the ordinary Euclidean division identity followed by reduction modulo a
power of two. It is not a new number-theoretic theorem. Its use here is to choose
the intermediate representation from the downstream phase requirement.

Equivalently, the observed quotient modulo \(2^b\) is unchanged under
\(A\mapsto A+td2^b\). Reducing the dividend merely modulo \(2^b\) is generally
invalid: \(A=0\) and \(A=4\) have the same residue modulo four, but division by
three yields quotient residues zero and one. The remainder is essential.

## Specialization to the existing root correction

The normalized input and root bin are

\[
2^{20}\le n<2^{22},\quad
q=\lfloor\sqrt{n/64}\rfloor,\quad
m=2q+1,\quad d=m^2,\quad R=16d-n.
\]

Here \(q\in\{128,\ldots,255\}\), so \(m\) is odd. The source's exact
round-to-nearest convention is

\[
T=\left\lfloor\frac{2^{22}R+(d-1)/2}{d}\right\rfloor.
\]

There are no half-integer ties because \(d\) is odd. Put

\[
c=(d-1)/2,\quad
\alpha=2^{22}\bmod d,\quad
r=(\alpha R+c)\bmod d,\quad
u=d^{-1}\bmod2^{20}.
\]

Since \(2^{22}R\) vanishes modulo \(2^{20}\), the extended dividend disappears
from the quotient residue:

\[
\boxed{\quad T\equiv(c-r)u\pmod{2^{20}}.\quad}
\]

The root-bin bounds are

\[
-32m-15\le R\le32m-16.
\]

They imply \(|T|<2^{19}\) throughout the 128 legal root bins, so the signed
20-bit lift of the boxed residue is exactly \(T\), not an approximation to it.
The remainder \(r<d\le511^2<2^{18}\) needs only eighteen binary coordinates.
For fixed \(m\), the admissible interval for \(R\) has fewer than \(d\)
integers, and \(\alpha\) is coprime to \(d\). Hence \(R\mapsto r\) is injective
on the actual bin. No legal input distinction is discarded by this change of
coordinates.

This supplies a well-defined reversible encoding candidate: keep the seven
variable root bits and encode the residual by eighteen bits. Together with the
four-bit normalization exponent, that boundary has 29 binary coordinates.
This is a size of a mathematical encoding, **not** the maximum qubit count of an
implemented circuit. Computing the variable-modulus map, returning the input,
and cleaning temporary data remain obligations.

## What must be cheaper for this to help

The current streamed implementation avoids a variable \(m^2\) register by using
two short divisions by \(m\). The remainder representation avoids materializing
the extended quotient during its first stage, but introduces two operations:

1. The affine permutation \(R\mapsto(\alpha R+c)\bmod m^2\), controlled by the
   existing root bits.
2. Multiplication by \((m^2)^{-1}\bmod2^{20}\) to expose the required parts of
   \(T\), followed by the existing nonlinear correction and phase continuation.

A general table for all root-residual pairs, or a new quantum register holding
every coefficient, would lose the intended benefit. The target is an in-place
permutation or a streamed continuation using the small root-controlled family.
Because \(m^2\equiv1\pmod8\), the inverse also has a finite exact expansion:

\[
m^2=1+8h,\qquad
(m^2)^{-1}\equiv\sum_{j=0}^{6}(-8h)^j\pmod{2^{20}},
\quad h=\frac{m^2-1}{8}.
\]

The seventh omitted term contains \(2^{21}\). This algebraic identity can supply
truncated products; it does not establish that evaluating those products costs
less than the present divisions. The measured compiler must decide that.

The selected public inverse remains the 36-qubit, 60,127.75587-cost circuit.
The independent cyclic research circuit costs 279,961.95487 at 95 qubits.
These numbers are retained in the
[current handoff](../../leaderboard_run/HANDOFF.md), not newly measured here.
No replacement is proposed for portfolio selection until a native implementation
has input restoration, all-record phase verification, and a lower host cost.

## Exact feasibility check

`check_winding.py` checks the remainder-coordinate formula on every legal raw
input, compares the resulting complete 36-bit phase numerator against the
retained `integer_phases(..., inplace=True, ring=True)` source function, and
checks the exact squared phase-accuracy predicate. It also verifies bin
injectivity, signed lifts, the finite inverse expansion, and a counterexample to
discarding the remainder. Its source bindings distinguish the inherited native
proof receipts from the new scalar equality check. It emits
`winding_audit.json`; it does not build or price a quantum circuit.

Run from the repository root, with NumPy available:

```sh
python competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/inverse/check_winding.py
```

The retained replay found identical full phase-vector hashes
`d1494b19f35eafc338ab58ce637ffb585815664737d03699757aed9c663bcae3`
on all 3,133,452 raw inputs. The largest observed remainder was 261,099 and the
largest absolute correction was 523,201. These are exact scalar verification
results; native resource gains remain unverified.
