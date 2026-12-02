# Lifting temporal phase relations from signs to Clifford phases

**Status:** a written finite-module lemma and an implemented search language.
This is not a new general algebra theorem, a Lean declaration, or a claimed
Toffoli improvement. The actual-circuit search receipts determine which, if
any, candidate targets the enlarged language can represent.

## The representation issue

Let `D` be the allowed complete trajectories of a fixed computation, including
the initial input and correlated measurement records. A wire at a particular
time gives a Boolean function `a_j : D -> {0,1}`. A physically available CZ at
that time gives a product function `b_j`. Functions at different times may
depend on the same input, but need not be simultaneously available as wires.

A sign-only search asks whether a target `f` is in the binary span of the
available Z and CZ functions. This omits the free Clifford S phase. Applying S
to `a` contributes `i^a`; applying Z or CZ to `b` contributes `i^(2b)`.
Therefore the correct enlarged finite language is the module

\[
M=\operatorname{im}_{\mathbb Z/4}A+
  2\operatorname{im}_{\mathbb F_2}B
   \subseteq (\mathbb Z/4)^D,
\]

where columns of `A` are available single-wire Boolean observations and
columns of `B` are available sign observations. A sign correction `(-1)^f`
has a representative in this language exactly when `2f` belongs to `M`.
The target expression must also respect measurement-record availability,
guard lifetimes and the state/output interface of the removed region.

This is an application of the repository's observation contract: choose the
actual observation ring and actual admissible implementations before deriving
an obstruction. A binary rank calculation cannot reject every Clifford phase
implementation when the observation ring is `Z/4`.

## An exact carry-generator characterization

Write `A_0` for `A` reduced modulo two. Let `k_1,...,k_s` be any binary basis of
`ker(A_0)`. Lift each basis vector to its zero/one integer vector `hat(k_l)`.
The vector `A hat(k_l)` is pointwise even, so define

\[
h_l=\frac{A\widehat{k_l}}{2}\pmod 2.
\]

Then

\[
\boxed{\quad
2f\in M
\iff
f\in\operatorname{span}_{\mathbb F_2}
\bigl(\operatorname{columns}(A_0),\operatorname{columns}(B),h_1,\ldots,h_s\bigr).
\quad}
\]

**Proof.** Suppose `2f = A c + 2B d` modulo four. Write
`c = hat(k) + 2z`, where `k` is its coefficientwise binary residue. Reducing
the equation modulo two gives `A_0 k = 0`. Write
`k = XOR_l epsilon_l k_l`. For an integer vector `v`,

\[
\widehat{k}=\sum_l\epsilon_l\widehat{k_l}-2v.
\]

Multiplication by `A`, division by two and reduction modulo two give

\[
\frac{A\widehat{k}}2
 =\sum_l\epsilon_l h_l-A_0v\pmod2.
\]

Thus `f` belongs to the displayed binary span. Conversely, a column of `A_0`
is realized by twice its S column, a column of `B` by its even generator,
and `h_l` by the S-column combination `A hat(k_l)`. Summing these witnesses
realizes every element of that span. This also covers empty matrices, zero
generators, dependent observations and the zero target. No division by two
inside `Z/4` is assumed; division is performed only on an explicitly even
integer lift. Different integer lifts of the coefficient vectors change `h_l` by `im(A_0)`, already included
in the span. QED.

## Why different times matter

For Boolean values, halving an even sum introduces binary carries. These
carries are quadratic expressions in the observations participating in the
relation. If all of those observations coexist at one cut and every pair is an
available CZ, the carries give no new directions beyond that complete local
quadratic language. When observations occur at different times, their cross
products need not be implementable by any one available CZ. S and inverse-S
operations placed at those actual times can nevertheless realize their carry
phase. This is the precise extra freedom tested by the temporal Z4 search.

The current 36-qubit artifact's searches produced carry-generated even pivots
during elimination: 9–10 in several bounded windows and 313 in the tested full
suffix. This statistic counts pivots when inserted. It does **not** establish
the final rank gain over the complete sign-only feature space, because a later
sign column could span an earlier carry pivot. The recorded searches did **not**
yield an accepted cheaper repair. The larger admitted language and an improved
circuit are separate claims.

## Exact arithmetic and guards

A `Z/4` function can be stored as Boolean bit planes `(a0,a1)`, representing
`a0 + 2a1`. Pointwise subtraction of `(b0,b1)` is

\[
(a_0,a_1)-(b_0,b_1)
 =\left(a_0\oplus b_0,\,
 a_1\oplus b_1\oplus((1\oplus a_0)b_0)\right).
\]

The final product is pointwise multiplication of Boolean **functions**. If
the functions use a symbolic measurement-record ANF, multiplying them must
preserve repeated-variable identities and correlations. Applying this borrow
formula separately to ANF coefficient slots would be unsound. The current
search avoids that mistake by using record-independent wire functions for
its odd columns, acquired with the all-record proposal tracer, and subsequently
checking every emitted full circuit with the immutable complete verifier.

A shared classical Boolean guard `c` factors pointwise:
`c (sum_j alpha_j a_j) = sum_j alpha_j (c a_j)` modulo four. It must be captured
only after it exists and retained until all uses finish. Separate record bits
cannot be substituted for repeated uses of the same guard. The physical S or
inverse-S instruction is Clifford; a quantum-controlled S is not admitted as
an unpriced odd column.

## Evidence and prior art

`temporal_z4.py` implements the finite module and coefficient witnesses.
`fit_temporal_z4.py` acquires a bounded language from the real 36-qubit circuit.
Its finite brute-force audit is a solver check, not the competitive benchmark.
The competitive tests use the downloaded, fingerprinted participant circuit;
the full input/record checker decides acceptance, never the proposal samples.

This builds on standard modules over finite rings, phase polynomials and
relational quantum optimization. See Amy and Lunderville, *Linear and non-linear
relational analyses for Quantum Program Optimization*, POPL 2025,
<https://doi.org/10.1145/3704873>. The repo's CO.01/CO.03 supplies the
observation/continuation discipline; it does not by itself supply a quantum
resource bound or a general efficient discovery algorithm. The time-dependent
feature space is acquired and priced explicitly here.
