# A representation has to preserve the required distinctions

This note gives the mathematical bridge used in the executable experiments.
It applies the repo's [CO.01 observation contract](../../../math/OBSERVATION.md)
to concrete competition interfaces. The elementary arguments below are written
proofs; the attached finite certificates are executable checks. Neither is a
new Lean-verified theorem or a universal quantum complexity result.

## 1. Exact observations, tolerances, and continuations

Let `S` be the permitted input states, `r:S -> Z` a proposed representation, and
`A_s` the set of outputs the actual consumer accepts on input `s`. A decoder
`h:Z -> Y` using only this representation exists exactly when

\[
  \forall z\in r(S),\qquad \bigcap_{s:r(s)=z} A_s\ne\varnothing.
\]

Necessity follows because the single value `h(z)` must satisfy every obligation
in its fiber. Conversely choose one accepted value from each nonempty
intersection. For a finite problem this is a finite construction; in the
unrestricted set-theoretic statement it uses the corresponding choice
principle. It gives existence, not an inexpensive algorithm for that choice.
For exact observations `A_s={o(s)}`, the condition is simply that `o` is constant
on every fiber. When the consumer may perform future actions, replace `o` by
its entire allowed continuation behavior, as CO.01 requires.

A tolerance ball is generally not an equivalence class: being within epsilon
is not transitive. Thus approximate compilation should retain its acceptance
sets or error budget, rather than quotienting by an informal notion of
"approximately the same." Nor does a small state representation by itself
bound the cost of the decoder or reversible cleanup.

For the inverse-square-root task, the accepted phase at input `x`, measured in
turns, belongs to

\[
 A_x=\left[\frac{1-2^{-24}}{\sqrt{x}},
             \frac{1+2^{-24}}{\sqrt{x}}\right]\pmod 1.
\]

The relevant input set is the actual finite set `1..3,133,452`. If a proposed
encoding identifies two inputs whose accepted arcs are disjoint, no choice of
coefficients or output implementation can repair that encoding. Deleting a
bit from one operand does not prove this identification if another part of the
computation still carries the distinction.

## 2. Linear phase languages have stronger exact obstructions

Suppose a fixed reversible computation exposes Boolean features `phi_j(x)` and
implements the phase

\[
 \psi(x)=q(x)+\sum_j \theta_j\phi_j(x)+\gamma\pmod 1,
\]

where `q` is the contribution of other fixed gates, angles `theta_j` may be any
real numbers, and `gamma` is an optional free global phase. Choose actual input
points `x_i` and integers `v_i` such that

\[
 \sum_i v_i\phi_j(x_i)=0\quad\text{for all retained features }j,
 \qquad\sum_i v_i=0.
\]

Then every possible reassignment of the retained angles satisfies

\[
 \sum_i v_i\psi(x_i)=\sum_i v_i q(x_i)\pmod1.
\]

Let `[l_i,u_i]` enclose the accepted real phase interval at `x_i`. Its signed
linear combination has endpoints

\[
 L=\sum_{v_i>0}v_i l_i+\sum_{v_i<0}v_i u_i,\qquad
 U=\sum_{v_i>0}v_i u_i+\sum_{v_i<0}v_i l_i.
\]

If `[L-sum v_i q(x_i), U-sum v_i q(x_i)]` contains no integer, the whole
retained phase language is impossible on these inputs. This is an exact
obstruction for every real coefficient assignment, including modulo-one
wrapping. A failed numerical optimizer alone would not establish it.

`invsqrt/certify_rotation_obstructions.py` implements this argument. It
replays each witness input from the actual source circuit and encloses
`1/sqrt(x)` with integer square roots. It supplies a certificate for deleting
each of the source's 33 arbitrary-rotation sites: 30 two-input witnesses and
three 26-input integer relations. The zero measurement record is enough for
an obstruction because any valid all-record implementation must pass that
branch too. Other phase gates remain fixed; new features, locations and
nonlinear operations are outside this certificate.

The retained witnesses satisfy a stronger separation: the interval excludes
every multiple of one eighth of a turn. A Clifford/T replacement angle at the
removed site contributes an integer multiple of one eighth to the weighted
relation. Thus none of the 33 sites can be changed to any Clifford/T angle
while only retuning the other 32 angles in this fixed observation language.
The argument still allows a free global phase.

## 3. A phase consumer can remove an entire output register

For a field trace pairing in the audited GF(8) basis,

\[
 \operatorname{Tr}(wq)=w_0q_0\oplus w_1q_2\oplus w_2q_1.
\]

When the required observation is the sign `(-1)^Tr(wq)` and both operands are
live, three CZ gates implement it. No Toffoli or output bit is necessary for
this final readout. A classical circuit that materializes the bit is solving
a stronger intermediate task. This is the useful part of the double-trace
proposal, independently verified on every pair in GF(4096).

The same principle applies to any fixed GF(2)-bilinear pairing `a^T M b`.
Every nonzero coefficient contributes a CZ between the two operand wires.
If an operand is a newly computed nonlinear function, its construction and
cleanup still count. Measuring `f(x)` in the X basis leaves the record-dependent
phase `(-1)^(m f(x))`; the values retained at that time must support its repair.
This is why a forward AND count is not automatically a clean circuit cost.

The direct connection to tensor methods is typed and specific: a cubic
Boolean phase is a tensor over GF(2), and a valid decomposition can define a
CCZ circuit with its linear coordinate changes. This has established prior
art in [Khoruzhii, Gelss and Pokutta (2026)](https://arxiv.org/abs/2602.15285v2).
The repo's signed tensor identities over other fields do not by themselves
give a Toffoli count for a measured, reversible program.

## 4. Chemistry has two different representations to preserve

For each group the coefficient matrix `A=[W;h]` describes sum-of-squares
copies. Orthogonal right actions preserve `A A^T`, which simultaneously
preserves the two-body tensor, absorbed one-body term and square-offset
norm. The scored column one-norm can change. This gives a lawful search
inside an invariant family, with an explicit objective rather than an
assumed gain. It is existing competition prior art.

`chemistry/covariance_certificate.py` checks that invariant, or bounds its
change, on the exact dyadic values actually serialized in an NPZ. A floating
claim that a matrix is orthogonal is not substituted for equality of the
serialized covariance.

Separately, the angle-loader circuits depend on the incoming word context.
Their valid state set includes a previous-word/current-word relation. A
generic XOR lookup-table compiler or a top-bit gauge canonicalization is not
automatically valid for that state set. The actual seven-bit family retains
more incoming-word information than the reviewed generic recovery tool
handles. Its refusal is evidence that the representation adapter needs a
stronger contract; it is not evidence that the current circuit is minimal.

The next useful optimization must preserve both interfaces: the mathematical
Hamiltonian consumed after angle decoding and the promised intermediate
states used by the loader. This is an operational instance of contextual
equivalence, with circuit cost measured after a valid implementation exists.

## Sources and scope

- Repo CO.01 and CO.03: `math/OBSERVATION.md`; existing formal status remains
  recorded in the core ledger.
- [Host paper](https://arxiv.org/html/2610.23832v2), especially the phase
  contract and chemistry equations 55–57 and 79–85.
- [Kickmix HMR and phase semantics](https://github.com/quantumlib/Qualtran/blob/main/docs/kickmix/kickmix_instructions.md).
- [Gidney, temporary logical AND](https://doi.org/10.22331/q-2018-06-18-74).
- [Existing DFTHC gauge/refit implementation](https://github.com/manwithacat/vqcc-tools/tree/cd4b30f6806b13096ab0d30946f38c8c9548dfa7/tools/dfthc-refit).

The new contribution of this package is the corrected application, actual
source binding, implemented checks and finite obstructions. No claim of a new
general theorem, accepted score improvement or globally minimum circuit is
made.
