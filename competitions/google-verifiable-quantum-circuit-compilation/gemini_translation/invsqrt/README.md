# What survives the inverse-square-root proposal

The useful proposal is to optimize the representation consumed by the phase
observer, including the actual error intervals. The claimed new circuit and
resource frontier were not supplied with coefficients, a generator, complete
cleanup, or executable evidence. They are not an established improvement over
the current source, which already uses **36 qubits**, rather than the proposed
41–44 qubits.

This audit produces a concrete source-specific result: **none of the current
33 arbitrary rotations can be removed, or replaced by a Clifford/T angle, by
refitting the remaining angles while preserving their Boolean observation
functions.** The obstruction permits arbitrary real angles and a free global
phase. It is an exact finite certificate about this circuit's representation,
not a universal lower bound on inverse-square-root circuits or Toffoli count.

The source is the actual current public circuit in
`../../structure_transport/reference_inputs/invsqrt.kmb`, SHA-256
`4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09`.
No original competition artifact, earlier certificate, or source snapshot was
modified. No improved circuit or leaderboard score is claimed here.

## Exact obstruction from actual phase observations

On the all-zero measurement record, retain the circuit's Boolean computation
and write its phase, in turns, as

\[
g(x)=h(x)+\sum_{j=0}^{32}\alpha_j f_j(x)\pmod 1.
\]

Here each Boolean function `f_j(x)` is the value of the actual qubit at the
actual arbitrary-rotation site; `h(x)` is the contribution of the other fixed
phase gates. The zero record is a necessary branch of a circuit that must work
for every record. We do not infer a universal circuit statement from one
branch.

Suppose site `j` is deleted. Choose legal inputs `x_i` and integers `a_i` such
that

\[
\sum_i a_i=0,\qquad
\sum_i a_i f_k(x_i)=0\quad(k\ne j).
\]

Then **every** assignment of the remaining angles and every global phase must
obey

\[
\sum_i a_i g(x_i)\equiv \sum_i a_i h(x_i)\pmod1.
\]

The target phases lie in the intervals

\[
I_x=\left[(1-2^{-24})x^{-1/2},\ (1+2^{-24})x^{-1/2}\right].
\]

Taking the integer-weighted sum of these intervals gives a necessary interval
for the left side. If it contains no point of the fixed phase's congruence
class, no angle assignment can work. Replacing the deleted site by a
Clifford/T angle adds an integer multiple of one eighth of a turn to the
weighted relation. The retained certificates exclude even this larger
congruence class.

This is a linear-relation obstruction; the general argument is elementary
integer linear algebra, not a claimed new general theorem. The new result is
its checked instantiation on the current competition artifact.

### Checked result

`rotation_witnesses.json` contains the compact proof inputs.
`certify_rotation_obstructions.py` independently parses the pinned circuit,
replays the witness inputs, checks every integer feature relation, and encloses
the target intervals using 192-bit integer square roots. Its decision uses
integer and rational arithmetic, including interval exclusion modulo one turn
and modulo one eighth of a turn. It does not consume the discovery matrix or
trust the numerical LP output.

| Certificate type | Rotation sites | Inputs per certificate |
| --- | ---: | ---: |
| Equal remaining features on two actual inputs | 30 | 2 |
| Integer relation across actual inputs | 3 | 26 |
| Total | **33** | **133 distinct inputs overall** |

For example, omitting rotation 0 makes inputs **2,174,979** and **2,174,980**
indistinguishable to the other 32 arbitrary phase observations. Their required
phase intervals remain separated by more than `7.50e-11` turns after the fixed
phase contribution is accounted for. The exact integer inequality is in the
receipt; this decimal is only a diagnostic.

The three smallest rotations, sites 10, 16 and 27, have no such pair collision.
Their 26-input certificates are stronger than a pairwise identification test:
they detect a linear relation in the observation language. The integer
coefficients were discovered from LP duals and subsequently checked exactly.

The checker pins Kickmix 1.0.0 and its module SHA-256, the frozen evaluator,
the actual circuit, and the witness file. Deliberately wrong source hashes,
invalid domains, noninteger coefficients, duplicate inputs, broken global
balance, broken feature relations, incorrect deleted sites and nonseparating
intervals are refused. See `rotation_obstructions.json` for the executed
receipt. This is a Python certificate with the stated parser/evaluator trust
base, not a new Lean proof or an organizer-verifier run.

**What must change to seek a gain:** add or change the Boolean functions that
the arbitrary rotations observe, change the nonlinear arithmetic that exposes
them, or use a different phase representation. Retuning only the existing
angles cannot make any of these 33 sites cheap. This does not rule out reducing
Toffolis elsewhere, changing wire lifetimes, or a better full architecture.

## The numerical experiment that led to the certificate

`phase_refit.py` extracted all 33 observation functions from the actual circuit
on all **3,133,452 legal inputs**. It instrumented only the phase accumulator of
the separately frozen evaluator; it did not replace the circuit by a guessed
arithmetic model. The 64-bit feature words and numerical search arrays are
regenerable discovery data in ignored `scratch/`, not part of the certificate.

The unrestricted angle-refit LP improved the numerical minimum absolute phase
slack only from about `3589.065964` to `3589.068137` units of `2^-50` turns.
This is about `1.9e-18` turns and is not reported as a useful gain. The existing
source was already calibrated effectively. Removing any of the three smallest
rotations gave negative LP margins even with the other angles free. Those
numerical failures became the exact integer certificates above.

Angle calibration against actual input constraints is established competition
prior art. The public Apache-2.0 implementation in
[Acceleratorer's `src/invsqrt/calib.py`](https://github.com/Acceleratorer/quantum-circuit-compilation-clean/blob/884620713e9a074503f90b4435500b4d941f7817/src/invsqrt/calib.py)
describes a cutting-plane LP that maximizes minimum absolute slack and credits
its upstream authors. We did not count angle refitting as a novel algorithm.
SciPy's [HiGHS LP interface](https://docs.scipy.org/doc/scipy/reference/optimize.linprog-highs.html)
was used only for discovery, not for proof acceptance.

## Corrected mathematical statements

### 1. Loss of a bit requires a statement about the whole representation

If the complete retained representation maps both `x=2^21` and `x+1` to the
same phase, it cannot satisfy the required relative tolerance. Their acceptance
intervals are disjoint precisely when

\[
(x+1)(2^{24}-1)^2>x(2^{24}+1)^2.
\]

The optimal common relative error for this pair is

\[
\frac{\sqrt{x+1}-\sqrt{x}}{\sqrt{x+1}+\sqrt{x}}
\approx 2^{-23},
\]

rather than the stated `2^-22` bound. `audit_claims.py` checks **518,150** such
incompatible neighboring pairs in the actual domain using exact integers.

This does not prove that every linear multiplication operand needs 21 bits.
If another term or a different observation retains the discarded information,
the premise that the two inputs receive identical phases has not been shown.
The correct general question is whether the representation's fibers have
intersecting output-acceptance sets.

### 2. The intercept sign in bias absorption needs correction

Let the exact centered offset be `s`, the truncated offset be `z`, and write

\[
s=z+\mu+\eta,\qquad |\eta|\le\mu,
\quad \mu=(2^{-P_2}-2^{-21})/2.
\]

For `q(s)=c0+c1 s+c2 s²`, use

\[
\widetilde c_0=c_0-c_2\mu^2,\qquad
\widetilde c_1=c_1+2c_2\mu,\qquad
\widetilde q=\widetilde c_0+\widetilde c_1s+c_2z^2.
\]

The exact residual is

\[
\widetilde q-q=-c_2(2z\eta+\eta^2).
\]

The supplied positive sign in the intercept adds `2 c2 μ²` to this residual.
If `|z|<=h=2^(-d-1)`, the corrected formula gives

\[
|\widetilde q-q|\le |c_2|(2h\mu+\mu^2)
\le |c_2|(h2^{-P_2}+2^{-2P_2}/4).
\]

The algebra and all local 21-bit-grid offsets at the proposed depths 6 and 7
and precisions 16 and 17 are checked exactly. This repair alone is not a
measured approximation or circuit improvement; for those symmetric complete
grids the maximum absolute residuals of the two signs happen to coincide.

Taking a fixed subregister costs no gates, but physically erasing its address
bits is a different operation. Toggling its high bit implements the claimed
centering only with the specified two's-complement width. Variable-depth cells
and quantum exponent normalization also require an actual controlled circuit;
they do not become free merely because their classical indexing is simple.

### 3. Relative minimax uses weighted intervals

For fixed exact arithmetic `t(x)` and a proposed integer intercept `c`, define

\[
F_x=2^{P+k(x)}x^{-1/2}.
\]

The actual relative-accuracy condition is

\[
(1-\epsilon)F_x-t(x)\le c\le(1+\epsilon)F_x-t(x)
\quad\text{for every }x.
\]

Consequently an integer intercept exists exactly when

\[
\left\lceil\max_x[(1-\epsilon)F_x-t(x)]\right\rceil
\le
\left\lfloor\min_x[(1+\epsilon)F_x-t(x)]\right\rfloor.
\]

`integer_intercept_interval` implements this test with integer square roots,
including equality at boundaries. For `epsilon=p/q`, set
`A=2^(P+k)(q-p)`, `B=2^(P+k)(q+p)`, `D=q²x`. The allowed integer value
`N=c+t(x)` satisfies

\[
\operatorname{isqrt}(\lfloor(A^2-1)/D\rfloor)+1
\le N\le
\operatorname{isqrt}(\lfloor B^2/D\rfloor).
\]

Rounding the midpoint of the unweighted residual range optimizes a different
absolute-error objective. The audit gives an exact counterexample on two legal
inputs, **2,097,153 and 2,099,075**, in the same proposed depth-6, parity-1 cell:
the midpoint chooses intercept 0, while intercept 1 has strictly smaller
maximum relative error. This is a counterexample to the optimization formula,
not a new circuit benchmark. Approximation tolerance and the absolute slack
available for rotation synthesis must both be accounted for in a scored
implementation.

### 4. Phase splitting is exact; generic cleanup is not free

The identity `exp(2πi(a+b))=exp(2πia) exp(2πib)` is valid, including modulo-one
arithmetic. It can eliminate an accumulator when each term can be computed,
phased and cleaned with a favorable schedule. It does not itself price that
schedule, the quantum exponent-controlled phases, or scratch cleanup.

Measuring a computed bit `f(x)` in the X basis leaves a branch phase
`(-1)^(m f(x))`. For an AND of two available controls this can be corrected by
a classically controlled CZ, which is the well-known temporary-AND mechanism.
For a generic arithmetic output, the correction's implementation must still
be established. The primary reference is Gidney,
[Halving the cost of quantum addition](https://quantum-journal.org/papers/q-2018-06-18-74/).
Thus a count of forward ANDs is not automatically the Toffoli count of a clean,
reversible measured circuit.

## Reproduce

From this directory, with the frozen package's Python environment:

```bash
python certify_rotation_obstructions.py
python audit_claims.py
```

The exact obstruction replay needs Kickmix 1.0.0 and NumPy, already pinned by
the sibling package. It does **not** need SciPy. The mathematical claim audit
uses only the Python standard library.

Optional discovery:

```bash
python phase_refit.py extract
python phase_refit.py pairs --output rotation_pair_discovery.json
python phase_refit.py fit --output refit_absolute.json
python phase_refit.py fit --drop 10 --output refit_drop10.json
python phase_refit.py fit --drop 16 --output refit_drop16.json
python phase_refit.py fit --drop 27 --output refit_drop27.json
python assemble_witnesses.py
```

Exact replay and feature extraction used Python 3.12.16, NumPy 2.5.5 and
Kickmix 1.0.0. LP discovery used SciPy 1.17.0 and NumPy 2.3.5 from the available
primary runtime; each LP receipt records those actual versions. The competition virtual
environment did not itself contain SciPy; discovery added that runtime's
site-packages directory to `PYTHONPATH`. A new environment may install SciPy
separately. No installation is needed to replay the compact exact certificate.
Floating solver outputs may differ across versions; they are not the proof.
`assemble_witnesses.py` writes a new compact witness into `scratch/` by default.
In this run it reproduced the retained `rotation_witnesses.json` byte for byte.
