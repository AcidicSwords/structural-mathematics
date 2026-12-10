# Independent review: source-certified acquisition and residual recurrences

## Review verdict

The written recurrence theorems and the exact reference implementation are sound under the hypotheses stated in the acquisition chapter. No substantive correction is required. In particular, the chapter keeps separate the finite-prefix proposal, the source-conditioned certificate, the minimal residual recurrence, and the possibly nonminimal completed recurrence. It also treats the Frobenius and deck formulas as rational projectors with distinct sufficient precision budgets, rather than asserting an integral splitting.

This review covers acquisition.md, certified_recurrence.py, and check_certified_recurrence.py. The supplied check suite was executed successfully. Additional independent algebraic checks are described below. The geometric Frobenius polynomial is an acquired premise of the previous arithmetic-tower calculation; these review checks do not independently reconstruct its finite-field point-count origin. The new Lean module's stated scope is narrower than the written algebraic theorem, and this review makes no claim of an additional independent Lean rebuild.

## 1. The residual-annihilator law retains exactly the right multiplicities

Let the original scalar behavior have annihilator ideal \((\mu)\) over the stated field, and let \(e_k=qA^kf(A)v\). The proof uses the correct equivalence

\[
p\in\operatorname{Ann}(e)
\iff pf\in(\mu)
\iff \mu\mid pf.
\]

Writing \(d=\gcd(\mu,f)\), the coprime factors \(\mu/d\) and \(f/d\) give

\[
\operatorname{Ann}(e)=(\mu/d).
\]

This is not merely an eigenvalue-removal assertion: a filter removes only its supplied multiplicity at a repeated factor. It also handles the zero behavior \(\mu=1\), and the zero filter has zero residual with annihilator generator \(1\).

The independent repeated-factor example used

\[
\mu=(x-2)^3(x-3)^2,\qquad
f=(x-2)^2(x-7).
\]

Its residual generator is \((x-2)(x-3)^2\), as claimed. Multiplying this generator by the monic filter gives

\[
f\,\frac{\mu}{\gcd(\mu,f)}
=\operatorname{lcm}(f,\mu)
=\mu(x-7),
\]

not \(\mu\). The chapter correctly retains the extra factor in a sufficient completed model and requires a separate minimality certificate before discarding it.

The field hypothesis matters. This gcd-ideal argument must not be transferred unchanged to a composite residue ring. The chapter instead transports a previously acquired monic recurrence by division-free polynomial remainder arithmetic, with explicit checks on any rational denominators.

## 2. The horizon certificate comes from the source, not a rank plateau

For an explicit source of dimension \(D\), the residual sequence is again a scalar output of the same source:

\[
e_k=qA^kw,\qquad w=f(A)v.
\]

Cayley–Hamilton therefore makes \(D\) consecutive zero residual values a valid all-future certificate. The required original transcript contains \(D+r\) values for a degree-\(r\) candidate. The implementation uses that source dimension and checks all \(D\) residuals. It does not infer the bound from a prefix of Hankel matrices.

The code's earliest-counterexample statement is also correct. If the first nonzero residual has index \(j\), all candidate predictions before \(j+r\) agree by induction; at that time the displayed source value is an actual discrepancy.

The delayed nilpotent block is a genuine finite source that defeats prefix-only inference. As an additional independent boundary test, nilpotent shifts of dimensions \(D=1,\ldots,15\) were paired with first-coordinate input and last-coordinate receiver. Their outputs are zero for exactly the first \(D-1\) times and then one. The zero-order proposal was rejected at time \(D-1\) in every case. This also shows why \(D-1\) zero tests alone cannot establish the general source-conditioned theorem.

The accepted example with a nonzero full-state filtered vector is useful: it verifies observable annihilation rather than unnecessarily requiring annihilation of all hidden coordinates. The known-dimension reconstruction routine likewise treats its bound as a caller-supplied premise.

## 3. The C4/C2 projector algebra is exact

With the previously acquired characteristic polynomial

\[
\chi_F(t)=f(t)g(t),\qquad
f(t)=t^2+3,\quad g(t)=t^4-2t^2+9,
\]

the Bézout identity

\[
g(t)-(t^2-5)f(t)=24
\]

gives the two complementary rational projectors written in the chapter. The factors are coprime and squarefree in characteristic zero. On the full Frobenius module their spectral sectors are therefore separated as stated.

The deck involution is additional geometric source information. Its old-sector action is \(+1\) and its new-sector action is \(-1\), so

\[
P_{\rm old}=\frac{I+\tau^*}{2},\qquad
g(F)=24P_{\rm old}=12(I+\tau^*).
\]

The characteristic polynomial alone would not identify a particular deck operator. The chapter supplies the map \(C_4\to C_2\) and the involution, rather than pretending that this geometry follows from finitely many moments.

An independent six-dimensional check used the direct sum of companion matrices for \(f\) and \(g\), with \(\tau^*=\operatorname{diag}(I_2,-I_4)\). It verified the Bézout identity, both rational projectors, their sum, idempotence and mutual annihilation, old-factor removal, and \(g(F)=12(I+\tau^*)\). This is a check of the algebra on a literal realization of the stated decomposition, not a substitute for the geometric identification of that decomposition.

The even-trace filter is consistent with the acquired factorization:

\[
\mu_{\rm even}=(x+3)(x^2-2x+9),\qquad
e_k=a_{k+1}+3a_k,
\]

with \(a_0,a_1,a_2,a_3=6,-2,-10,-146\), and residual \(16,-16,-176\). Thus \(e_{k+2}=2e_{k+1}-9e_k\). For an arbitrary receiver, some factors could already be invisible; the chapter's claim here concerns the full acquired Frobenius behavior and its trace receiver.

## 4. The binary precision comparison has the necessary qualifications

In an integral lattice basis, a polynomial with integer coefficients carries a matrix error divisible by \(2^M\) to an output error divisible by \(2^M\). Consequently:

- Evaluating \(g(F)/24\) from \(F\) known modulo \(2^{k+3}\) suffices for absolute output precision \(2^k\).
- Evaluating \((I+\tau^*)/2\) from \(\tau^*\) known modulo \(2^{k+1}\) suffices for the same precision.

These are sufficient budgets for the two displayed formulas, not lower bounds on every possible algorithm. The second formula is useful only when the extra source operator is acquired with its certified meaning. It does not make acquisition of that operator free.

Independent rational-matrix perturbation checks for \(k=1,\ldots,8\) confirmed both sufficient budgets. The conceptual proof is the integer-polynomial divisibility and the valuations \(v_2(24)=3\) and \(v_2(2)=1\).

A rational projector may be half-integral on the chosen Tate lattice. Its absolute precision is then understood in the rational \(2\)-adic endomorphism space. Neither formula proves that the old and new sectors split integrally. The chapter correctly notes that reduction modulo two merges \(f=(t+1)^2\) and \(g=(t+1)^4\), and explicitly declines that stronger conclusion.

## 5. Executed checks and output-cost scope

The supplied checker passed its 100 seeded residual-gcd checks and 63 independent modular evaluations. It reproduced

\[
h_{10^{18}}\bmod 1{,}000{,}000{,}007=757{,}426{,}027,
\]

with 83 polynomial products, including 59 squarings, for a 60-bit exponent. The independent checks in this review added the extraneous-factor lcm example, the literal six-dimensional projector realization, 15 sharp horizon counterexamples, and 16 sufficient precision-budget checks.

The chapter correctly distinguishes that modular consequence from writing the expanded integer: the latter has at least \(10^{18}+1\) binary digits. It also avoids the supplied unqualified fast-Berlekamp–Massey cost claim, arbitrary finite-prefix rank detection, and a universal acquisition bound based only on final rank.

The resulting extension is ready for integration with those stated premises and limits.
