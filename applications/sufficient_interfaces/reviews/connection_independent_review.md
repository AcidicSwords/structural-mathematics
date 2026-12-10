# Independent review of the connective return and dynamics extensions

## Reviewed scope and result

Reviewed `connective_overview.md`, `paired_returns.md`, `paired_returns_checks.py`, `dynamics/dynamics.md`, and `dynamics/dynamics_checks.py`, with particular attention to the hypotheses needed to transport conclusions between positive real operators, finite rings, forced dynamics, and physical reconstruction.

The paired-return algebra, source-transfer distinction, physical derivative metric, and exact forced-phase example are correct under their displayed assumptions. One substantive issue in the initial center/coboundary explanation was identified and repaired in the reviewed working text: a bounded coboundary exists trivially as the original center code, so a useful correction must be quantitatively small and must satisfy the decoder/port contract. The revised D7 now states these obligations explicitly. The Markov derivative description was also sharpened to its return-weighted first moment.

One minor hypothesis wording recommendation remains for final integration: if stating the Loewner comparison `S_delta <= S_0`, explicitly assume `A=A*`, or state the equivalent positive-semidefinite **difference** `S_0-S_delta >= 0`. The latter difference is Hermitian regardless of A because A cancels. This does not change any formula or example.

## 1. Paired excursions and all-order transparency

For

\[
H_\delta=\begin{pmatrix}A&B&0\\B^*&D&\delta E\\0&\delta E^*&F\end{pmatrix},
\qquad D_\delta=D-\delta^2EF^{-1}E^*,
\]

two-stage elimination gives exactly

\[
S_\delta=A-BD_\delta^{-1}B^*.
\]

The noncommutative resolvent identity has the displayed order:

\[
S_\delta-S_0
=-\delta^2BD_\delta^{-1}EF^{-1}E^*D^{-1}B^*.
\]

No unlicensed exchange of D and E occurs. The norm bound follows from the three inverse bounds and includes the necessary residual-resonance denominator.

Under positive D and F, the quadratic coefficient is the negative Gram matrix of

\[
F^{-1/2}E^*D^{-1}B^*.
\]

Thus its vanishing forces `E* D^-1 B*=0`, rather than only a zero scalar cancellation. This gives `D_delta^-1 B*=D^-1 B*` for every coupling with the requisite inverses. Both the boundary response correction and the hidden-source transfer vanish identically at every such coupling.

I independently checked a genuinely non-diagonal example:

\[
D=\begin{pmatrix}3&1\\1&2\end{pmatrix},
\quad B=(4,3),\quad E=(1,-1)^T,\quad F=5,\quad A=30.
\]

Here `E^T D^-1 B^T=0`, and symbolic elimination yields `S_delta=23` and zero hidden-source transfer. The equality persists at `delta=2`, where `D_delta` is invertible but indefinite. Positivity at the coefficient test justifies the zero-vector inference; positive definiteness at every subsequent coupling is not being smuggled into the identity.

The restriction to positive forms is essential. In addition to the paper's finite-field counterexample, the real indefinite choice `F=diag(1,-1)`, `E=(1,1)` has `E F^-1 E^T=0` but nonzero `E F^-1=(1,-1)`. The Gram-to-vector implication cannot be transported to an indefinite or finite-field setting.

## 2. Source forcing is not the solved output

For a general right-hand side `(f,h,g)`, the reduction is

\[
S_\delta x=f-BD_\delta^{-1}h
+\delta BD_\delta^{-1}EF^{-1}g.
\]

The final term is a transfer **into the reduced right-hand side**. The actual state output requires multiplication by `S_delta^-1`, when that inverse exists. The manuscript already distinguishes these quantities.

The scalar prime-power example is correct:

\[
S_\delta-S_0=-\frac{\delta^2}{1-\delta^2},
\qquad T_{g\to\mathrm{rhs}}=\frac{\delta}{1-\delta^2},
\qquad T_{g\to x}=\frac{\delta}{1-2\delta^2}.
\]

For `v_p(delta)=k>0`, all displayed denominators are units. The first expression has valuation `2k`; the latter two have valuation `k` and the same residue modulo `p^(2k)`. A gcd fixture using a known p illustrates information loss and is explicitly not promoted into an acquisition algorithm for an unknown factor.

## 3. The derivative metric is a distinct preserved consequence

For `G+sM` with positive block-diagonal capacitance M and symmetric positive conductance data, the identity

\[
Y'(s)=J_s^TMJ_s
\]

holds for real `s>=0`. It preserves the actual physical metric on the reconstructed state. The complex-frequency positive-real statement uses the conjugate quadratic form and was checked separately in the written derivation; it does not incorrectly identify a complex analytic derivative with `J_s* M J_s`.

An independent two-boundary/four-state exact source checked both the derivative identity and the full-source right-hand-side solve. Retaining only a static Schur value would not preserve capacitance, transient response, or arbitrary initial-state terms.

The Hamiltonian identity `-F'(E)=J_E*J_E` has the corresponding spectral sign, while the Markov generating derivative has a different interpretation: its `(i,j)` entry is the return-weighted first moment `E_i[tau; first return is j]`. If nonreturn has positive probability, an unconditional expected return time can be infinite even when this weighted derivative is finite. The revised dynamics table now states the weighted interpretation.

## 4. Phase reduction and the coboundary repair

The exact forced-cylinder example is correct. Its asymptotic phase is `Theta=theta-r^2/2`, and constant radial forcing gives

\[
\dot r=-\lambda r+\varepsilon,
\qquad \dot\Theta=\omega-\varepsilon r.
\]

Starting at `r=0`, the stated explicit solution has phase-error rate `-epsilon^2/lambda`, despite a fixed stable transverse Floquet multiplier. A stable omitted amplitude therefore does not guarantee a small uniform phase error. Retaining that amplitude yields an exact bilinear controlled state; the final circular phase decoder is nonlinear, which the text acknowledges.

The center/stable telescope in D7 is algebraically correct, but its initial prose treated existence of a bounded coboundary as a substantive additional certificate. In fact,

\[
P_cE=P_c(CL-TC)=(P_cC)L-T_c(P_cC),
\]

so `K=P_cC` always solves the equation under the stated boundedness assumptions. It can set the corrected code to zero, destroying the required observable.

The revised text repairs this by requiring a source-acquired bound

\[
\|K\|\le\kappa\|P_cE\|
\]

and by budgeting `d_c K` or proving an appropriate exact decoder compensation. Input and feedback ports must also remain valid. The resulting small-error estimate is now informative when the certified conditioning constant is controlled.

The scalar diagnostic `L=e^{i(omega+eta)}`, `T_c=e^{i omega}`, `C=1` shows why this matters: the local defect is `O(eta)`, but the only coboundary correction is `K=1`. The error becomes order one after sufficiently many steps. In finite dimensions a normalized Sylvester solve can certify the correction size, with the smallest nonzero singular value recording its conditioning.

The revised text also distinguishes bounded operator discrepancies under power-bounded L and T from literal secular drift on an unwrapped phase cover. The latter example lies outside the former power-bounded linear hypotheses.

## 5. What the connective overview may safely claim

The shared object is a sufficient response under a specified continuation grammar. The reviewed constructions support the following compositional gains:

- A newly admitted source port can reveal a direction erased by the boundary-to-boundary response.
- Positivity can turn finite Gram data into exact all-coupling transparency for the fixed block pattern.
- Finite-field and prime-power interpretations require literal residual and valuation data; positivity cannot be imported.
- Response derivatives preserve physical or timing information that an output value alone omits.
- A neutral component requires a source-certified correction or extra state if a small all-time error is requested.

These are model theorems. They do not establish biological parameter fits, arbitrary neuronal low rank, a continuum Yang–Mills gap, or efficient filter acquisition for every composite integer.

## Executed checks

Replayed successfully:

- `paired_returns_checks.py`: 52 exact block-source fixtures, 18 prime-power fixtures, five finite-field isotropic cases.
- `dynamics_checks.py`: 53 exact symbolic/rational checks.

Added and ran `connection_review_checks.py`, recorded in `connection_review_checks.json`, covering the non-diagonal all-order transparency example, a real-indefinite Gram counterexample, an independent two-port derivative/full-source check, and the trivial-coboundary diagnostic.

The computations supplement the manual argument audit; they do not replace the general proofs. This review did not edit the source chapters. The identified D7 and Markov clarifications were communicated to their authors and observed incorporated before completion of this review.
