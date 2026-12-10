# Independent review of paired returns and recurrence acquisition

Reviewer: dynamics/memory branch. This is a mathematical and implementation review, separate from the authors' exact checks. It does not substitute for formalization of the analytic theorems.

## 1. Paired-return theorem

Reviewed `paired_returns.md` and `paired_returns_checks.py`.

- **Noncommutative inverse ordering is correct.** With \(D_\delta=D-\delta^2K\), the identity
  \(D_\delta^{-1}-D^{-1}=D_\delta^{-1}(D-D_\delta)D^{-1}\)
  is valid without commuting \(D\) and \(K\). The displayed order in P1 follows exactly.
- **The hidden-source sign is correct.** The third row yields
  \(z=F^{-1}(g-\delta E^*y)\). The second row becomes
  \(D_\delta y=h-B^*x-\delta EF^{-1}g\), giving the positive hidden-input term in P2.
- **The positivity bound is correct.** Under \(D\succeq dI>0\), \(F\succeq fI>0\), and \(\delta^2\|E\|^2<df\), one has
  \(D_\delta\succeq(d-\delta^2\|E\|^2/f)I\). Combining the three inverse bounds with P1 gives precisely P3. The fact that its factored right side is not visibly self-adjoint does not invalidate the identity; the exact difference of inverse Hermitian matrices is self-adjoint.
- **The prime-power statement has the required unit premise.** If \(v_p(\delta)=k>0\), then \(1-\delta^2\) is a unit, including \(p=2\). The two valuations are exactly \(2k\) and \(k\). The text correctly states that the fixture assumes the known prime and is not a factoring acquisition algorithm.
- **Naming refinement requested.** The expression \(\delta BD_\delta^{-1}EF^{-1}\) transfers the hidden input into the reduced right-hand side. It is not the full input-to-state transfer unless followed by \(S_\delta^{-1}\). In scalar P4, the former is \(\delta/(1-\delta^2)\), while actual \(x/g\) for the stated \(A=2\) source is \(\delta/(1-2\delta^2)\). Both have valuation \(k\) when \(v_p(\delta)>0\). Parent was notified to rename the former or supply the final inverse explicitly.

The check script independently compares direct combined-interior Schur elimination with staged elimination for noncommuting finite matrices, and checks the source term against a full inverse. It keeps the arithmetic prime fixtures separate from acquisition. No flaw found in those acceptance conditions.

### A useful strengthening of the positive theorem

Under the positive assumptions, zero quadratic response coefficient implies exact transparency for this fixed block pattern:

\[
BD^{-1}EF^{-1}E^*D^{-1}B^*=0
\iff E^*D^{-1}B^*=0.
\]

Then

\[
D_\delta D^{-1}B^*=B^*,\qquad
D_\delta^{-1}B^*=D^{-1}B^*,
\]

so \(S_\delta=S_0\) at every admissible \(\delta\). Also
\(BD_\delta^{-1}EF^{-1}=0\). This is exact all-order closure of the paired excursion, not just cancellation of its first coefficient. It relies on positivity; an algebraic sum-of-squares argument cannot be imported unchanged into a finite field. A larger operation/port grammar can of course reveal new paths.

## 2. Recurrence source acquisition

Reviewed `acquisition/certified_recurrence.py`, `check_certified_recurrence.py`, and the recorded tests. The prose chapter was not yet present at review time.

- `propose_from_prefix` labels its result as a finite-prefix proposal. It does not certify true Hankel rank from a locally flat prefix.
- `certify_source` uses a supplied finite, explicit source of dimension \(n\). For a candidate order \(r\), its \(n+r\) source values check \(n\) consecutive terms of \(qA^kp(A)v\). Cayley–Hamilton makes that horizon sufficient for all subsequent scalar residuals. This accepts an observer-relative recurrence even when \(p(A)v\ne0\), which is correct and is explicitly tested.
- The reported first failed residual is also the earliest mismatch with the candidate continuation after its initial \(r\)-term window, because the earlier residuals vanish.
- `minimal_recurrence_from_dimension_bound` needs its externally justified dimension bound. Its all-zero shortcut checks the first bound-many values; that is valid under the same finite-source premise. The function does not claim the bound was learned from the prefix.
- The modular evaluator uses a monic recurrence polynomial and no divisions after conversion of rational coefficients. Rational denominators must be units modulo the target modulus; failed conversion must not be silently accepted.
- Repeated squaring is logarithmic in the index only as a count of fixed-size polynomial/ring operations. Expanded integer values can require a number of bits proportional to the index. The code records this separation and computes the \(10^{18}\)-step consequence modulo a stated modulus.
- At that index the implementation performs 59 squarings, with a 60-bit exponent, in addition to selected multiplications. This is consistent with the claimed \(O(\log k)\) arithmetic count.

The residual minimal-polynomial theorem should be stated as

\[
m_{\rm residual}=m/\gcd(m,p).
\]

The corrected product \(p\,m_{\rm residual}\) is an annihilator, equal to \(\operatorname{lcm}(p,m)\) for monic polynomials. It need not be the minimal annihilator unless \(p\mid m\). This distinction was sent to the acquisition author. The tested example uses a genuine factor and is valid.

No implementation defect was found in the reviewed source-conditioned horizon or modular-consequence routines. Their actual operation cost includes applying and reading the original source; finite rank alone is not a bound on those costs.
