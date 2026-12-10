# Independent mathematical review receipt

**Reviewer:** parallel wave/transfer audit agent.  
**Review date:** 9 December 2026, America/Resolute.  
**Reviewed document:** adelic_connective.md, especially Sections 3–5, 6.1, and 7.  
**Result:** no substantive mathematical error found in the reviewed constructions. This is an independent mathematical reading, not kernel verification or an independent proof of the external conjecture claims.

## New characteristic-function construction: Section 6.1

The representation
\[
\varphi_a(t)=\prod_{j\ge1}
\left(ae^{it/3^j}+(1-a)e^{-it/3^j}\right),
\qquad 0\le a\le1,
\]
is exactly the characteristic function of
\[
S_\infty=\sum_{j\ge1}\xi_j3^{-j},
\qquad
\Pr(\xi_j=1)=a,\quad \Pr(\xi_j=-1)=1-a.
\]

I independently checked the following statements.

1. **Product and existence.** The random series converges absolutely with \(|S_\infty|\le1/2\). Independence gives the finite products, and bounded convergence gives the infinite product.
2. **Scale relation.**
   \[
   \varphi_a(t)=
   \left(ae^{it/3}+(1-a)e^{-it/3}\right)\varphi_a(t/3)
   \]
   follows by separating the first digit.
3. **Uniqueness.** Iterating this relation and using continuity at zero proves uniqueness. In fact, uniqueness holds among all functions continuous at zero with value one there that satisfy the relation; assuming the function is a characteristic function is sufficient but stronger than necessary.
4. **The discarded mean is retained.**
   \[
   \varphi_a'(0)=i\,\mathbb E S_\infty=i(a-\tfrac12).
   \]
   Differentiation is justified by the bounded support.
5. **Uniform bounded-frequency error.** Under the natural coupling,
   \[
   |S_\infty-S_N|\le\frac1{2\cdot3^N}.
   \]
   The Lipschitz estimate for the complex exponential therefore gives
   \[
   \sup_{|t|\le K}|\varphi_a(t)-\varphi_{a,N}(t)|
   \le\frac{K}{2\cdot3^N}.
   \]
   For \(K>0\), choosing
   \[
   N\ge\max\!\left(0,\left\lceil
   \log_3\frac{K}{2\varepsilon}
   \right\rceil\right)
   \]
   supplies the stated certificate.
6. **Recovery scope.** The full characteristic function uniquely determines the probability measure. The finite-window estimate concerns its stated frequency window; it does not by itself bound arbitrary observables with no regularity or frequency condition.

The word “wave” in this section denotes a characteristic function. The construction does not need, and should not acquire, an additional claim that this function is a finite-energy \(L^2(\mathbb R)\) state. No such claim is made in the reviewed section.

## Earlier arithmetic and global-lens review

The following constructions were checked independently by algebraic reasoning.

- The map \(C_{mn}\to C_n\), \((x,y)\mapsto(x^m,y)\), its differential pullback, and total ramification \(4(m-1)\) are correct.
- The Jacobian norm relation \(\pi_*\pi^*=[m]\), the old-factor/Prym isogeny decomposition, and Prym dimension \(n(m-1)\) are correct.
- The eigenvalues of the rotation automorphism on first cohomology are exactly the \(2n\)-th roots other than \(1,-1\), each once. The claimed full-dimensional cyclotomic CM algebra follows.
- The stated degree-four Frobenius polynomial factorization is algebraically consistent with the provided point counts and Newton identities. I did not rerun the separate finite-field enumeration.
- The projector \(e=m^{-1}\pi^*\pi_*\) is idempotent on rational Tate modules. Its integral denominator issue concerns the coefficient prime \(\ell\mid m\), distinct from the good-reduction prime \(p\).
- Rational adelic dilation, rational quadratic phase, and adelic Fourier transform preserve the theta functional under the stated standard character and self-dual measure normalizations.
- The \((5/3)^k\) example correctly transforms supports to \(3^k\mathbb Z_3\) and \(5^{-k}\mathbb Z_5\), whose combined local measures cancel the real width change. The admissible rational source set is exactly \((3/5)^k\mathbb Z\).
- The \(N=15\) CRT quadratic phase is correct. Under matching primal and frequency coordinates \(x=10x_3+6x_5\) and \(k=10k_3+6k_5\), the Fourier factors have frequencies \(2k_3,2k_5\). This is the dual-coordinate rescaling indicated in the document.

The earlier review recommended only normalization and typing clarifications: self-duality belongs to the Haar measure relative to a chosen nontrivial character; arithmetic and geometric Frobenius conventions must be distinguished; and Tate coefficient primes must be separated from reduction primes.

## Related exact checks

The separate waves_transfer_checks.py run completed **126 exact rational and symbolic checks**, recorded in waves_transfer_checks.json. These cover triangular transfer matrices, periodic-word traces and derivative denominators, stationary moments, isospectral models with different means, Schwarzian identities, displacement lenses, finite-energy Gaussian covariance, and the intertwining-residual identity.

Those checks verify finite algebraic instances. The infinite-dimensional conclusions in waves_transfer.md rely on the analytic proofs and bounds written there.

