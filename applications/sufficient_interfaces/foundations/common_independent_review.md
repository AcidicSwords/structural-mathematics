# Independent review of the spectral and determinantal translations

**Reviewer:** the common-translation subagent, independently of the root's determinantal/finite-moment derivations and the Yang–Mills subagent's spectral derivations.  
**Scope:** mathematical proof review and a separate exact-algebra implementation. This is not peer review of a continuum field theory or a claim to verify literature beyond the cited sources.

## 1. Overall judgment

The reviewed claims are sound with their stated scopes. The strongest executed gauge result is a theorem about the **full infinite-dimensional one-plaquette SU(2) class-function Hamiltonian**, not merely a seven-dimensional numerical truncation. The global continuum claim remains conditional on uniform physical return and residual estimates, as the chapter states.

The root's finite-moment ambiguity theorem, determinantal specialization theorem, commutator coercivity estimate, and probability-frame inequality are also sound. The different coefficient-system interpretations are essential: finite-field isotropy prevents the positive-Gram argument from being copied unchanged into arithmetic.

The independent script `common_independent_review_checks.py` passed **15 exact symbolic/rational checks**. In particular it recomputed the gauge endpoint inertia from leading determinants, independently of the author's LDL-pivot recurrence. This gives an additional check on the numerical certificate without pretending that finite computations replace the written infinite-tail proof.

## 2. Yang–Mills chapter

### Exact transfer return and finite witnesses

The Schur identity for \(qI-T\) has the correct signs. With \(qI-C>0\), the retained criterion

\[
A+B(qI-C)^{-1}B^*\preceq qI
\]

is equivalent to the full transfer bound. The lifted vector has residual component \(+(qI-C)^{-1}B^*x\), as used in the chapter.

The moment enclosure uses \(C\ge0\) and spectral commutation correctly. Its tail bound retains \(BC^NB^*\), which can be much smaller than a norm estimate based on the worst residual mode. The three-by-three example demonstrates a real improvement over the previous scalar block envelope.

The finite violating-vector formula is correct. If \(R_N(C)=\sum_{k<N}q^{-k-1}C^k\), then

\[
(qI-C)R_N=I-q^{-N}C^N.
\]

Substitution into the full quadratic form gives exactly the additional nonpositive term shown in the chapter. A failed upper enclosure alone is not treated as a counterexample; the lower test supplies an actual source-state witness.

### Self-energy derivative and relative excitation bound

For

\[
F(E)=A-EI-B(D-EI)^{-1}B^*,
\]

the derivative has the sign

\[
-F'(E)=I+B(D-EI)^{-2}B^*.
\]

It agrees with \(J_E^*J_E\) for the Hamiltonian lift \(J_Ex=(x,-(D-EI)^{-1}B^*x)\). The minus sign in the Hamiltonian lift differs from the transfer-threshold lift for a valid algebraic reason.

The relative gap theorem assumes \(E_0=\inf\operatorname{spec}\mathbb H\); it does not infer this from an arbitrary root of the reduced equation. Its positive one-dimensional kernel supplies a lifted eigenvector, so the minimum is attained and the ground eigenspace has dimension one. The derivative bound preserves positivity of the second reduced eigenvalue at \(E_0+m\), while the old kernel direction becomes strictly negative. Since the residual block is strictly positive there, Schur inertia gives exactly one state below the threshold and excludes an eigenvalue at it. The stated strict excitation bound follows.

This is a relative theorem, not an algorithm that independently computes an unknown exact vacuum energy. The executed one-plaquette certificate uses the separate inertia-and-trial-state method and does not assume exact knowledge of \(E_0\).

### Infinite residual kinetic brackets

The inversion ordering in the finite-graph theorem is correct:

\[
K_Q-E\preceq D-E\preceq K_Q+v-E
\]

implies the reversed inverse inequalities. All three operators are strictly positive when \(E<\Lambda\), so no singular inversion is hidden.

Finite Peter–Weyl support of the Wilson multiplication operator makes \(QVP\) finitely supported in representation labels when \(P\) retains finitely many electric eigenspaces. Thus the bracket matrices can indeed be obtained from finitely many reached electric modes, even though the actual residual operator is infinite dimensional.

The fixed-source completeness estimate is also correct. The bracket width tends to zero as \(\Lambda\to\infty\), and

\[
F(E)^{-1}=P(H-EI)^{-1}P
\]

implies that every reduced eigenvalue stays at least \(\operatorname{dist}(E,\operatorname{spec}H)\) away from zero whenever the threshold is off the spectrum. This justifies eventual agreement of the endpoint inertias. It supplies no cutoff- or volume-uniform complexity guarantee, as the chapter explicitly notes.

### One-plaquette SU(2) certificate

The character fusion rule, Haar weight, and unitary map to the sine basis are consistent. The transformed kinetic operator is \(-d^2/d\theta^2-1\) with Dirichlet endpoints in the stated normalization. Absorbing the original graph's kinetic multiplicity into \(\kappa\) is consistent with calling this the one-plaquette gauge Hamiltonian.

For \(\kappa=1,\nu=10\), the omitted kinetic floor is \(63\), the Wilson potential is between \(0\) and \(40\), and at \(E=97/5\),

\[
250/209\le\sigma(E)\le250/109.
\]

The independent determinant calculation confirms exactly one negative pivot and no zero pivot at \(\sigma=0,250/209,250/109\). Bounding the whole residual return by this interval therefore controls the entire omitted character tail. The trial vector gives the independently recomputed Rayleigh quotient \(251484/30809\). Hence

\[
E_1-E_0>1731053/154045
\]

is valid for the full operator. This is a rigorous finite-source gauge example; neither a continuum four-dimensional mass gap nor an advantage over all existing spectral methods follows from it.

## 3. Determinantal frames and the probability inequality

The maximal-minor specialization statement uses only field rank. Its complex coercivity upgrade correctly uses Cauchy–Binet and positivity. The estimate \(\lambda_{\min}\ge\eta^2/L^{d-1}\) follows by bounding the other \(d-1\) eigenvalues by \(L\).

For the commutator example, direct symbolic multiplication confirms

\[
\|\mathcal M_{b,D}X\|_F^2
=4[1+b^2(D^2+1)]x^2+2z^2+2b^2(Dz-y)^2.
\]

Writing \(k=1+(D^2+1)b^2\) and \(\ell=2b^2/k\), the \((y,z)\) block minus \(\ell I\) has first diagonal entry \(2(D^2+1)b^4/k\) and determinant \(4b^4/k^2\), both nonnegative. The remaining weighted \(x\) bound follows from

\[
k^2-b^2=(D^2+1)^2b^4+(2D^2+1)b^2+1>0.
\]

Thus inequality (5) is valid, including its degenerate \(b=0\) limit. Independent modular elimination gives ranks two modulo \(11\) and three modulo \(23\) for \(b=55,D=2\); the gcd of all maximal minors with \(253\) is \(11\).

The finite-pattern covariance inequality uses event disjointness in the required place: the total probability multiplying the negative perturbation term is at most one. Lower probability bounds are applied only to positive matrix terms. The factor \(\theta^{-1}-1\) and the stated \(\theta=1/2\) specialization are correct.

For independent copies of a unitary transport, the relative-variance identity has the correct factor \(1/2\). The Gibbs probability floor follows from an actual bounded action oscillation relative to the specified reference law; it does not justify replacing the physical law by independently chosen transport patterns.

## 4. Root finite-moment completion chapter

The Lagrange reweighting proof preserves all correlations through the prescribed order exactly. The gapless model has no atom at one, preserving unique vacuum, while atoms tending to one produce arbitrarily small positive energies. The probe is cyclic, so the ambiguity is not merely an inaccessible direct-sum sector.

The static integral observer-module proposition correctly uses stabilization by length \(d-1\) over every field. The gcd of maximal nonzero rational-rank minors detects exactly the exceptional rank primes. Selecting powered operators or varying source-dependent tests can introduce new discriminating integers; the chapter correctly separates that acquisition from the existence of the fixed small representation.

## 5. Corrections requested and scope retained

- Fixed one missing `\\qquad` in `common_structure.md` and regenerated its exact-check receipt.
- Reported several missing `\\quad`/`\\qquad` commands in the Yang–Mills chapter to its author for correction. These are rendering errors, not algebraic errors.
- Recommended specifying that a “positive residual lower bound” excludes spectral intervals only when it is coercivity of the actual spectral/tail quadratic form. A positive escape Gram residual alone detects an omitted direction.
- No substantive counterexample was found to the reviewed theorems under their explicit hypotheses.

## 6. Focused review of the Markov return translation

The entrywise definitions

\[
R=A+\sum_{n\ge0}BD^nC,\qquad
r=a+\sum_{n\ge0}BD^nd,\qquad
e=B\lim_{n\to\infty}D^n\mathbf1
\]

and conservation \(R\mathbf1+r+e=\mathbf1\) are correct. Each term is a probability of a disjoint first-return or first-absorption event, so a bounded full interior inverse is unnecessary. The minimum return duration is one original-chain step; self-loops on the retained set still cost one step. Consequently infinitely many retained returns cannot occur at a finite original time.

The least nonnegative solution \(u_K=\sum_{j\ge0}R^jr\), the half-line return probability, the defective return-time generating function, and its infinite derivative at the symmetric critical point are correct. For the critical interior, the partial Neumann sums have exact \(\ell^\infty\) norm \(M+1\): a state farther than \(M\) from zero survives every one of those steps. This directly exhibits the divergence hidden by a formal unrestricted inverse.

Two useful refinements were sent to the root:

1. Because \(K\) is finite, the certificate \(e=0\) and \(R^m\mathbf1\le q\mathbf1\), for some \(m\ge1,q<1\), is existentially **necessary and sufficient** for certain absorption from every retained state. Necessity follows from \(u_K=\mathbf1\), conservation, and \(R^n\mathbf1\to0\), with a common finite \(m\) chosen across the finitely many states. This does not make acquisition of the exact real-valued interface automatically computable.
2. Coverage of all starting states needs an additional statement. In general,
   \[
   u_I=\sum_{n\ge0}D^n(d+Cu_K).
   \]
   If \(u_K=\mathbf1\), then \(u_I=\mathbf1-h\), where \(h=\lim D^n\mathbf1\). Thus \(e=Bh=0\) need not prove absorption from an interior state unreachable from the retained boundary. An all-integer absorption theorem must prove \(h=0\) throughout its interior, or provide an adequate reachability argument.

These are completeness and scope refinements. No algebraic error was found in the retained-state theorem or its worked critical-walk example.
