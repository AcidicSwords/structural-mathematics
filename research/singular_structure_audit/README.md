# Singular Structure v3 — targeted mathematical audit

## Sources and scope
The source is `singular_structure_final_v3.zip` supplied by the user, SHA-256
`0c0e3e07c325abeb7f02d774d6f589fb5fb30341f6520facaec40fe9a0186bf7`.
All 21 listed manifest entries matched. Inspected THEORY.md, README.md,
verification/results.json, the Python implementations, and Lean declaration
coverage. No Lean or Lake executable was available; the full original
73-second test suite was not rerun. The reference results in the input are
reported results, not independently reproduced in full.
Compared the actual IG.01–10 theory archive and selected original CRC/RGM
handoff proofs (V5_FINAL_PROOFS.md, transport/ports/PROOFS.md,
transport/observable/PROOFS.md, transport/inverse/PROOFS.md,
RGM docs/REFINED_THEOREMS.md). Later historical editions were not all present;
their statements from earlier conversation are not a substitute for source audit.

## Finding A — exact counterexample to Python path-surgery admission
Source: `python/extensions.py`, `path_surgery_certificate`, Theorem 13.
Two states, one outgoing transition 0->1 at rate y^M, killing at 0 of
x^(M+1), killing at 1 of 1, reward at 0 of x*y^(M-1), detector at 0.
Then J=x*y^(M-1)/(x^(M+1)+y^M). For x=t^M, y=t^(M+1),
J=1/(2t) exactly. The two path choices would need a direct-path mass p
satisfying p <= 1/(M+1) and p >= 1/M. No such p exists.
For M=10^9, the supplied code returned certified=True, BOUNDED,
delta_lb=0.0 in this environment. LP outcome can vary with solver version;
the exact infeasibility and divergence do not. Retain the mathematical
path-surgery certificate, but accept only a checked exact feasible flow,
with exact inequalities and derived slack. Solver failure is unresolved
rather than a proof of divergence.

## Finding B — negative exponents and proof coverage
The source `Lead` accepts negative integer exponents. The
`chu_liu_edmonds_duals` routine drops negative singleton minimum costs:
for one state killed at t^(-1), it returns 0 instead of -1.
Either restrict inputs or normalize costs by subtracting each tail's
minimum outgoing weight. Every tree uses exactly one outgoing edge
per non-sink state, so add back the sum of these offsets; gaps are unchanged.
The signed gap theorem itself needs that qualification, not rejection.
Lean files are uncompiled. Local slack identities, block identities and
contraction step bounds do not alone formalize global termination,
optimality, finite-range numerical enclosures or complexity.
GTH determinant identity is det(A)=q_k det(A_reduced), not determinant
invariance without the pivot accumulator.

## Finding C — no-monomial-pivot breaker is algorithm-specific
For the source `two_term_no_pivot_breaker(m,H)`, its two determinant
permutations give, with d=2^(m-1), the exact identity
D=(1-t^d)*[(1+t^H)^m-1+7t^H].
For H>0 this has leading term (m+7)t^H. The residual (1+u)^m-1 can
be evaluated by shared positive residual exponentiation (R_(2k)=
2R_k+R_k^2, R_(k+1)=R_k+u+uR_k) in O(log m) arithmetic gates.
This does not solve arbitrary SDIT. It does show that the breaker
does not constitute a representation-independent obstruction.
Ten exact rational determinant comparisons against the supplied matrix passed.
For involution PSP=-S, only same-sign eigenspace blocks vanish.
Off-diagonal blocks can control the determinant, e.g. P=diag(1,-1),
S=[[0,1],[1,0]], det(S)=-1. Restrict the annihilation claim accordingly.

## Extension W — weighted nonlinear dissipation (written proof)
For positive equations L_i(t,x_i)=R_i(t,x) as in Theorem 16, let h_i>0,
p_i=min_(r in L_i) r*h_i and q_i=max_(beta in R_i) beta dot h.
Require d_i=p_i-q_i>0. This is an exact rational linear feasibility
condition after normalizing h_i>=1 and d_i>=1.
Let kappa=max_i q_i/p_i<1. Each L_i is strictly increasing from zero
to infinity for fixed t>0. Let G_t(x)_i be its unique positive inverse
at R_i(t,x). For lambda>=1, scaling x by lambda^h scales RHS by at most
lambda^q_i and LHS at lambda^(kappa*h_i) by at least
lambda^(kappa*p_i). Hence G_t(lambda^h x)<=lambda^(kappa*h) G_t(x).
Apply monotonicity and the same inequality with scaled-down input to
get contraction in max_i |log(x_i/y_i)|/h_i, a complete metric.
Unique positive fixed point follows. The tropical map has the same
weighted contraction because min/max are nonexpansive and all slopes
are bounded in this norm. At its unique fixed point, select active
terms; the linear system is nonsingular by weighted strict dominance.
For rational data the solution is rational. This proves exact existence
and uniqueness; the source's 50-iteration policy heuristic is not a
general finite-step complexity theorem.

On tight terms at nu, the amplitude map has the same contraction.
Choose a positive rational candidate a. Let L0_i and R0_i be the tight
normalized sums at a; let ell_i(t),r_i(t) be certified nonnegative upper
bounds on the remaining normalized terms (anchor 1 works for positive
exponent gaps). If Lambda>=1 satisfies
 Lambda^d_i >= max((R0_i+r_i(t))/L0_i,(L0_i+ell_i(t))/R0_i)
for every i, then a_i*t^nu_i*Lambda^(-h_i) and
a_i*t^nu_i*Lambda^(h_i) are respectively a sub- and supersolution.
The proof scales all LHS terms by at least p_i and all RHS terms by
at most q_i in the upper direction, and reverses these comparisons
in the lower direction. Monotonicity and contraction place the unique
root in the box. At exact leading amplitude, tails tend to zero and
Lambda tends to one; this proves the leading asymptotic relation.
Rational candidates require exact residuals or outward intervals,
not a claimed decimal convergence tolerance.

Example: x1=t^5+t*x2^8, x2^16=t^16+t^3*x1. Global degree test fails
(1<=8), h=(12,1), kappa=3/4, nu=(5,1/2).
The leading amplitude satisfies a1=1+a2^8=a2^16, giving
a2^8=(1+sqrt(5))/2. The replay checks six exact rational boxes.
This is a weighted-contraction specialization of known nonlinear
Perron-Frobenius machinery; publication novelty not established.
The critical boundary d_i=0 requires separate existence, stability,
branch and remainder analysis.

## Extension S — finite-scale spectral cluster certificate (written proof)
For a finite transient positive Laplacian A(t) with monomial rates,
D(t,z)=det(A(t)+z I)=sum c_(a,k) t^a z^k has nonnegative coefficients
by the directed matrix-tree theorem with extra killing z.
For a scale lambda, let alpha=min(a+lambda*k) and
P_lambda(zeta)=sum_(a+lambda*k=alpha)c_(a,k) zeta^k.
For |zeta|<=R and 0<t<=h, if g>0 is the least positive gap from alpha,
 |t^(-alpha)D(t,t^lambda*zeta)-P_lambda(zeta)|
 <= E (t/h)^g,
 E=h^(-alpha)D(h,R*h^lambda)-P_lambda(R).
This is the triangle inequality over nonnegative coefficient tails.
If all terms are tight, the remainder is zero.
For a contour in |zeta|<=R on which |P_lambda|>E(t/h)^g,
Rouche's theorem certifies the scaled characteristic root count,
including multiplicities, throughout the parameter interval. Repeated
roots can be enclosed as a cluster, not silently separated.
This combines GTH/second-gap with Newton-polygon and complex contour
certification; not a new proof of classical Newton-Puiseux theory.
GTH with extra killing, support oracle and interpolation of the degree
<=n exposed face offer a possible implicit algorithm. Cost of exact
face acquisition, gap acquisition for parallel killing edges, contour
verification and coefficient bit sizes must be accounted for.
Detector-visible poles require separate cancellation/quotient analysis;
non-normal transient growth is not bounded by eigenvalues alone.

Example A=[[t^2+t^5,-t^2],[-t^2,t^2+t^5]]:
scale 5: t^-7 D(t,t^5*z)=2(z+1)+t^3(z+1)^2.
scale 2: t^-4 D(t,t^2*z)=z(z+2)+2t^3(z+1)+t^6.
At t<=1/4, circle |z+1|=1/2 for scale 5 has tail <=25/256<1;
circle |z+2|=1/2 for scale 2 has tail <=449/4096<3/4.
Each contour contains one root. Exact coefficient identities and
inequalities replayed. No general proof-assistant verification claimed.

## Reproduce
Install numpy, scipy, sympy, mpmath in an isolated environment.
Run `python verify_findings.py /path/to/singular_structure_final_v3.zip`.
The replay is targeted, not a full suite or a fix of the input package.
`results.json` is the actual run. General mathematical proofs above are
written derivations; no claim of Lean validation or research novelty.
