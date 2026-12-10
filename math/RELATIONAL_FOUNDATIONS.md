# Relational Wave-Lens Calculus: Arithmetic Towers and Consequence-Preserving Representations

## Complete mathematical development — expanded with factoring, gauge spectra, and absorption

**Date:** 9 December 2026, America/Resolute.

This volume develops the supplied recursive polynomial geometry and Relational Wave-Lens Calculus into explicit maps, proofs, arithmetic constructions, and reproducible checks. It extends the prior structural-mathematics work on sufficient interfaces, lawful continuations, residual distinctions, and reconstruction.

The central positive result is an all-degree arithmetic tower \(C_n:y^2=1-x^{2n}\). Refinement preserves old Jacobian factors and introduces new Prym factors. Its complex multiplication yields character decompositions; finite Jacobi sums acquire Frobenius cycle products that force zeta polynomials and all extension-field point counts. The first dyadic step is computed independently by both character sums and exhaustive finite-field counts.

A second construction realizes the degree-four shell multiplier \(5/3\) as a compatible real, 3-adic, and 5-adic lens, with an exactly preserved theta consequence. A third gives a complete two-branch transfer model, exact moments, a characteristic-function wave, and quantitative approximation bounds. A fourth links cotangent composition, quadratic elimination, and rigorously oriented normalization.


The application extension adds a constructive observer-acquisition algorithm over composite rings, an exact Pell/Cayley factoring translation, a certified infinite-dimensional SU(2) one-plaquette spectral gap, and a stochastic return calculus that retains absorption and escape separately. Its central shared object is the response of omitted structure to retained observations. Parts IX–XV give the new proofs, executable certificates, and remaining source-uniformity obligations.

The proofs are derivations for this research program, using the established theories cited where needed. They are not claims of priority. The logical normalization and operator-word closure modules are kernel-checked in Lean; the analytic and arithmetic theorems have mathematical proofs and exact supporting computations, with their scope distinguished throughout. The inspected December number-theory release remains a collection of admitted statements.

Several formulas in the supplied paste were absent or damaged. Replacement formulas in this volume are defined and derived explicitly; they are not presented as a recovered verbatim transcription.

### Contents

1. Relational foundations and the precise meaning of a lawful lens.
2. Polynomial geometry, arithmetic curves, CM, and corrected obstructions.
3. Source-derived Frobenius acquisition, with exact finite-field certificates.
4. Global adelic lenses and a finite, normalizable chirp example.
5. Schwarzian waves, metaplectic covariance, transfer operators, and a complete stationary-law wave.
6. Cotangent composition, exact quadratic elimination, height transport, and normalization.
7. Connection to the existing corpus and the remaining acquisition problem.
8. Audit of the December release, all 41 files, and formal verification scope.
9. Source-acquired operator closure and exact cyclic spectral certificates.
10. Factoring through Pell tori, Cayley seeds, literal residuals, and prime-sensitive precision.
11. Gauge spectra through residual returns, including a full-tail SU(2) certificate.
12. Determinantal rank, coercive frames, and actual-measure probability certificates.
13. Finite-moment completions and the distinctions that a finite horizon cannot force.
14. Stochastic absorption and escape through an infinite residual interior.
15. Verification ledger, completion boundaries, and continuing quantitative targets.

All numbered theorems and propositions are local to their chapter. The archive also contains the original check scripts, Lean sources, and verification receipts.


---

# Part I. Relational foundations

## 1. What the combined framework can assert

The strongest conclusion supported by the new calculations is that recursive refinement need not lose arithmetic. It can preserve a previous arithmetic representation as an exact factor while acquiring additional arithmetic directions. The degree-four step of the proposed fractal supplies a particularly concrete example:

\[
C_4:y^2=1-x^8
\longrightarrow
C_2:y^2=1-x^4,
\qquad (x,y)\longmapsto(x^2,y).
\]

This is a morphism of algebraic curves defined over the rationals, not an identification based on the appearance of two drawings. It induces maps on differentials, periods, divisor classes, Jacobians, and good-prime Frobenius actions. The old information survives; the additional information can be named and measured.

Three further constructions make the wave-lens proposal concrete.

1. Rational shell dilation acts coherently at the real place and every finite prime. At degree four, the multiplier \(5/3\) retains both its \(3\)-adic and \(5\)-adic components. A theta observable is exactly invariant under the resulting global re-representation.
2. A two-branch transfer operator represents all exponentially many branch histories, has an explicitly computable Fredholm determinant, and admits controlled approximation. Its spectrum nevertheless fails to distinguish different stationary means. This gives both a constructive compression theorem and a precise certificate of what that compression omits.
3. A representation solves a problem when its retained data determine the requested consequence and the admissible alternatives are exhausted. This can happen through exact quotienting and optimization, as in a Schur complement. It does not require an invertible map that turns every original trajectory into a line.

The main change to RWLC is consequently a change in its mathematical specification. A lawful translation must state its domain, operators, observable, and residual information. Depending on the task, it may be an isomorphism, a covering with sheet data, a quotient sufficient for specified observations, an adjoint pullback, or an approximation with an error bound. These have different laws and should not share an unqualified claim of invertibility.

## 2. A precise common language: operators and consequences

### 2.0 The philosophical axioms as explicit modeling choices

The proposed philosophy becomes mathematically usable when each axiom supplies data that a theorem can use.

**Contrast.** A binary observation \(o:X\to\{0,1\}\) defines a distinction \(o^{-1}(1)\) and its complement \(o^{-1}(0)\), relative to the specified state space \(X\). A richer observer family determines which distinctions are available. This gives a precise operational meaning to co-definition without requiring a metaphysical claim that the mathematical objects zero and one cannot be defined separately.

**An internally infinite bounded frame.** On \((-1,1)\), the bijection

\[
\tau(t)=\operatorname{atanh}t
\]

pulls back the Euclidean metric on \(\mathbb R\) to

\[
ds^2=\frac{dt^2}{(1-t^2)^2}.
\]

Distances to both endpoints are infinite in this metric. The same interval with \(ds^2=dt^2\) has finite distance to its endpoints. Internal infinity is therefore a precise property of the chosen metric, not a consequence of boundedness alone.

**Local indistinguishability.** The polynomial and osculating-circle arcs have equal 3-jets and different 4-jets. A 3-jet observer merges them; a 4-jet observer separates them. Two real-analytic germs agreeing to every order coincide near the point, whereas smooth germs need not: the extension of \(e^{-1/t^2}\) by zero at \(t=0\) has every derivative zero there. The regularity class is part of the observer specification.

**A lawful lens.** Invertibility preserves reconstructability of the represented state, but it need not preserve a specified volume, lattice, norm, or computational cost. Each such preservation is an additional equation. A sufficient quotient can discard information while preserving the requested consequence; the proof identifies exactly which loss is permitted.

**An obstruction as information.** A failed proposed identity can supply a concrete residual, a nonzero commutator, a missing prime, or a counterexample. The algebraic defect \(CA-\bar AC\), for example, quantifies failure of compatibility. An unsuccessful search alone supplies no theorem that a desired representation is impossible.

Finally, coupling a path to its terminal consequence has an exact formulation: attach a terminal functional and propagate its covectors backward. This equips an existing trajectory with additional relational data. It does not require changing the usual mathematical definition of a path.

### 2.1 Operators, observations, and the coarsest sufficient quotient

Let \(V\) be a vector space, let \(A_j:V\to V\) be the allowed linear operations, and let \(Q\subset V^*\) be the requested linear observations. Define the space of observations after all allowed continuations by

\[
\mathcal O=\operatorname{span}
\{q\circ A_{j_m}\circ\cdots\circ A_{j_1}:
q\in Q,\ m\geq0\}.
\]

Define its annihilator

\[
N=\{v\in V:\ell(v)=0\text{ for every }\ell\in\mathcal O\}.
\]

### Proposition 2.1 — The smallest exact linear interface

Every allowed operation descends to \(V/N\). Every requested observation, after any allowed continuation, factors through \(V/N\). Moreover, if a linear compression \(C:V\to W\) preserves every such observation, then \(\ker C\subseteq N\).

**Proof.** For \(v\in N\), \(qA_w(A_jv)=0\), because \(qA_wA_j\) belongs to the defining family of observations. Thus \(A_jN\subseteq N\). The descended operator is \(\bar A_j[v]=[A_jv]\), and the descended observation is \(\bar q[v]=q(v)\). If \(Cv=0\), preservation implies that every allowed output agrees on \(v\) and \(0\); hence every member of \(\mathcal O\) vanishes on \(v\). Thus \(v\in N\). \(\square\)

For a finite-dimensional observer space, choose a basis \(\ell_1,\ldots,\ell_r\) and retain

\[
Cv=(\ell_1(v),\ldots,\ell_r(v)).
\]

The computation becomes an \(r\)-dimensional closed system. This is a theorem about sufficient representation. Constructing the basis from an implicitly presented source can still be costly; the theorem supplies no general complexity bound on that acquisition.

The exact same requirement appears in an intertwining diagram:

\[
CA_j=\bar A_jC,\qquad q=\bar q C.
\]

It is this diagram, together with the source conditions, that permits translation of the specified consequences back. A visual resemblance, a shared eigenvalue, or an equal scalar integral is not a substitute.

For nonlinear systems one uses equivalence under observations and continuations instead of a vector-space annihilator. For partial operations, their domains and definedness must also be observable: identifying states on which different operations are legal would destroy the interface.

### How the present constructions instantiate this principle

| Construction | Exact retained relation | Extra data that must remain available |
|---|---|---|
| Polynomial coordinate \(w=P(z)\) | Local analytic change of variables | Critical points, sheets, monodromy |
| Schwarzian transformation | Intertwining of second-order differential equations | Projective-connection correction and half-density branch |
| Metaplectic operation | Unitary covariance of canonical observables | Phase convention, function space, localization and precision |
| Curve covering \(C_{mn}\to C_n\) | Pullback and norm on arithmetic objects | New Prym directions, field of definition, bad primes |
| Adelic dilation | Compatible local changes of variables | Every nontrivial prime component |
| Transfer operator | Exact sum over all legal branch words | Observable coefficients, weights, operator domain, approximation tails |
| Quadratic elimination | Schur complement and an exact minimum | Feasibility, nullspaces, eliminated cost |
| Oriented rewriting | Consequence preservation | Well-founded rank and confluence if uniqueness is required |

An operator spectrum is one observer. It is not the collection of all possible observers. A finite jet is another observer. An arithmetic height is another. The user’s distinction between equivalence and indistinguishability is represented precisely by naming which observer family defines the quotient.



---

# Part II. Polynomial geometry and the arithmetic tower

**Scope.** This chapter works through the geometric and arithmetic claims in the supplied Gemini material. The results below are proved from explicit formulas unless identified as a cited theorem or finite computation. “Derived here” means established in this audit, not a claim of novelty in the literature. The accompanying Python script gives exact symbolic and integer checks; it is not a Lean proof.

The strongest constructive conclusion is that the claimed arithmetic boundary at degree three is not a boundary of the geometry's arithmetic. The inverted polynomial curves give an entire tower of algebraic curves, their Jacobians carry explicit complex multiplication, and refinement retains earlier arithmetic as a functorial factor while adding new directions. The bookkeeping needed to make this statement true is more informative than the proposed cutoff.

## 1. Conventions: four objects that must be distinguished

For an integer n≥2, put

\[
P_n(z)=z^n,\qquad
\mathcal E_n=\{z:|\Re z^n|<1,\ |\Im z^n|<1\}.
\]

The geometric network consists of four real algebraic level sets, \(\Re z^n=\pm1\) and \(\Im z^n=\pm1\). For fixed n this is a finite algebraic-curve arrangement. An infinite recursive union, or an iterated-function-system attractor, requires a further definition before it has a “fractal dimension.”

Its full necklace of osculating circles, a selected disjoint-circle reflection subgroup, a Hecke triangle group, and the arithmetic curve obtained from arc length are different constructions. Their connections must be given by maps or calculations. Equal-looking angles do not identify their groups.

Circle inversion in the circle \(|z|=r\) means

\[
I_r(z)=\frac{r^2}{\bar z}.
\]

It is antiholomorphic and fixes that circle pointwise. The holomorphic map \(z\mapsto r^2/z\) is its composition with conjugation. Their conjugation relations with rotations differ, although their radial effects agree. The Schwarzian discussion elsewhere applies to holomorphic Möbius maps, not directly to antiholomorphic circle inversion.

## 2. Exact local contact and global necklace geometry

### Proposition 2.1: the osculating contact is exactly fourth order

Near z=1 write the branch \(\Re z^n=1\) as \(z=x(y)+iy\). The implicit-function theorem applies because the x derivative at (1,0) is n. Symmetry gives an even analytic function. Substitution into \(\Re(x+iy)^n=1\) yields

\[
\begin{aligned}
x(y)=1&+\frac{n-1}{2}y^2
+\frac{(n-3)(n-1)(2n-1)}{24}y^4\\
&+\frac{(n-5)(n-1)(2n-1)(8n^2-23n+9)}{720}y^6+O(y^8).
\end{aligned}
\]

At the vertex the curvature magnitude is n−1, so the radius and outward center of its osculating circle are

\[
R_n=\frac1{n-1},\qquad c_n=1+R_n=\frac n{n-1}.
\]

The circle's left arc is

\[
x_{\rm osc}(y)=c_n-\sqrt{R_n^2-y^2}
=1+\frac{n-1}{2}y^2+\frac{(n-1)^3}{8}y^4+
\frac{(n-1)^5}{16}y^6+O(y^8).
\]

Consequently

\[
\boxed{x(y)-x_{\rm osc}(y)=
-\frac{n(n-1)(n+1)}{24}y^4
-\frac{n(n-2)(n-1)(n+1)(29n-17)}{720}y^6+O(y^8).}
\]

In particular the 3-jets agree and the 4-jets differ, for every n≥2. A trajectory assembled by switching between these arcs at the vertex can be C³ but not C⁴ in this parametrization. Each individual arc is analytic. This example establishes one finite indistinguishability order; it does not establish agreement to arbitrary finite order.

### Proposition 2.2: common orthogonal circle and permanent adjacent overlap

Rotation by a 4n-th root of unity sends the vertex at 1 to every other vertex. Thus the circle centers are \(c_n\zeta_{4n}^j\), with common radius R_n. A centered circle of radius r meets a radius-R circle with center-distance c orthogonally exactly when \(c^2=r^2+R^2\). Hence the common orthogonal circle is

\[
r_n=\sqrt{c_n^2-R_n^2}=\sqrt{\frac{n+1}{n-1}}.
\]

The largest radius reached by any osculating circle is

\[
c_n+R_n=\frac{n+1}{n-1}=:q_n=r_n^2.
\]

Adjacent centers have distance

\[
d_n=2c_n\sin\frac\pi{4n},\qquad
\frac{d_n}{2R_n}=n\sin\frac\pi{4n}<\frac\pi4<1.
\]

Therefore adjacent circles overlap at every finite degree. The obtuse crossing angle between their radii at an intersection is

\[
\vartheta_n=2\arcsin\left(n\sin\frac\pi{4n}\right),
\]

approaching \(2\arcsin(\pi/4)\approx103.515^\circ\). The other convention for the intersection angle gives its supplement. Both must not be confused with the angular spacing \(\pi/(2n)\) of the vertices.

### Proposition 2.3: the full necklace reflection group is non-discrete

The rotations generated by reflecting in two intersecting circles have twice their crossing angle. In the present arrangement,

\[
2\cos\vartheta_n=2-2n^2+2n^2\cos\frac\pi{2n}.
\]

Let \(\zeta=e^{\pi i/(2n)}\). The automorphism of \(\mathbb Q(\zeta)\) taking \(\zeta\) to \(\zeta^{2n-1}\) is valid because \(\gcd(2n-1,4n)=1\). It sends the displayed number to

\[
2-2n^2-2n^2\cos\frac\pi{2n}<-2.
\]

If \(\vartheta_n/\pi\) were rational, \(2\cos\vartheta_n\) would be a sum of a root of unity and its inverse, all of whose algebraic conjugates lie in [−2,2]. This is a contradiction. Thus \(\vartheta_n/\pi\) is irrational. The product of these two circle reflections is an infinite-order elliptic Möbius transformation. Powers approach the identity, so the group generated by the full necklace is not discrete.

This holds for **every n≥2**. It does not invalidate the disjoint four-cardinal-circle subgroup at n=2. It shows exactly why that subgroup must be selected rather than identified with the full necklace. It also prevents identifying the full necklace group with a discrete Hecke triangle group by angular resemblance.

## 3. Exclusion area, Catalan's constant, and a normalized Pell identity

### Proposition 3.1: area and asymptotics

In polar coordinates the boundary is

\[
r(\theta)=\max\{|\cos n\theta|,|\sin n\theta|\}^{-1/n}.
\]

Its minimum is 1 and maximum is \(2^{1/(2n)}\). Splitting into 8n congruent half-sectors gives

\[
\boxed{A_n=\operatorname{Area}(\mathcal E_n)=4\int_0^{\pi/4}(\cos u)^{-2/n}\,du.}
\]

The integrand decreases with n and tends to 1, so A_n decreases strictly to π. Put \(\ell(u)=-\log\cos u\). Taylor expansion on the bounded interval gives

\[
A_n=\pi+\frac{2\pi\log2-4G}{n}
+\frac8{n^2}\int_0^{\pi/4}\log^2\cos u\,du+O(n^{-3}),
\]

where

\[
G=\sum_{k\ge0}\frac{(-1)^k}{(2k+1)^2}=L(2,\chi_4)
\]

is Catalan's constant. The first correction is approximately 0.6913098038983282/n. This is an actual Dirichlet-L-value connection in the geometry, derived from

\[
\int_0^{\pi/4}\log\cos u\,du=-\frac\pi4\log2+\frac G2.
\]

A quantitative remainder after the first correction is

\[
0\le A_n-\pi-\frac{2\pi\log2-4G}{n}
\le\frac{8\,2^{1/n}}{n^2}\int_0^{\pi/4}\ell(u)^2\,du.
\]

Thus the asymptotic is uniform and controlled, not inferred from a table.

### Proposition 3.2: the n=2 Schottky–Pell–area identity

For n=2,

\[
A_2=4\int_0^{\pi/4}\sec u\,du=4\log(1+\sqrt2).
\]

Select the four cardinal osculating circles with centers 2,2i,−2,−2i and radius 1. Adjacent selected circles are disjoint, their center distance is \(2\sqrt2\), and their inversive distance is

\[
D=\frac{(2\sqrt2)^2-1^2-1^2}{2}=3.
\]

They are hyperbolic geodesics in the disk with boundary radius √3. The product of their reflections has translation length twice their hyperbolic separation:

\[
\ell=2\operatorname{arcosh}3=4\log(1+\sqrt2).
\]

Its determinant-normalized trace has absolute value 6. Independently define

\[
R=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad
L=\begin{pmatrix}1&0\\1&1\end{pmatrix},\quad
U=\begin{pmatrix}3&4\\2&3\end{pmatrix}.
\]

Then

\[
R^{-1}UR=L^2R^2=\begin{pmatrix}1&2\\2&5\end{pmatrix}.
\]

This is an exact integral conjugacy. Both matrices have eigenvalues \(3\pm2\sqrt2=(1\pm\sqrt2)^2\), so their modular closed geodesic has the same length

\[
\boxed{A_2=\ell(G_{\rm cardinal})=\ell(L^2R^2)=4\log(1+\sqrt2).}
\]

The Pell connection is concrete: U acts on x+y√2 by multiplication by 3+2√2, and its powers preserve \(x^2-2y^2\). All solutions with x>0 to \(x^2-2y^2=1\) are \(x+y\sqrt2=(3+2\sqrt2)^k\), k∈Z; an overall sign supplies the remaining solutions.

The identity is a normalized equality, not a scale-independent identity between arbitrary Euclidean area and hyperbolic length. Replacing the level ±1 by ±c multiplies Euclidean area by c for n=2, while scaling every circle conjugates its Möbius group and preserves hyperbolic length. The invariant formulation uses normalized area A₂(c)/c.

The purported 29-step example also needs a small exact repair: \(RLLRRL=\begin{pmatrix}10&7\\7&5\end{pmatrix}\) maps (1,1) to (17,12); its inverse maps (17,12) to **(1,1)**. It does not map that endpoint to (1,0). The number 29 is a Manhattan displacement, whereas the Euclidean displacement is √433. An invertible linear map of an endpoint does not turn every intermediate point of a curved staircase into a straight segment.

## 4. Covering spaces: a lawful detour preserves the lift data

The restriction \(z\mapsto z^n\) to \(\mathbb C^*\) is a degree-n covering. Its map on fundamental groups is

\[
(P_n)_*:\mathbb Z\longrightarrow\mathbb Z,\qquad k\longmapsto nk.
\]

Consequently a once-winding loop in the w-plane lifts to an **open** path unless n=1; its endpoint moves to the next sheet. A once-winding closed z-loop maps to a loop winding n times in w. Simply avoiding 0 does not prove that two curves have the same winding number. A homotopy avoiding 0 does.

There is nonetheless a precise detour construction. In the upper half w-plane take the three-segment path

\[
1\longrightarrow1+iV\longrightarrow-1+iV\longrightarrow-1,
\qquad V>0.
\]

Lift it with z(0)=1 and the continuous upper-half-plane argument. Its endpoint is \(e^{i\pi/n}\). It is homotopic relative to its endpoints to the corresponding unit-circle arc: the rectangle can be deformed to the upper semicircle without encountering 0, then lifted. Replacing this arc in a closed z-loop preserves the closed loop's winding class. The individual three-segment detour is not itself a loop and has no integer winding number.

The z-Euclidean lengths are

\[
L_{\rm leg}(n,V)=\frac1n\int_0^V(1+t^2)^{-(n-1)/(2n)}dt,
\]

\[
L_{\rm cross}(n,V)=\frac1n\int_{-1}^{1}(s^2+V^2)^{-(n-1)/(2n)}ds.
\]

For large V,

\[
L_{\rm leg}\sim V^{1/n},\qquad
L_{\rm cross}\sim\frac2n V^{1/n-1}.
\]

Thus the detour can be arbitrarily long while its crossing becomes arbitrarily narrow. In the **pullback flat metric** \(|dP_n|=n|z|^{n-1}|dz|\), its length instead equals the rectangle length 2V+2. The geometry is exact once the metric and sheet are named.

The flat metric has cone angle 2πn at z=0. The maps are locally invertible away from that point, but are globally n-to-one. A lossless representation retains the sheet or works on the covering surface.

## 5. Main positive extension: generalized lemniscates form an arithmetic tower

### Theorem 5.1: petal lengths are half-periods of explicit algebraic curves

Circle inversion takes \(\Re z^n=1\) to

\[
r^n=\cos n\theta,
\]

where the right-hand side is nonnegative. This curve has n petals. Including \(\Re z^n=-1\) produces 2n petals. A single petal runs over \(-\pi/(2n)\le\theta\le\pi/(2n)\). Since

\[
\frac{dr}{r}=-\tan(n\theta)d\theta,
\]

its arc length is

\[
\begin{aligned}
\mathcal L_n
&=\frac1n B\left(\frac1{2n},\frac12\right)\\
&=2\int_0^1\frac{dx}{\sqrt{1-x^{2n}}}.
\end{aligned}
\]

Let C_n be the smooth projective model over Q of

\[
\boxed{C_n:\ y^2=1-x^{2n}.}
\]

The degree-two map to the x-line branches at the 2n distinct roots of unity and not at infinity. Riemann–Hurwitz gives \(g(C_n)=n-1\). Its holomorphic differential basis is

\[
\omega_j=x^{j-1}\frac{dx}{y},\qquad j=1,\ldots,n-1.
\]

The closed real cycle travelling from −1 to 1 on the upper sheet and returning on the lower sheet has

\[
\oint\omega_1=4\int_0^1\frac{dx}{\sqrt{1-x^{2n}}}=2\mathcal L_n.
\]

Thus the petal length is **half an explicitly specified Abelian period**. This is more precise than identifying the positive real arc itself with a closed homology cycle.

For example \(\mathcal L_2=2.62205755429\), \(\mathcal L_3=2.42865064789\), \(\mathcal L_4=2.32718514244\), and \(\mathcal L_8=2.16820483818\). The values decrease to 2. The familiar lemniscate is the genus-one first case, followed by genuine higher-genus arithmetic curves.

### Theorem 5.2: multiplicative refinement preserves old arithmetic and adds a Prym factor

For integers m,n≥2 define

\[
\pi_{m,n}:C_{mn}\longrightarrow C_n,\qquad (x,y)\longmapsto(x^m,y).
\]

The equation verifies this is a morphism on affine charts, extending to a finite morphism of smooth projective curves. Its degree is m. It has ramification index m at each of the two points above x=0 and the two points above x=∞, and is unramified elsewhere in characteristic zero. The total ramification is therefore 4(m−1). Riemann–Hurwitz checks it exactly:

\[
2(mn-1)-2=m\bigl(2(n-1)-2\bigr)+4(m-1).
\]

Pullback of differential forms is explicit:

\[
\boxed{\pi_{m,n}^*\omega_j=m\omega_{mj}.}
\]

Let J_n=Jac(C_n), and let \(P_{m,n}\) be the identity component of the kernel of the norm map \(\pi_*:J_{mn}\to J_n\). Divisor pullback and pushforward give

\[
\pi_*\pi^*=[m].
\]

Thus pullback has finite kernel and norm is surjective. The addition map from the image of pullback times the connected norm kernel onto J_mn has finite kernel. It follows that, over Q,

\[
\boxed{J_{mn}\ \sim\ J_n\times P_{m,n},\qquad
\dim P_{m,n}=n(m-1).}
\]

Here ∼ denotes isogeny, not isomorphism. The equality of dimensions is

\[
(mn-1)-(n-1)=n(m-1).
\]

**What is retained and what is new.** At dyadic refinement the old forms are precisely the even-index forms \(\omega_2,\omega_4,\ldots,\omega_{2n-2}\). The new petal form \(\omega_1\) is not an old pullback; it lies among the new directions. A valid representation therefore retains the old component and an additional factor, rather than claiming that all newly visible geometry is already the same elliptic curve.

The maps are over Q. At primes p not dividing 2mn the curves have good reduction, and their pullback/norm maps commute with Frobenius. For the zeta numerators,

\[
P_{mn,p}(T)=P_{n,p}(T)\,P_{P_{m,n},p}(T).
\]

This is an arithmetic consequence of refinement, not merely a visual analogy. An independent exact finite-field script checks the first case at p=3:

\[
P_{2,3}(T)=1+3T^2,
\]

\[
P_{4,3}(T)=1+T^2+3T^4+27T^6
=(1+3T^2)(1-2T^2+9T^4).
\]

The second factor is the new two-dimensional Prym contribution. The point counts used are recorded in `adelic_and_curve_checks.py`.

### Theorem 5.3: every member has explicit complex multiplication

Over \(\overline{\mathbb Q}\), consider

\[
\rho(x,y)=(\zeta_{2n}x,y).
\]

Its action on holomorphic differentials is

\[
\rho^*\omega_j=\zeta_{2n}^{j}\omega_j,
\qquad 1\le j\le n-1.
\]

On antiholomorphic cohomology the eigenvalues are the conjugates. Therefore on H¹(C_n,C) every 2n-th root of unity appears once except 1 and −1. The minimal polynomial of this endomorphism is

\[
M_n(t)=\frac{t^{2n}-1}{t^2-1}.
\]

Consequently the endomorphism algebra of J_n contains

\[
\boxed{\mathbb Q[\rho]\simeq
\mathbb Q[t]/M_n(t)
\simeq\prod_{\substack{d\mid2n\\d>2}}\mathbb Q(\zeta_d).}
\]

This is an étale Q-algebra of dimension 2n−2=2 dim J_n. The usual CM criterion therefore proves that J_n has complex multiplication. The criterion is Proposition 3.3(b) of Milne's *Complex Multiplication* [S2]. The displayed proof supplies the actual algebra rather than inferring CM from a picture.

The corresponding idempotents also give an isogeny decomposition over \(\overline{\mathbb Q}\) into factors A_d with

\[
\dim A_d=\frac{\varphi(d)}2,
\]

on which \(\mathbb Q(\zeta_d)\) acts. This does not assert that each A_d is simple; additional isogeny decompositions can occur.

At n=2 the algebra is Q(i). At n=3 it is Q(ζ₃)×Q(ζ₆), two imaginary-quadratic factors. At n=4 it is

\[
\mathbb Q(i)\times\mathbb Q(\zeta_8).
\]

The first dyadic refinement therefore **retains the Gaussian factor and adds cyclotomic CM arithmetic**. It does not annihilate arithmetic. For n=2^r, the successive factors are Q(ζ₄), Q(ζ₈), …, Q(ζ_{2^{r+1}}).

The individual endomorphism ρ is defined over Q(ζ_{2n}), not necessarily over Q. At a prime p its conjugation relation with Frobenius reflects \(\zeta\mapsto\zeta^p\); it need not commute with Frobenius over F_p. In contrast the cover/norm maps are over Q and do commute, which is why the old/new Frobenius factorization above is valid without assuming p≡1 mod 2n.

### Exact relation of the genus-one curve to y²=x³−x

The quartic \(C_2:y^2=1-x^4\) has j-invariant 1728, but should not be silently identified over Q with \(E_-:Y^2=X^3-X\). There is an explicit degree-two morphism

\[
(X,Y)=(-x^2,xy),\qquad
\frac{dX}{Y}=-2\frac{dx}{y}.
\]

Its target equation follows from \(x^2(1-x^4)=(-x^2)^3-(-x^2)\). It gives a 2-isogeny after suitable choices of origins.

A birational Weierstrass model of C₂ over Q is instead

\[
E_+:Y^2=X^3+4X,
\qquad
X=\frac{2(1+y)}{x^2},\quad
Y=\frac{4(1+y)}{x^3}.
\]

Here \(dX/Y=-dx/y\). Over C all these j=1728 curves are isomorphic; over Q the isogeny and twist data matter. The explicit map makes the period translation lawful without requiring a false arithmetic identification.

## 6. The exact scope of the three alleged arithmetic cutoffs

### 6.1 Integer shells versus S-units

The radial multiplier \(q_n=(n+1)/(n-1)\) is an integer iff \(n-1\mid2\), hence iff n=2 or 3. This elementary theorem is correct. The phrase “3-adic shells” is misleading if it only means Euclidean radii 3^k: actual 3-adic geometry reverses those sizes and has a different topology.

For every n write q_n=a/b in coprime positive integers. Let S contain the primes dividing ab, and put K=Q(ζ_{4n}). Then q_n is an S-unit and rotation by ζ_{4n} is a unit. On the S-unit group U_S=O_K[S^{-1}]^×, all three operations

\[
R(z)=\zeta_{4n}z,\quad J(z)=1/\bar z,\quad I(z)=q_n/\bar z
\]

are exact bijections. Moreover

\[
J^2=I^2=1,\quad IJ(z)=q_nz,\quad J(q_nz)=q_n^{-1}J(z),
\]

and R commutes with J and I. Thus this action is the product of the finite rotation group and an infinite dihedral radial action. Holomorphic inversion 1/z instead conjugates R to R⁻¹.

It is important to use **units** for inversion: 1/z does not preserve every nonzero S-integer. It preserves S-units. Dilation and rotation do preserve the full S-integer ring.

At n=4, q₄=5/3, S={3,5}, and K=Q(ζ₁₆) has degree 8. The original ring of integers O_K is a rank-eight lattice under its complete Minkowski embedding \(K\hookrightarrow\mathbb C^4\). The localized ring O_K[1/15] is **not** a discrete archimedean lattice. It is a discrete cocompact additive subgroup after diagonal embedding in the product of the archimedean spaces and the finite completions at primes over S. These are two different lattice statements. For discreteness in the enlarged product, a sufficiently small neighborhood forces nonnegative valuations at the S-places; membership in the S-integer ring supplies them elsewhere. The element is then integral, and small size at every archimedean embedding makes its integer norm have absolute value below1, forcing zero. For cocompactness, the Chinese remainder theorem removes the finite-place fractional parts, after which a Minkowski fundamental domain for O_K bounds the archimedean part.

For rational q=a/b>1,

\[
h(q^k)=|k|\log a,
\]

not \(|k|\log(a/b)\). At q=5/3 the local logarithms satisfy

\[
\log(5/3)+\log3-\log5=0.
\]

A real contraction is paid for by the other places; the arithmetic survives with explicit accounting.

### 6.2 Planar crystallography

If rotation through angle α preserves a rank-two planar lattice, its matrix in a lattice basis is integral with trace 2cosα. Since this trace is an integer in [−2,2], the possible finite rotation orders are 1,2,3,4,6.

The full necklace has rotation order 4n. For every n≥2, including n=2 and n=3, this is outside the list. Gaussian units supply order four; Eisenstein units supply order six. Neither ring has the full eightfold or twelvefold necklace symmetry in one plane.

There is no obstruction to pulling back a Gaussian or Eisenstein lattice under z^n for other n. The resulting set is generally not additively closed and is not itself a rank-two lattice. For a Gaussian prime element π, a chosen solution of z^n=π is an algebraic integer in a Kummer extension. Its modulus satisfies

\[
|z|^{2n}=N_{\mathbb Q(i)/\mathbb Q}(\pi).
\]

This is an exact all-degree arithmetic representation. It must distinguish a split prime element π of norm p from the rational integer p of norm p²: the former has pullback radius \(p^{1/(2n)}\), the latter \(p^{1/n}\). Plotting rational split primes on off-axis rays silently substitutes their prime factors for the primes themselves.

The cyclotomic field controlling shell/vertex symmetry does not contain every nth root of every Gaussian integer. A particular prime pullback may require a further extension. Stating the fields prevents an accidental universal finite-dimensional claim.

### 6.3 Hecke arithmeticity concerns the whole signature

For the separately defined group

\[
G_q=\left\langle z\mapsto-1/z,\ z\mapsto z+2\cos(\pi/q)\right\rangle,
\]

Takeuchi's classification gives arithmeticity for finite q≥3 exactly at q=3,4,6 [S1]. Thus the chosen identification q=2n yields n=2,3. This does not classify every group naturally related to the polynomial curves.

In particular Takeuchi's same table lists the compact triangle groups with signatures (2,3,8) and (2,4,8) as arithmetic. The angle π/8 has not become arithmetically forbidden. The **cusped signature** (2,8,∞) fails; changing the global orbifold completion can restore arithmetic at the same angle. Such a replacement is a new object with different topology, not an isomorphism to the original Hecke group.

Together with the CM tower, this gives two concrete ways to work beyond the proposed cutoff: retain higher-dimensional cyclotomic arithmetic, or change and explicitly track the global orbifold data.

## 7. Chebyshev, Belyi maps, and the exact arithmetic identity

The polynomial identity

\[
T_n(x)^2+(1-x^2)U_{n-1}(x)^2=1
\]

follows immediately from \(\cos^2(n\theta)+\sin^2(n\theta)=1\) and x=cosθ, hence as a polynomial identity everywhere. The T_n roots, U_{n−1} roots, and ±1 are pairwise disjoint and simple. For

\[
A=T_n^2,\quad B=(1-x^2)U_{n-1}^2,\quad C=1,
\]

one has

\[
\max\deg(A,B,C)=2n,
\qquad \deg\operatorname{rad}(ABC)=n+(n-1)+2=2n+1.
\]

Thus this family attains equality in the Mason–Stothers degree bound. One elementary proof of that bound uses W=A′B−AB′: pairwise coprimality makes ABC/rad(ABC) divide W, whereas degW≤degA+degB−1. Comparing degrees gives degC≤degrad(ABC)−1; permuting gives the maximal-degree version.

The map β=T_n² has Belyi passport

\[
(2^n),\qquad(2^{n-1}1^2),\qquad(2n)
\]

over 0,1,∞. It is “clean” over 0; swapping 0 and 1 matches the convention that clean ramification is over 1. This is a ramification statement with an explicit map, not just a resemblance of drawings.

The rational map

\[
\beta(x)=\frac{64x^3}{(x+9)^3(x+1)}
\]

has the exact complementary-square identity

\[
(x+9)^3(x+1)-64x^3=(x^2-18x-27)^2.
\]

Its degree is four and its passports are (3,1),(2,2),(3,1). Substitution x=1 gives

\[
4+121=125,\quad\operatorname{rad}(abc)=110,
\quad\frac{\log c}{\log\operatorname{rad}(abc)}\approx1.02719581012.
\]

Substitution x=5/3 gives

\[
375+3721=4096,\quad\operatorname{rad}(abc)=1830,
\quad q\approx1.10725336522.
\]

This constructs integer examples from an exact rational identity. Uniform abc bounds do not follow from the function-field degree bound by substitution: integer prime valuations and cancellation of denominators are additional data.

## 8. Explicit CM Lattès maps and their critical sets

Work on \(E_-:y^2=x^3-x\) with \([i](x,y)=(-x,iy)\). The addition law gives the x-coordinate of [1+i] as

\[
f(x)=\frac{x^2-1}{2ix}.
\]

The x-coordinate of duplication is

\[
F(x)=\frac{(x^2+1)^2}{4x(x^2-1)}.
\]

Because (1+i)²=2i, the exact composition law is

\[
\boxed{f\circ f=-F,}
\]

not f∘f=F. The sign is the x-action of [i]. These are Lattès maps because they descend elliptic endomorphisms through the x-coordinate quotient. Milnor's primary account describes precisely this descent [S3].

The critical points of f are ±i, with orbits

\[
\pm i\mapsto\pm1\mapsto0\mapsto\infty\mapsto\infty.
\]

For F,

\[
F'(x)=\frac{(x^2+1)(x^2-2x-1)(x^2+2x-1)}
{4x^2(x-1)^2(x+1)^2}.
\]

Its six critical points are

\[
\pm i,\quad 1\pm\sqrt2,\quad-1\pm\sqrt2.
\]

They map to 0 or ±1, and all three then map to ∞. No extra critical point occurs at infinity, where the local degree is one. The Pell unit appears because the derivative factors include the two Pell quadratics; this is an exact algebraic connection.

On E itself, β=x² is a degree-four Belyi map with passport (4),(2,2),(4) and cyclic deck group generated by [i]. The ramification total is 3+2+3=8=2·4, as Riemann–Hurwitz requires for a genus-one cover of P¹.

These formulas do not make a general high-genus curve into a scalar Lattès map. What persists at higher n is the Jacobian and its endomorphism algebra, potentially requiring several coordinates.

## 9. Lemniscate derivative divisibility: true lower bounds and a concrete correction

Let sl be the local solution

\[
\operatorname{sl}''=-2\operatorname{sl}^3,
\qquad\operatorname{sl}(0)=0,\quad\operatorname{sl}'(0)=1.
\]

Its conserved first integral is \((\operatorname{sl}')^2=1-\operatorname{sl}^4\). Write \(A_a=\operatorname{sl}^{(a)}(0)\). Differentiating the ODE gives the exact integer recurrence

\[
A_{r+2}=-2\sum_{i+j+k=r}\frac{r!}{i!j!k!}A_iA_jA_k.
\]

It proves every A_a is an integer. Uniqueness and \(\operatorname{sl}(iu)=i\operatorname{sl}(u)\) show A_a=0 unless a≡1 mod4. The initial nonzero values are

\[
A_1=1,\quad A_5=-12,\quad A_9=3024,\quad A_{13}=-4390848.
\]

The cited Waterloo outline [S5], Theorem 6.2, states the inert-prime bound

\[
v_p(A_a)\ge\left\lfloor\frac{ap}{p^2-1}\right\rfloor,
\qquad p\equiv3\pmod4.
\]

This is a lower bound, not a universal equality. Its coefficient for p=3 is 3/8. The outline explicitly labels the lemniscate subsection an illustration and says Q(i) is not the field used in its proposed full proof. The mathematical model must not be conflated with verification of an entire analytic-number-theory argument.

The blanket statement “split primes have valuation zero” is false. Exact recurrence computation gives

\[
\boxed{v_{157}(A_{101})=1,\qquad157\equiv1\pmod4.}
\]

More specifically, A₁₀₁ ≡471=3·157 (mod157²). The full integer is stored in `geometry_exact_checks.json`. Two independent recurrences verify this residue: the multinomial ODE recurrence and iteration of the polynomial derivation D=y∂ₓ−2x³∂ᵧ on the ring with y²=1−x⁴. The latter uses D(A+yB)=((1−x⁴)B′−2x³B)+yA′, then evaluates at (0,1). Other split-prime examples include p=181 at index105 and p=449 at index109. Small-prime tables with p=5,13,17,29 happen to have zeros in the tested valuation columns and are insufficient for a universal claim.

## 10. Representation-sensitive obstructions, not blanket prohibitions

### Symbolic complexity

Adamczewski–Bugeaud [S4] constrain **base-b digit expansions** of irrational algebraic numbers. In that representation p(k)/k tends to infinity; in particular an irrational automatic digit expansion is transcendental. This does not prohibit algebraic irrational slopes from having Sturmian cutting sequences.

For a direct counterexample take \(\alpha=\sqrt2-1\) and

\[
s_k=\lfloor(k+1)\alpha\rfloor-\lfloor k\alpha\rfloor.
\]

It is a Sturmian rotation word of complexity k+1, and its limiting density of ones is exactly the algebraic irrational α. Reading its symbols as binary **digits** gives a different real number; the theorem concerns that second number. The slope and the base-expansion value are different observables of the same symbolic sequence.

This is a particularly clear test for the relational program: a theorem about one encoding must be transported together with its observation map. It cannot be transferred solely because both objects are called “representations of a number.”

### Archimedean compactness and capacity

The numbers \(\alpha_m=\cos(2\pi/m)/3=(\zeta_m+\zeta_m^{-1})/6\) form an infinite algebraic family whose conjugates lie in [−1/3,1/3]. Their degrees are unbounded, so they do not contradict Northcott finiteness, which requires a degree bound as well as a height bound.

The denominator also involves the prime 2, not just 3. A valid simple adelic enclosure uses the interval [−1/3,1/3], of logarithmic capacity 1/6, together with p-adic disks of radii 2 at p=2 and 3 at p=3, and radius1 elsewhere. The product of these capacities is **1**, not the quoted 1.5. If the archimedean enclosure is the disk of radius1/3 rather than the interval, its capacity is1/3 and the product is2. The choice of compact sets must be specified before assigning an adelic capacity.

### Matrix words and recurrences

For a **fixed** matrix M, quantities \(u_k=\ell(M^kv)\) satisfy a linear recurrence by Cayley–Hamilton. An arbitrary sequence of different generator words need not satisfy a fixed finite-order linear recurrence. The passage from symbolic paths to recurrence problems must identify the iteration that is being repeated.

## 11. What this establishes for the connective theory

The rigorous common structure is not “every picture is the same object.” It is a system of maps with retained invariants and explicit added data:

1. Polynomial pullback straightens level curves locally while retaining sheet/monodromy data globally.
2. Inversion converts the geometric arc-length problem into an Abelian integral on C_n.
3. Refinement C_mn→C_n induces functorial maps on forms, homology, Jacobians, and good-prime Frobenius data.
4. The norm/pullback identity proves that old arithmetic survives as an isogeny factor; the Prym factor records the genuinely new directions.
5. Cyclotomic CM supplies explicit commuting endomorphisms at every degree, while S-units retain radial arithmetic after integer scaling fails.
6. Exact substructures, such as the cardinal-circle subgroup, yield the Pell translation and normalized-area identity; the full necklace has a different, non-discrete group.

The resulting research object is concrete: a tower of algebraic curves equipped with differentials, norm and pullback, CM actions, and finite-place realizations. Its identity of consequences is tested by commuting diagrams and period/Frobenius equalities. This does not by itself imply RH, abc, or a Yang–Mills gap. It does supply a lawful structure in which refinement can preserve known arithmetic while making additional arithmetic visible—the substantive claim the draft sought but its cutoff language obscured.

## Sources and exact-check artifacts

- **[S1]** Kisao Takeuchi, *Arithmetic triangle groups*, J. Math. Soc. Japan 29 (1977), 91–106. Theorem 1, noncompact criterion; Theorem 3, complete list. https://projecteuclid.org/journals/journal-of-the-mathematical-society-of-japan/volume-29/issue-1/Arithmetic-triangle-groups/10.2969/jmsj/02910091.pdf
- **[S2]** J. S. Milne, *Complex Multiplication*, Proposition 3.3(b) and Proposition 3.6(c), étale-algebra criterion for CM. https://jmilne.org/math/CourseNotes/CM.pdf
- **[S3]** John Milnor, *On Lattès Maps*, Theorem 3.1 and its quotient construction. https://people.math.harvard.edu/~demarco/Math295/Milnor_Lattes.pdf
- **[S4]** Boris Adamczewski and Yann Bugeaud, *On the complexity of algebraic numbers I. Expansions in integer bases*, Ann. Math. 165 (2007), 547–565. https://annals.math.princeton.edu/2007/165-2/p04 ; author PDF https://irma.math.unistra.fr/~bugeaud/travaux/AdBuAnn1.pdf
- **[S5]** Michael Rubinstein's hosted *An outline of the shortened proof of RH*, lemniscate model, Theorem 6.2. This is used for the stated divisibility bound and the document's explicit description of its illustrative scope, not as independent certification of its complete proof. https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf
- Exact symbolic/integer script: `geometry_exact_checks.py`; results: `geometry_exact_checks.json`.
- Independent curve/Frobenius script: `adelic_and_curve_checks.py`.


---

# Part III. Acquiring Frobenius consequences from the source

This appendix supplies the missing input acquisition step for the curve tower. It does not start from an already known zeta polynomial. It computes the small collection of scalars that forces that polynomial, and hence every extension-field point count.

## 1. A typed linear-algebra interface

Let K be a characteristic-zero field containing the d-th roots of unity, let

\[
I=\mathbb Z/d\mathbb Z\setminus\{0,d/2\}
\]

for even d, and suppose

\[
V=\bigoplus_{j\in I}V_j,\qquad \dim_KV_j=1.
\]

Let R act on V_j by ζ_d^j. Suppose F is invertible, p is coprime to d, and

\[
RF=FR^p.
\]

Then F maps V_j to V_{pj}. Choose a nonzero vector e_j in each line and write

\[
Fe_j=a_j e_{pj},\qquad a_j\ne0.
\]

For a cycle O of the permutation j↦pj, put r_O=|O| and

\[
c_O=\prod_{j\in O}a_j.
\]

The cycle product is independent of all basis rescalings: the rescaling factors telescope. On that cycle F^{r_O}=c_O I. In the basis e_j,Fe_j,…,F^{r_O−1}e_j, the matrix is the cyclic companion matrix of X^{r_O}−c_O. Consequently

\[
\boxed{\det(I-TF)=\prod_O(1-c_OT^{r_O}),}
\]

and, for every k≥1,

\[
\boxed{\operatorname{Tr}(F^k)=
\sum_{O:\,r_O\mid k}r_Oc_O^{k/r_O}.}
\]

The permutation alone is insufficient. The products c_O are precisely the missing scalar data. Once they are acquired, neither a large matrix nor numerical diagonalization is needed.

## 2. The geometric realization and Frobenius convention

Set d=2n, let p∤2n, and take the smooth projective curve

\[
C_n:\ y^2=1-x^d
\]

over F_p. Work on H¹_et(C_n over F̄_p,Q̄_ℓ), with ℓ≠p. The character lines V_j have dimension one by the μ_d action and good-reduction comparison with the characteristic-zero calculation. Put

\[
\rho(x,y)=(\zeta_dx,y),\qquad R=\rho^*.
\]

Define F as pullback by the coordinate p-power endomorphism of the F_p curve. This fixes the convention: the counting formula is

\[
\#C_n(\mathbb F_{p^k})=p^k+1-\operatorname{Tr}(F^k).
\]

Because the endomorphisms satisfy F_geom∘ρ=ρ^p∘F_geom, contravariant pullback gives RF=FR^p. Thus the character labels are permuted by j↦pj. Using inverse Frobenius or inverse character labels reverses the permutation convention; the cycle factors are unchanged after relabeling. The trace formula is the standard Lefschetz formula [A1].

## 3. Exact acquisition of the scalar on a split character line

First suppose q=p^f≡1 mod d. Choose a primitive d-th root ζ_d in F_q and identify it with a chosen root of unity in the coefficient field. Define the order-d multiplicative character χ by interpreting

\[
a\longmapsto a^{(q-1)/d}
\]

under that identification. Let η be the quadratic character. Every multiplicative character, including the trivial character, is extended by zero at 0. Set

\[
J(\chi^j,\eta)=\sum_{t\in\mathbb F_q}\chi^j(t)\eta(1-t).
\]

Then the eigenvalue of F^f on V_j is

\[
\boxed{\alpha_j(q)=-J(\chi^j,\eta),\qquad j\ne0,d/2.}
\]

Here is an equivariant point-count proof that fixes the sign and orientation. For a∈F_q^× consider the twist

\[
C_{n,a}:y^2=1-a x^d.
\]

Counting d-th roots with multiplicative characters gives

\[
\sum_x\eta(1-a x^d)
=\sum_{j=1}^{d-1}\chi(a)^{-j}J(\chi^j,\eta).
\]

The trivial-character term cancels the x=0 contribution. The j=d/2 term is −η(−a), since J(η,η)=−η(−1). The number of points at infinity is 1+η(−a), so these terms cancel too. Therefore

\[
\#C_{n,a}(\mathbb F_q)
=q+1+\sum_{j\ne0,d/2}\chi(a)^{-j}J(\chi^j,\eta).
\]

Choose λ in F̄_q with λ^{q−1}=ζ_d^{−k}, and set a=λ^d∈F_q. A fixed point of ρ^k∘Frob_q has x=λt with t∈F_q, and is identified with an F_q-point of C_{n,a}. Moreover χ(a)=ζ_d^{−k}. Lefschetz therefore gives, for every k mod d,

\[
q+1-\sum_j\zeta_d^{kj}\alpha_j(q)
=q+1+\sum_j\zeta_d^{kj}J(\chi^j,\eta).
\]

Fourier independence of the characters k↦ζ_d^{kj} proves the boxed formula. This argument is the special case needed here of the classical character-sum method for diagonal curves [A2].

### Acquiring c_O itself, rather than an ambiguous power

Using one common splitting field F_{p^f} yields

\[
c_O^{f/r_O}=-J_q(\chi^j,\eta).
\]

If f>r_O, this alone does not choose a root c_O. To acquire the product itself, put

\[
a=\gcd(d,j),\quad e=d/a,\quad j'=j/a,
\quad r=\operatorname{ord}_e(p)=r_O.
\]

Use the quotient curve

\[
D_e:y^2=1-t^e,
\qquad C_n\to D_e,\ (x,y)\mapsto(x^a,y).
\]

Its character-j′ line pulls back to V_j. Over F_{p^r}, the e-th roots of unity split. The same proof, with the single point at infinity when e is odd, gives

\[
\boxed{c_O=-J_{\mathbb F_{p^r}}(\chi_e^{j'},\eta).}
\]

Here χ_e has order e with compatible root-of-unity labeling. This computes a cycle product by a finite sum over p^r elements. Choosing another j in the same p-orbit gives the same value, as can also be checked by substituting t↦t^p in the Jacobi sum.

## 4. Actual acquisition at n=4, p=3

Now d=8 and the character cycles are

\[
\{1,3\},\qquad\{2,6\},\qquad\{5,7\}.
\]

All have length two. Compute in

\[
\mathbb F_9=\mathbb F_3[u]/(u^2+1),
\qquad g=1+u,
\]

where g has order eight. Let χ(g)=X with X^4=−1 and η=χ⁴. Direct finite summation, independently implemented in `adelic_and_curve_checks.py`, gives

\[
\begin{aligned}
J(\chi,\eta)=J(\chi^3,\eta)&=2X^3+2X-1,\\
J(\chi^2,\eta)=J(\chi^6,\eta)&=3,\\
J(\chi^5,\eta)=J(\chi^7,\eta)&=-2X^3-2X-1.
\end{aligned}
\]

Since \((X+X^3)^2=-2\), the three cycle products are

\[
c_-=1-2\sqrt{-2},\qquad c_{\rm old}=-3,\qquad
c_+=1+2\sqrt{-2}.
\]

The complete zeta numerator is now forced:

\[
\begin{aligned}
P_{4,3}(T)
&=(1-c_-T^2)(1+3T^2)(1-c_+T^2)\\
&=(1+3T^2)(1-2T^2+9T^4)\\
&=1+T^2+3T^4+27T^6.
\end{aligned}
\]

This agrees with independent counts over F_{3^k}, k=1,…,6. More strongly, it gives all counts without further field enumeration:

\[
\#C_4(\mathbb F_{3^{2k+1}})=3^{2k+1}+1,
\]

\[
\boxed{\#C_4(\mathbb F_{3^{2k}})
=9^k+1-2\left[(-3)^k+(1-2\sqrt{-2})^k+(1+2\sqrt{-2})^k\right].}
\]

The radical expressions combine to integers by conjugacy. The old cycle {2,6} is exactly the elliptic pullback factor. The remaining cycles are the Prym contribution.

## 5. A spectral consequence is forced before solving for the eigenvalues

For nontrivial characters ξ,η with ξη nontrivial,

\[
J(\xi,\eta)=\frac{G(\xi)G(\eta)}{G(\xi\eta)},
\qquad |G(\xi)|=\sqrt q,
\]

so |J(ξ,η)|=√q [A2,A3]. The excluded labels 0 and d/2 are exactly the degenerate cases in this family. Hence

\[
|c_O|=p^{r_O/2}.
\]

Every eigenvalue in an r_O-cycle obeys λ^{r_O}=c_O, forcing |λ|=√p. Thus these finite-field curves satisfy the required square-root spectral modulus directly from their acquired cycle scalars. This is the classical finite-field curve phenomenon, not a proof about zeros of the Riemann zeta function over Q.

The useful general pattern is now fully explicit: symmetry determines a sparse permutation skeleton; finite arithmetic supplies its basis-invariant cycle products; those products force the determinant, every trace, every point count, and the spectral modulus. Representation has removed unnecessary degrees of freedom without treating the necessary arithmetic inputs as already known.

## Primary sources

- **[A1]** J. S. Milne, *Lectures on Étale Cohomology*, §§25 and27, especially Proposition27.3 and Theorem27.6. https://jmilne.org/math/CourseNotes/LEC.pdf
- **[A2]** André Weil, *Numbers of Solutions of Equations in Finite Fields*, Bull. Amer. Math. Soc.55 (1949),497–508. Original paper mirror: https://download.uni-mainz.de/mathematik/Algebraische%20Geometrie/Lehre/WS23.Padische.Weil.nf.pdf ; DOI https://doi.org/10.1090/S0002-9904-1949-09219-4
- **[A3]** Keith Conrad, *Gauss and Jacobi Sums on Finite Fields and Z/mZ*, definitions and elementary proofs of the Gauss–Jacobi relation and absolute values. https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf


---

## Independent finite-field certificate

### 3.2 An exact finite-field certificate for the first refinement

The accompanying script enumerates the smooth projective curves over \(\mathbb F_{3^r}\), including their points at infinity. It constructs each extension using an irreducible polynomial and exact finite-field arithmetic.

| \(r\) | \(3^r\) | \(\#C_2(\mathbb F_{3^r})\) | \(\#C_4(\mathbb F_{3^r})\) |
|---:|---:|---:|---:|
| 1 | 3 | 4 | 4 |
| 2 | 9 | 16 | 12 |
| 3 | 27 | 28 | 28 |
| 4 | 81 | 64 | 92 |
| 5 | 243 | 244 | 244 |
| 6 | 729 | 784 | 876 |

For the convention

\[
Z(C/\mathbb F_p,T)=\frac{P_C(T)}{(1-T)(1-pT)},
\]

Newton identities recover

\[
P_{C_2,3}(T)=1+3T^2,
\]

\[
\boxed{
P_{C_4,3}(T)
=1+T^2+3T^4+27T^6
=(1+3T^2)(1-2T^2+9T^4).
}
\]

The first factor is precisely the old elliptic factor. The second is the Prym factor. The general factorization follows from the curve morphism; the enumeration independently verifies this particular case.

This construction is a concrete route beyond the alleged degree-three arithmetic wall. Angular refinement is related to an algebraic covering, and that covering induces exact arithmetic relations. It does not prove an \(L\)-function conjecture; it identifies actual \(L\)-function factors on which further questions can be posed.



---

# Part IV. Global adelic lenses

## 4. Global wave lenses: an exact construction over the adeles

The local fields \(\mathbb R\) and \(\mathbb Q_p\) support Fourier transforms, dilation operators, and quadratic-phase multipliers. The local formulas are genuinely related, but their arithmetic compatibility is an additional condition.

For a place \(v\) of \(\mathbb Q\), choose a nontrivial additive character \(\psi_v\) and its self-dual Haar measure. On the local Schwartz or Schwartz–Bruhat space define

\[
(D_a^{(v)}f)(x)=|a|_v^{1/2}f(ax),
\]

\[
(C_b^{(v)}f)(x)=\psi_v(bx^2/2)f(x),
\]

\[
(\mathcal F_v f)(\xi)
=\int_{\mathbb Q_v}f(x)\psi_v(-x\xi)\,dx.
\]

Here \(\mathbb Q_\infty=\mathbb R\). Direct change of variables proves that \(D_a^{(v)}\) is unitary; \(|\psi_v|=1\) proves the same for \(C_b^{(v)}\); the chosen self-dual normalization gives the Fourier Plancherel identity.

With consistent phase choices these operators generate the local Weil representation. The metaplectic lift controls the projective ambiguity. The underlying real phase-space operation of \(D_a\) is the squeeze

\[
(x,\xi)\longmapsto(a^{-1}x,a\xi).
\]

This is where optical squeezing and arithmetic harmonic analysis genuinely meet. The standard representation-theoretic construction is described in Stephen Kudla’s [Notes on the Local Theta Correspondence](https://www.math.utoronto.ca/skudla/castle.pdf) and in Yuan–Zhang–Zhang, [Triple product L-series and Gross–Kudla–Schoen cycles, §2.1](https://math.mit.edu/~wz2113/math/online/triple.pdf).

### 4.1 Product formula and unitarity are distinct statements

Every local dilation is unitary because it includes its own square-root Jacobian. Its associated two-dimensional symplectic matrix has determinant one. Neither fact alone is the arithmetic product formula.

For a nonzero rational \(a\), the extra identity is

\[
\prod_v|a|_v=1.
\]

It says that the modulus of multiplication by the diagonal rational idele \(a\) on the adele ring is one. For a general idele, that modulus need not be one. Thus the product formula describes which local rescalings assemble into a rational global rescaling.

Use standard characters whose product is trivial on the diagonal copy of \(\mathbb Q\):

\[
\psi_{\mathbb A}(q)=1\qquad(q\in\mathbb Q).
\]

For a Schwartz–Bruhat function \(\Phi\) on the adele ring, the theta functional

\[
\Theta(\Phi)=\sum_{q\in\mathbb Q}\Phi(q)
\]

converges. The following is a precise global consequence-preservation theorem.

### Proposition 4.1 — A common consequence of the rational lens generators

For \(a\in\mathbb Q^\times\) and \(b\in\mathbb Q\),

\[
\Theta(D_a\Phi)=\Theta(\Phi),\qquad
\Theta(C_b\Phi)=\Theta(\Phi),\qquad
\Theta(\mathcal F_{\mathbb A}\Phi)=\Theta(\Phi).
\]

**Proof.** The product formula removes the global square-root modulus in \(D_a\), and \(q\mapsto aq\) permutes \(\mathbb Q\). For the chirp, \(bq^2/2\) is rational, so its global character is one at every summation point. The final equality is adelic Poisson summation with self-dual measure. \(\square\)

This is a fully specified receiver: the theta functional is unchanged. The wavefunction itself is usually changed. Retaining only \(\Theta(\Phi)\) would lose other observations, so this theorem cannot be used to preserve arbitrary arithmetic questions.

### 4.2 The degree-four shell, worked completely

Start with

\[
\Phi(x)=e^{-\pi x_\infty^2}\prod_p\mathbf1_{\mathbb Z_p}(x_p).
\]

For degree four take \(a=(5/3)^k\), \(k\geq0\). Since the global modulus is one,

\[
D_a\Phi(x)=
e^{-\pi(5/3)^{2k}x_\infty^2}
\mathbf1_{3^k\mathbb Z_3}(x_3)
\mathbf1_{5^{-k}\mathbb Z_5}(x_5)
\prod_{p\ne3,5}\mathbf1_{\mathbb Z_p}(x_p),
\]

where the adjacent factors in this display are multiplied.

The effective real width is \((3/5)^k\). The \(3\)-adic support has measure \(3^{-k}\), and the \(5\)-adic support has measure \(5^k\). Their product is exactly

\[
(3/5)^k\,3^{-k}\,5^k=1.
\]

The rational points allowed by the finite-place support are exactly

\[
q\in(3/5)^k\mathbb Z.
\]

Consequently,

\[
\begin{aligned}
\Theta(D_a\Phi)
&=\sum_{q\in(3/5)^k\mathbb Z}
e^{-\pi(5/3)^{2k}q^2}\\
&=\sum_{n\in\mathbb Z}e^{-\pi n^2}
=\Theta(\Phi).
\end{aligned}
\]

This is the global lens requested in the proposal, instantiated at the very first degree where the proposed arithmetic cutoff was supposed to occur.

The finite primes supply real mathematical constraints. Erasing the \(5\)-adic factor would change the admissible rational lattice. Erasing both finite-place factors would leave only an archimedean picture, insufficient to reconstruct the arithmetic sum.

The same construction works for every reduced positive rational shell multiplier \(a=A/B\). Its arithmetic support lies in the finite set \(S\) of primes dividing \(AB\). For the family \((n+1)/(n-1)\), integer multipliers occur only at \(n=2,3\), but rational \(S\)-unit multipliers exist at every degree.

### 4.3 Height records a different consequence

The signed logarithms in the product formula sum to zero. The absolute logarithmic Weil height takes positive parts:

\[
h(A/B)=\log\max(|A|,|B|)
\]

for coprime integers \(A,B\). Thus

\[
h((5/3)^k)=k\log5.
\]

Global volume preservation does not mean constant height. Inversion satisfies \(h(x^{-1})=h(x)\), whereas repeated multiplication by \(5/3\) generally increases height.

For the special rational \(3^{-k}\), the vanishing archimedean positive-part contribution is replaced by \(k\log3\) at the \(3\)-adic place. This is an exact local accounting identity. It is not an argument that all arithmetic height inequalities reduce to optical squeezing.

## 5. A finite, normalizable wave example

An infinite chirp of constant modulus is not in \(L^2(\mathbb R)\), and its delta focus is a distribution. A finite version shows the same mechanism with exact unit norm and an ordinary inverse.

Let \(N\) be odd and \(\zeta_N=e^{2\pi i/N}\). On \(\mathbb C^{\mathbb Z/N\mathbb Z}\), use the unitary discrete Fourier transform

\[
(\mathcal F_Nf)(k)=\frac1{\sqrt N}
\sum_{x\bmod N}\zeta_N^{-kx}f(x).
\]

For any integer \(a\), define

\[
f_a(x)=\frac1{\sqrt N}
\zeta_N^{a\,2^{-1}x^2}.
\]

Multiplication by the inverse quadratic phase gives the normalized constant vector. Therefore

\[
\boxed{\mathcal F_N C_{-a}f_a=\delta_0.}
\]

**Proof.** The \(k\)-th coordinate is

\[
\frac1N\sum_{x\bmod N}\zeta_N^{-kx},
\]

which equals one for \(k=0\) and zero otherwise. All operators are unitary and the input and output both have norm one. \(\square\)

This is genuine lossless focusing of a known signal family. Its utility comes from representing the quadratic phase compactly. It gives no universal search procedure for an unknown phase or an arbitrary wave.

### 5.1 Two finite primes appear in one exact example

Take \(N=15\). Write

\[
x=10x_3+6x_5\pmod{15}
\]

under the Chinese remainder theorem. Since \(2^{-1}=8\pmod{15}\),

\[
\zeta_{15}^{\,8x^2}
=\zeta_3^{\,x_3^2}\zeta_5^{\,x_5^2}.
\]

The equality follows from

\[
\frac{x^2}{2}\equiv5x_3^2+3x_5^2\pmod{15}.
\]

For \(k=10k_3+6k_5\), the Fourier character is

\[
\zeta_{15}^{-kx}
=\zeta_3^{-2k_3x_3}\zeta_5^{-2k_5x_5}.
\]

Thus the discrete Fourier transform factors into the two local transforms with output coordinates \((2k_3,2k_5)\). The finite wave factors into its \(3\)- and \(5\)-components, and its exact focusing can be performed locally and recombined.

This example displays finite local compatibility. Multiplication by \(5/3\) is not an invertible operation on the single fixed ring \(\mathbb Z/15\mathbb Z\); it changes the relevant local lattices. One must carry those lattices when passing between the finite calculation and the adelic dilation.

The accompanying exact checks reduce the root-of-unity sums modulo the cyclotomic polynomial, for \(N=3,5,7,9,15\), and verify all CRT phase identities for \(N=15\). They do not rely on numerical cancellation of approximate complex numbers.



---

# Part V. Waves and recursive transfer

## Result and scope

The strongest common structure in the proposed wave-lens calculus is an intertwining relation: a representation change must carry the dynamics and the chosen observations with it. The Schwarzian transformation, metaplectic action, and weighted composition operators all fit this principle, but preserve different structures. A Liouville transformation preserves a second-order equation and its Wronskian; a metaplectic operator preserves Hilbert norm and symplectic covariance; a Markov transfer operator averages branches and may contract distinctions irrelevant to a chosen observable.

This note proves corrected versions of the wave and lens claims and constructs an exactly solvable infinite recursive transfer model, including an explicit approximation certificate. It also provides a counterexample showing that the complete spectrum need not determine observable consequences. Nothing here depends on the supplied late-2026 breakthrough claims. Calculations below are proved directly; primary references at the end identify the established operator frameworks.

## 1. Exact Schwarzian pullback

Let \(D\subset\mathbb C\) be simply connected, and let \(P:D\to\mathbb C\) be holomorphic with \(P'\ne0\). Choose a holomorphic square root of \(P'\). If

\[
u''(w)+Q(w)u(w)=0,
\]

define the Liouville pullback

\[
(\mathscr L_Pu)(z)=(P'(z))^{-1/2}u(P(z)).
\]

### Theorem 1: equation, Wronskian, and composition

The function \(\Psi=\mathscr L_Pu\) satisfies

\[
\boxed{\Psi''+\left[(P')^2Q(P)+\frac12\{P,z\}\right]\Psi=0,}
\quad
\{P,z\}=\frac{P'''}{P'}-\frac32\left(\frac{P''}{P'}\right)^2.
\]

For two source solutions,

\[
W_z(\mathscr L_Pu_1,\mathscr L_Pu_2)=W_w(u_1,u_2).
\]

For a second admissible map \(R\), consistent square-root choices give

\[
\mathscr L_R\mathscr L_P=\mathscr L_{P\circ R},
\qquad
\{P\circ R,z\}=(R')^2\{P,R(z)\}+\{R,z\}.
\]

**Proof.** Put \(h=P'\) and \(r=h^{-1/2}\). Differentiation yields

\[
(r\,u(P))''=rh^2u''(P)+(2r'h+rh')u'(P)+r''u(P).
\]

The middle coefficient vanishes, and

\[
r''/r=-\frac12P'''/P'+\frac34(P''/P')^2=-\tfrac12\{P,z\}.
\]

This proves the equation. In the Wronskian, derivatives of \(r\) cancel and the remaining multiplier is \(r^2P'=1\). Composition follows from the derivative chain rule; applying the equation transformation twice proves the Schwarzian chain identity. \(\square\)

The Schwarzian equation in the supplied draft is therefore correct. Its interpretation as conservation of the proposed probability density is not.

### Which density is preserved?

Along a curve where \(ds_w=|P'|\,ds_z\),

\[
|\mathscr L_Pu|^2ds_z
=\frac{|u(P)|^2}{|P'|^2}ds_w.
\]

For an increasing real coordinate change \(w=P(x)\), the unitary change of \(L^2\) coordinates is instead

\[
(U_Pu)(x)=\sqrt{P'(x)}\,u(P(x)),
\qquad
\int|U_Pu|^2dx=\int|u|^2dw.
\]

For a holomorphic change of two real coordinates the area Jacobian is \(|P'|^2\), so the unitary amplitude is \(|P'|\). Multiple sheets must be accounted for rather than discarded.

The inverse-square-root Liouville amplitude does preserve the real one-dimensional current \(\operatorname{Im}(\overline\Psi\Psi')\), when \(P\) is real and increasing. Current conservation and probability-density conservation are different statements.

A Möbius map has zero Schwarzian. This removes the *additional* Schwarzian term; the original potential still becomes \((P')^2Q(P)\), and domains, poles, and boundary conditions still transform.

## 2. Branching, inverse-square terms, and Stokes data

For \(P(z)=z^n\), \(n\ge1\), and \(\lambda\ne0\), the exact equation is

\[
\Psi''+\left[\lambda^2n^2z^{2n-2}-\frac{n^2-1}{4z^2}\right]\Psi=0,
\]

with exact basis

\[
\Psi_\pm(z)=n^{-1/2}z^{-(n-1)/2}e^{\pm i\lambda z^n}.
\]

### 2.1 The singular term does not imply a mass gap or an excluded disk

On \(x>0\),

\[
-\Psi''+\frac{n^2-1}{4x^2}\Psi
=\lambda^2n^2x^{2n-2}\Psi.
\]

This is a weighted Sturm–Liouville equation. The spectral parameter is multiplied by a nonconstant weight; this is not a constant-energy Schrödinger equation with energy \(\lambda^2\).

The Frobenius exponents at zero are

\[
(1-n)/2,\qquad(1+n)/2.
\]

Indeed \(x^{-(n-1)/2}\sin(\lambda x^n)\) behaves like \(x^{(n+1)/2}\). A regular vanishing solution exists at the point. No positive-radius deleted core follows.

Even the separate half-line operator

\[
H_c=-d^2/dx^2+c/x^2,\qquad c\ge0,
\]

has no strictly positive spectral bottom. For a normalized smooth \(\chi\) supported in \((1,2)\), set \(f_R(x)=R^{-1/2}\chi(x/R)\). Then

\[
\langle f_R,H_cf_R\rangle
=R^{-2}\int_1^2\left(|\chi'(t)|^2+c|\chi(t)|^2/t^2\right)dt\to0.
\]

This directly excludes the inference “inverse-square term therefore gap.” Reparametrizing free waves cannot supply a dynamical Yang–Mills gap theorem.

### 2.2 The solvable equation has identity Stokes matrices

The exponential factors exchange dominance across rays determined by \(\lambda z^n\). Nevertheless, the displayed basis is already an exact realization of its formal asymptotic basis. The prefactor is a monomial; there is no divergent correction series requiring distinct sectorial sums.

On the universal cover of \(\mathbb C^*\), choose a branch of \(z^{-(n-1)/2}\). The same exact functions serve on neighboring sectors, so their Stokes connection matrices are the identity. After one complete turn,

\[
\Psi_\pm(e^{2\pi i}z)=(-1)^{n-1}\Psi_\pm(z).
\]

Thus the formal scalar monodromy is \((-1)^{n-1}I\), while the natural Stokes matrices are \(I\). A dominance ray does not automatically produce a nonzero unipotent shear.

On \(\operatorname{Im}(\lambda z^n)=0\), the exponentials have modulus one, but the full amplitude is proportional to \(r^{-(n-1)/2}\). Terminology for Stokes and anti-Stokes rays varies; the explicit real/imaginary conditions are unambiguous.

A genuine perturbation of the differential equation can introduce nontrivial Stokes data. That identifies a precise additional object needed for the proposed wave-branching mechanism: a dynamical term whose sectorial solutions fail to glue trivially.

### 2.3 A branched coordinate requires sheet data

The map \(z\mapsto z^n\) is locally conformal on \(\mathbb C^*\), but globally is an \(n\)-sheeted cover. Retaining only \(w=z^n\) loses a sheet label. A global equivalence must retain a lift.

The pullback metric \(ds_P^2=|P'|^2|dz|^2\) has cone angle \(2\pi n\) at a zero of order \(n-1\) of \(dP\). This fact concerns a branched flat surface, not a deterministic rule that lets motion choose any outgoing branch. Such a continuation rule is extra data.

## 3. Exact displacement lenses and the path-length correction

For \(v=(p,q)^T\ne0\), put \(\ell=\sqrt{p^2+q^2}\) and

\[
A_v=
\begin{pmatrix}
p/\ell^2&q/\ell^2\\
-q&p
\end{pmatrix}.
\]

Then

\[
\det A_v=1,\qquad A_vv=(1,0)^T.
\]

For a transverse displacement \(v_\perp=\delta(-q/\ell,p/\ell)^T\),

\[
A_vv_\perp=(0,\ell\delta)^T.
\]

This proves the proposed longitudinal compression and transverse magnification exactly. Its scope is endpoint displacement: \(\ell\) is not the length of an arbitrary trajectory.

For a rectifiable path \(\gamma\) with displacement \(v\), \(\operatorname{length}(\gamma)\ge\ell\), and the difference is unbounded because loops may be inserted. An invertible linear map preserves noncollinearity and cannot turn a genuinely bent path into a straight segment. Quantitatively,

\[
\operatorname{length}(A_v\gamma)
\ge s_{\min}(A_v)\operatorname{length}(\gamma),
\]

where \(s_{\min}(A_v)>0\).

Discarding the path and retaining its endpoint is a quotient observation. The subsequent matrix is invertible; the preceding observation is not.

### Lattice and phase-space restrictions

An invertible \(A\) defines an automorphism of a fixed torus \(\mathbb R^2/\Lambda\) exactly when \(A\Lambda=\Lambda\). For \(\Lambda=\mathbb Z^2\), determinant-one automorphisms are \(\mathrm{SL}(2,\mathbb Z)\). General \(A\in\mathrm{SL}(2,\mathbb R)\) defines an isomorphism

\[
\mathbb R^2/\Lambda\longrightarrow\mathbb R^2/A\Lambda.
\]

The transformed lattice is part of the representation.

In real dimension two, determinant one preserves the standard symplectic form. This is the phase plane \(T^*\mathbb R\). The space \(T^*\mathbb R^2\) is four-dimensional and uses \(\mathrm{Sp}(4,\mathbb R)\).

Invertibility, area preservation, lattice preservation, and probability preservation are different requirements. An explicit type for each translation prevents them from being conflated.

## 4. Metaplectic optics: distributions versus finite-energy waves

Use the unitary Fourier convention

\[
\widehat\psi(\xi)=(2\pi)^{-1/2}\int e^{-ix\xi}\psi(x)\,dx
\]

and the Wigner convention

\[
W_\psi(x,\xi)=\frac1{2\pi}\int e^{-iy\xi}
\psi(x+y/2)\overline{\psi(x-y/2)}\,dy.
\]

For a metaplectic lift \(\mu(M)\),

\[
W_{\mu(M)\psi}(z)=W_\psi(M^{-1}z).
\]

This is an exact intertwining relation. Primary references [3–4] give the established covariance and tomography framework.

For

\[
M_\theta=\begin{pmatrix}\cos\theta&\sin\theta\\-\sin\theta&\cos\theta\end{pmatrix},
\]

a standard lift is \(\exp[-i\theta(-\partial_x^2+x^2)/2]\), which changes sign after a \(2\pi\) rotation. Subtracting the oscillator ground-state energy changes this by an angle-dependent global phase; Wigner covariance remains the same.

### 4.1 The ideal chirp focuses distributionally

For \(\alpha\ne0\), \(\psi_\alpha(x)=e^{i\alpha x^2/2}\) is not in \(L^2\). As a tempered distribution,

\[
\widehat\psi_\alpha(\xi)
=|\alpha|^{-1/2}e^{i\,\operatorname{sgn}(\alpha)\pi/4}
e^{-i\xi^2/(2\alpha)},
\qquad
W_{\psi_\alpha}(x,\xi)=\delta(\xi-\alpha x).
\]

For \(0<\theta<\pi\), take the fractional Fourier kernel

\[
K_\theta(u,x)=(2\pi i\sin\theta)^{-1/2}
\exp\left\{\frac i2[(x^2+u^2)\cot\theta-2ux/\sin\theta]\right\}.
\]

At \(\cot\theta=-\alpha\), the \(x^2\) term cancels, giving

\[
\mu(M_\theta)\psi_\alpha
=\sqrt{2\pi\sin\theta}\,e^{-i\pi/4}\delta(u).
\]

This is an exact identity in tempered distributions. A nonzero \(L^2\) wave cannot be mapped to a Dirac distribution by an \(L^2\)-unitary operator.

### 4.2 A finite-energy focus with an exact width

Take

\[
\psi_{a,\alpha}(x)=
(a/\pi)^{1/4}\exp[-(a-i\alpha)x^2/2],\qquad a>0.
\]

Its phase-space covariance is

\[
\Sigma=\frac1{2a}
\begin{pmatrix}1&\alpha\\\alpha&a^2+\alpha^2\end{pmatrix},
\qquad \det\Sigma=\frac14.
\]

A lens sends \(\Sigma\) to \(M\Sigma M^T\). At \(\cot\theta=-\alpha\),

\[
\boxed{\operatorname{Var}(u)=\frac{a}{2(1+\alpha^2)}>0.}
\]

The exact minimum over rotations is the smaller eigenvalue,

\[
\frac{1+a^2+\alpha^2-
\sqrt{(1-a^2-\alpha^2)^2+4\alpha^2}}{4a}>0.
\]

The chirp-ridge focus and the minimum-variance angle are not generally identical at finite \(a\). Further squeezing can reduce one width while enlarging its conjugate width, with covariance determinant unchanged.

The precise microscope claim is that a new representation can expose a correlation hidden in selected marginals. It does not erase all uncertainty or turn a finite-energy state into an exact point.

## 5. An exact recursive transfer model

The transfer idea can be made fully constructive. This example has two branches, infinitely many periodic words, a Cantor invariant measure, an exact Fredholm determinant, and certified error bounds.

It is a specified affine model. It is not claimed to be conjugate to the original osculating-circle or Schottky dynamics. Such an identification would need a separate map and proof.

On Hardy space \(H^2(\mathbb D)\), with orthonormal basis \(e_k(z)=z^k\), define

\[
\phi_\pm(z)=\frac{z\pm1}{3},\qquad
(\mathcal Lf)(z)=a f(\phi_+(z))+b f(\phi_-(z)).
\]

Write \(c=a+b\) and \(A=|a|+|b|\).

### Theorem 2: trace class, spectrum, and approximation certificate

The operator is trace class and

\[
\|\mathcal L\|_1\le3A.
\]

If \(P_N\) projects onto polynomials of degree less than \(N\), then

\[
\boxed{\|\mathcal L-\mathcal LP_N\|_1\le3A(2/3)^N.}
\]

Its Fredholm determinant is

\[
\boxed{
D(u)=\det(I-u\mathcal L)
=\prod_{k=0}^\infty(1-u c\,3^{-k}).
}
\]

For \(c\ne0\), the nonzero eigenvalues are \(c3^{-k}\), \(k\ge0\), each simple. Moreover,

\[
\boxed{\operatorname{Tr}(\mathcal L^m)=\frac{c^m}{1-3^{-m}}.}
\]

**Proof.** Since \(|\phi_\pm(z)|\le2/3\) on the closed disk,

\[
\|\mathcal Le_k\|_{H^2}\le A(2/3)^k.
\]

The rank-one expansion
\(\mathcal L=\sum_{k\ge0}(\mathcal Le_k)\otimes e_k^*\)
converges in trace norm. Summing its geometric tail proves both norm estimates.

Also

\[
\mathcal Lz^k=3^{-k}[a(z+1)^k+b(z-1)^k]
\]

has degree at most \(k\) and leading coefficient \(c3^{-k}\). Thus the matrix on the invariant polynomial space is triangular with those diagonal entries, and its determinant is

\[
D_N(u)=\prod_{k=0}^{N-1}(1-u c3^{-k}).
\]

Trace-norm convergence gives convergence of the Fredholm determinants, and the displayed infinite product converges locally uniformly. The spectrum follows from the determinant zeros. Traces of powers follow by the same finite-rank limit. \(\square\)

An explicit determinant error is

\[
|D(u)-D_N(u)|
\le e^{3|uc|/2}
\left[e^{(3|uc|/2)3^{-N}}-1\right].
\]

To see this, bound the finite product by the exponential of the sum of absolute factors and the omitted tail by its geometric sum. Approximation of \(D^{-1}\) additionally requires control of distance from the zeros of \(D\).

### 5.1 The correct periodic-orbit product includes transverse modes

Every length-\(m\) word gives \(\phi_w(z)=3^{-m}z+\beta_w\), with one fixed point and derivative \(3^{-m}\). If \(a_w\) is its product weight, the monomial diagonal gives

\[
\operatorname{Tr}(a_w C_{\phi_w})=\frac{a_w}{1-3^{-m}}.
\]

The fixed-point derivative denominator is essential.

Let \(p\) range over primitive binary cycles modulo cyclic rotation. Write \(\ell(p)\) for its length, \(a_p\) for its weight, and \(\lambda_p=3^{-\ell(p)}\). For small \(|u|\),

\[
\boxed{
D(u)=\prod_{p\ {\rm primitive}}\prod_{k=0}^\infty
\left(1-u^{\ell(p)}a_p\lambda_p^k\right).
}
\]

Indeed,

\[
\log D(u)^{-1}
=\sum_{m\ge1}\frac{u^m}{m}\operatorname{Tr}(\mathcal L^m).
\]

Grouping repetitions of primitive cycles and using
\((1-\lambda_p^r)^{-1}=\sum_{k\ge0}\lambda_p^{kr}\)
turns this into

\[
\sum_p\sum_{k\ge0}\sum_{r\ge1}
\frac{(u^{\ell(p)}a_p\lambda_p^k)^r}{r},
\]

which is the logarithm of the claimed product.

Keeping only \(k=0\) produces a different dynamical zeta function. For this full shift it gives \(1/(1-uc)\), while the holomorphic Fredholm determinant inverse has every pole \(u=3^k/c\). The missing derivative denominator is not a harmless qualification.

The general holomorphic fixed-point trace framework appears in [1]. Here all relevant formulas have been derived for the actual operator in use.

### 5.2 A uniform theorem compressing \(2^m\) branches

Assume \(a,b\ge0\), \(a+b=1\). Let \(\xi_j\) be independent signs with probabilities \(a,b\), and put

\[
S_m=\sum_{j=1}^m\xi_j3^{-j},\qquad
S_\infty=\sum_{j=1}^\infty\xi_j3^{-j}.
\]

Then

\[
\mathcal L^mf(z)=\mathbb E f(3^{-m}z+S_m).
\]

Let \(\mu_a\) be the law of \(S_\infty\), supported on a Cantor set in \([-1/2,1/2]\), and let

\[
(\Pi_af)(z)=\int f\,d\mu_a.
\]

This is rank one, and \(\mathcal L\Pi_a=\Pi_a\mathcal L=\Pi_a\).

### Theorem 3: exponential approximation with an explicit constant

For every \(m\ge1\),

\[
\boxed{
\|\mathcal L^m-\Pi_a\|_{H^2\to H^2}
\le \frac32\sqrt{\frac{1053}{125}}\,3^{-m}
<\frac92\,3^{-m}.
}
\]

The rate \(3^{-m}\) is sharp.

**Proof.** Couple \(S_m\) and \(S_\infty\) using the same first \(m\) digits. Their tails differ by at most \(1/(2\cdot3^m)\), so for \(|z|\le1\),

\[
|3^{-m}z+S_m-S_\infty|\le\tfrac32 3^{-m}.
\]

Both arguments lie in \(|w|\le2/3\). For \(f=\sum c_kz^k\), Cauchy–Schwarz gives

\[
|f'(w)|\le\|f\|_{H^2}
\sqrt{\sum_{k\ge1}k^2|w|^{2k-2}}
=\|f\|_{H^2}\sqrt{\frac{1+|w|^2}{(1-|w|^2)^3}}.
\]

At radius \(2/3\) the squared factor is \(1053/125\). Integrating along the segment between coupled arguments gives the uniform bound; Hardy norm is no larger than that supremum.

The mean is \(m_a=(a-b)/2\), and

\[
\mathcal L(z-m_a)=\frac13(z-m_a).
\]

Thus no uniformly faster exponential rate holds on all of \(H^2\). \(\square\)

This is a literal branch-compression theorem: it says what survives, what is forgotten, and the rate. A discrete spectrum alone would not supply this complete statement.

### 5.3 Identical spectra with different consequences

For every bias \(a\in[0,1]\), \(b=1-a\), the spectrum and determinant are identical:

\[
1,\frac13,\frac19,\ldots,\qquad
D(u)=\prod_{k\ge0}(1-u3^{-k}).
\]

Yet

\[
\int x\,d\mu_a(x)=a-\frac12
\]

varies with the bias. The models \(a=1/2\) and \(a=3/4\) have the same complete eigenvalue list and determinant but different limiting means, \(0\) and \(1/4\).

Therefore the spectrum is not a complete consequence-preserving interface. Spectral projectors and the coupling of observables to modes matter. A proposed common structure must be proved complete for its protected observations, rather than selected because its scalar invariants coincide.

### 5.4 Fixed-point compatibility forces the complete moment sequence

The same model supplies a precise instance of a representation forcing an answer without enumerating its paths. Let \(m_n=\int x^n\,d\mu_a(x)\). Stationarity means that \(S_\infty\) has the same distribution as \((S_\infty'+\xi)/3\), with independent copies on the right. Expanding the \(n\)-th power gives

\[
m_0=1,\qquad
\boxed{
(3^n-1)m_n
=\sum_{k=0}^{n-1}\binom nk m_k
\left[a+b(-1)^{n-k}\right].
}
\]

Every denominator \(3^n-1\) is nonzero for \(n\ge1\). Consequently the invariant relation determines each moment from strictly lower moments. Every polynomial observable of degree at most \(N\) is solved by a triangular calculation of size \(N\), with no enumeration of the \(2^m\) histories.

For the symmetric model, \(m_1=0\), \(m_2=1/8\), and \(m_4=7/320\). Since the measure has compact support, its moments determine it uniquely: agreement on monomials implies agreement on polynomials, uniform polynomial approximation then gives agreement on all continuous functions, and therefore equality of measures.

This is an exact consequence-reconstruction theorem, rather than merely an analogy between recursion and waves. The existence of the probability measure is supplied by the convergent random series; the recurrence supplies its observable consequences.

There is also a general affine version. For finitely many maps \(\phi_j(z)=r_jz+t_j\) satisfying \(\sup_{z\in\mathbb D}|\phi_j(z)|\le q<1\), with constant weights \(w_j\), the same monomial proof gives

\[
\det(I-u\mathcal L)
=\prod_{k\ge0}\left(1-u\sum_jw_jr_j^k\right).
\]

The translations \(t_j\) are absent from this determinant even though they affect invariant measures and their moments. This gives a whole class of explicit examples where identical spectral data coexist with different relational observations.

## 6. The common operator law and its residual

Let \(L:H\to H\), \(T:K\to K\), and \(A:H\to K\) be bounded operators. Define the defect

\[
E=AL-TA.
\]

A telescoping identity gives, for every \(m\ge1\),

\[
\boxed{
AL^m-T^mA=\sum_{j=0}^{m-1}T^{m-1-j}EL^j.
}
\]

Thus exact one-step compatibility implies exact compatibility at every recursion depth. Approximate compatibility has a computable accumulated defect.

For small \(|u|\), the resolvents obey

\[
\boxed{
A(I-uL)^{-1}-(I-uT)^{-1}A
=u(I-uT)^{-1}E(I-uL)^{-1}.
}
\]

This follows by multiplying out
\((I-uT)A-A(I-uL)=uE\).
If \(\|L\|,\|T\|\le\rho<1\),

\[
\|AL^m-T^mA\|\le m\rho^{m-1}\|E\|.
\]

For a protected observation \(Q\), it suffices to prove a factorization \(Q=BA\) and to control the defect. Full reconstruction requires the additional condition that \(A\) be injective with controlled inverse on its range.

This is the direct counterpart of Gram, projection, and residual methods: specify retained coordinates, identify discarded directions, compute the failure of compatibility, and propagate its error. A coordinate plot becomes a lawful translation when it commutes with the dynamics and the intended observations.

One may distinguish three rigorously typed operations:

| Operation | Mathematical condition | Example here |
|---|---|---|
| Equivalent representation | Invertible intertwiner, with domains and norms specified | Liouville equation transformation; metaplectic covariance |
| Consequence reduction | Observation factors through retained data | Endpoint displacement; expectation \(\Pi_a f\) |
| Dynamical approximation | Quantitative contraction and residual estimate | \(\|\mathcal L^m-\Pi_a\|<\frac92 3^{-m}\) |

These support the idea that a suitable representation can force a consequence. The forcing is a theorem about the representation, dynamics, and observation, not a consequence of drawing the same geometry in two languages.

## 7. A concrete continuation to the actual circle dynamics

To transfer this exact model to the original osculating-circle geometry, specify a holomorphic iterated-function system on explicit domains, with the actual Möbius branch maps and their weights. Prove the coding map, derive contraction and distortion constants, and certify a finite-rank operator approximation. The circle action must be included in that proof; matching branch counts or radial multipliers does not establish conjugacy.

The affine model above is a complete test case and a verification template. Its isospectral bias family is also a built-in falsification test for any assertion that determinants alone recover full relational content.

## Primary references

1. O. F. Bandtlow and O. Jenkinson, *Eigenvalues of transfer operators for dynamical systems with holes*, author-hosted manuscript. Theorem 4 and the dynamical determinant formula include the fixed-point derivative denominator: <https://webspace.maths.qmul.ac.uk/o.bandtlow/publ/eigenhole7.pdf>.
2. O. F. Bandtlow and O. Jenkinson, *Explicit eigenvalue estimates for transfer operators*, arXiv:0802.1638, *Advances in Mathematics* 218 (2008), 902–925: <https://arxiv.org/abs/0802.1638>.
3. N. Costa Dias, M. A. de Gosson, and J. N. Prata, *Metaplectic formulation of the Wigner transform and applications*, arXiv:1401.3388, *Reviews in Mathematical Physics* 25 (2013), 1343010: <https://arxiv.org/abs/1401.3388>.
4. M. A. de Gosson, *Symplectic Radon Transform and the Metaplectic Representation*, *Entropy* 24 (2022), 761, especially the covariance discussion and Section 2: <https://www.mdpi.com/1099-4300/24/6/761>.

The companion script uses exact rational arithmetic for transfer matrices, periodic-word identities, displacement lenses, and Gaussian covariances, plus symbolic Schwarzian checks. It verifies algebra and examples. Infinite-dimensional claims rely on the analytic proofs and estimates above.



---

## A complete stationary-law wave

### 6.1 One wave that retains the full stationary law

There is a constructive replacement for discarding the observable coupling. Represent the stationary measure by its characteristic function:

\[
\varphi_a(t)=\int e^{itx}\,d\mu_a(x)
=\prod_{j=1}^{\infty}
\left(ae^{it/3^j}+(1-a)e^{-it/3^j}\right).
\]

This is a single wave encoding every finite branch distribution in its partial products. It satisfies the exact scale relation

\[
\boxed{
\varphi_a(t)
=\left(ae^{it/3}+(1-a)e^{-it/3}\right)\varphi_a(t/3),
\qquad\varphi_a(0)=1.
}
\]

Among characteristic functions this relation uniquely determines the law. Iterating it \(N\) times leaves the finite product multiplied by \(\varphi_a(t/3^N)\), which tends to one by continuity at zero. The unique resulting product is the displayed function. Fourier uniqueness then recovers the probability measure.

The first derivative remembers the information that the Fredholm determinant discarded:

\[
\varphi_a'(0)=i(a-\tfrac12).
\]

There is an explicit bounded-frequency approximation. Let \(\varphi_{a,N}\) be the product through \(j=N\). Since the omitted random tail has absolute value at most \(1/(2\cdot3^N)\), the elementary inequality \(|e^{iu}-e^{iv}|\le|u-v|\) gives

\[
\boxed{
\sup_{|t|\le K}
|\varphi_a(t)-\varphi_{a,N}(t)|
\le\frac{K}{2\cdot3^N}.
}
\]

Thus \(N\) of order \(\log(K/\varepsilon)\) controls the entire window \(|t|\le K\) to error \(\varepsilon\), even though the finite law has up to \(2^N\) branches. The full characteristic function determines the stationary law. The finite approximation certifies its stated frequency window; it does not by itself give total-variation control or error bounds for arbitrary observables. It is not a claim that every unrelated branching system admits this product formula.



---

# Part VI. Bidirectionality, elimination, and normalization

## 2. A mathematically valid bidirectional lens

Let \(f:X\to Y\) be a smooth map. A precise forward/backward object consists of
\[
x\longmapsto f(x),\qquad
f^\sharp:(x,\eta)\longmapsto (df_x)^*\eta,
\quad \eta\in T^*_{f(x)}Y.
\]
The backward map has domain \(f^*T^*Y\), the pullback bundle. It is not generally a map that recovers x from y, nor an inverse of f. For example, \(f(x)=x^2\) loses the sign of x, even though its covector pullback \(p\mapsto2xp\) is perfectly well-defined once x is retained.

For \(g:Y\to Z\), the chain rule proves
\[
(g\circ f)^\sharp(x,\zeta)
=f^\sharp\bigl(x,g^\sharp(f(x),\zeta)\bigr).
\]
Indeed, pairing both sides with \(v\in T_xX\) gives the same scalar
\[
\zeta\bigl(dg_{f(x)}(df_xv)\bigr).
\]
The entire compositional law follows from this pairing identity. No invertibility, determinant-one hypothesis, or information-conservation slogan is needed.

Given \(x_j=f_j(x_{j-1})\) and a terminal scalar consequence \(\Phi:X_m\to\mathbb R\), define
\[
p_m=d\Phi_{x_m},\qquad
p_{j-1}=(df_j)_{x_{j-1}}^*p_j.
\]
Then
\[
p_j=d\!\left(\Phi\circ f_m\circ\cdots\circ f_{j+1}\right)_{x_j}.
\]
This is the exact sense in which every intermediate state can carry sensitivity to a specified final consequence. A forward trajectory already is a path in the usual mathematical sense; supplying a terminal functional equips that path with additional backward data. The backward pass computes derivatives, not automatically a global optimizer or a decision procedure.

A categorical treatment of backpropagation and its connection with bidirectional interfaces is developed in the primary paper [Fong–Spivak–Tuyéras, Backprop as Functor](https://arxiv.org/abs/1711.10455). My Lean module formalizes the dependent interface and its composition, not the analytic chain rule.

## 3. A concrete mechanism that forces an answer: eliminate the irrelevant directions

The strongest part of the proposed control example is not the claim that an invertible lens straightens an arbitrary path. It is an exact quotient followed by coercivity.

### Theorem 3.1: endpoint reduction of the N-step control problem

Assume \(N\ge1\), \(\gamma\ge0\), and
\[
x_{k+1}=x_k+u_k,\qquad
J(u)=\frac12\sum_{k=0}^{N-1}u_k^2+
\frac\gamma2(x_N-x_{\rm target})^2.
\]
Put \(d=x_{\rm target}-x_0\), \(s=\sum_k u_k\), and
\[
u=\frac{s}{N}\mathbf1+v,\qquad \mathbf1^\mathsf Tv=0.
\]
Orthogonality gives the exact identity
\[
J(u)=\frac{s^2}{2N}+\frac12\|v\|^2+\frac\gamma2(s-d)^2.
\]
For every fixed endpoint s, the unique minimum has \(v=0\). The remaining strictly convex scalar problem gives
\[
s_*=\frac{N\gamma}{1+N\gamma}d,\qquad
u_k^*=\frac{\gamma}{1+N\gamma}d,
\]
and consequently
\[
x_k^*=x_0+\frac{k\gamma}{1+N\gamma}d.
\]
The minimum is
\[
J_{\min}=\frac{\gamma d^2}{2(1+N\gamma)}.
\]
The identity proves global uniqueness; stationarity alone would not do so for a nonconvex problem.

This is resolution by relational structure in a precise form: the endpoint retains all information relevant to the mismatch cost; the discarded kernel has a strictly positive cost; therefore every kernel component is forced to vanish at the optimizer. The map from u to s is many-to-one, so the reduction is not a lossless encoding of every path. It is lossless for this optimization problem because the fiber minimization has been proved.

### Theorem 3.2: the general finite-dimensional Gramian version

For a linear endpoint map \(C:\mathbb R^m\to\mathbb R^d\) and \(\gamma>0\), minimize
\[
J(u)=\frac12\|u\|^2+\frac\gamma2\|Cu-d\|^2.
\]
The Hessian is \(I+\gamma C^\mathsf TC\succ0\). Therefore
\[
u_*=C^\mathsf T(\gamma^{-1}I+CC^\mathsf T)^{-1}d.
\]
To verify the formula, use
\[
(I+\gamma C^\mathsf TC)C^\mathsf T
=C^\mathsf T(I+\gamma CC^\mathsf T).
\]
The large m-dimensional normal equation reduces to a d-dimensional boundary equation. The remaining cost is
\[
J_{\min}=\frac12d^\mathsf T(\gamma^{-1}I+CC^\mathsf T)^{-1}d.
\]
Here \(CC^\mathsf T\) is the reachability Gramian when C is the finite-horizon control map. In the hard endpoint limit, the problem is feasible precisely when \(d\in\operatorname{range}C\), and the minimum-norm solution is \(C^\mathsf T(CC^\mathsf T)^\dagger d\).

### Theorem 3.3: one common structure behind control, Gaussian marginalization, and network response

Let
\[
S(x,y)=\frac12x^\mathsf TAx+x^\mathsf TBy+\frac12y^\mathsf TDy,
\]
where A and D are symmetric and \(D\succ0\). Complete the square:
\[
S(x,y)=
\frac12x^\mathsf T(A-BD^{-1}B^\mathsf T)x
+\frac12(y+D^{-1}B^\mathsf Tx)^\mathsf TD(y+D^{-1}B^\mathsf Tx).
\]
Thus the same Schur complement
\[
A_{\rm eff}=A-BD^{-1}B^\mathsf T
\]
appears in three exact translations:

1. Minimizing over interior variables y yields the effective boundary action \(\frac12x^\mathsf TA_{\rm eff}x\).
2. Integrating a Gaussian yields
   \[
   \int_{\mathbb R^n}e^{-S(x,y)}dy
   =(2\pi)^{n/2}(\det D)^{-1/2}
   e^{-x^\mathsf TA_{\rm eff}x/2}.
   \]
3. Differentiating the minimized energy gives the boundary response \(p=A_{\rm eff}x\), the same form that occurs when eliminating interior potentials of a linear resistor network after fixing its gauge/ground.

The determinant factor is retained in the integral version. Dropping it would preserve the x-dependent quadratic term but not the whole partition function. This is an example of why a valid translation has to specify which consequences it preserves.

When \(D\) is singular, the kernel and the condition \(B^\mathsf Tx\in\operatorname{range}D\) identify the obstruction to a unique interior solution. This is useful negative-space information with an exact algebraic output. A nonlinear field theory requires new estimates; naming its elimination operation a lens does not provide those estimates.

## 4. Why strict real-height descent is insufficient, and how to repair it

The proposed strong-normalization statement is false without additional hypotheses.

### 4.1 Strict decrease is weaker than well-founded decrease

The infinite sequence
\[
1,\frac12,\frac14,\frac18,\ldots
\]
is strictly decreasing and nonnegative. A real-valued “energy” can decrease forever. By contrast, a natural-number ranking \(\rho\) with
\[
x\to y\quad\Longrightarrow\quad \rho(y)<\rho(x)
\]
gives at most \(\rho(x)\) steps from x. More generally the target order must be well-founded, or the decrease must be quantitatively bounded away from zero on reachable states.

### 4.2 Reversible translation and directed reduction are different operations

If both \(x\to y\) and \(y\to x\) are legal reductions, no strictly decreasing real height exists on both steps:
\[
h(y)<h(x)<h(y)
\]
is impossible. An isomorphism group can serve as the space of available representations. A normalization procedure must orient selected moves and supply a well-founded certificate. It cannot make every nonidentity isomorphism, together with its inverse, a descending rewrite.

### 4.3 Termination alone does not identify a unique normal form

Consider the three-state system
\[
s\to a,\qquad s\to b,
\]
with a and b distinct and irreducible. Rank s by 1 and both sinks by 0. Every computation terminates, but two normal forms remain.

A sufficient additional condition is confluence: if x reaches y and z, there is a common state w reachable from both. Two irreducible descendants must then be equal. This elementary proof is formalized in the Lean module. For a terminating system, local confluence is enough by Newman's lemma; the present code uses full confluence as an explicit hypothesis rather than silently assuming the local-to-global theorem.

### 4.4 A normal form is not automatically a complete invariant

Let \(\kappa:X\to C\) be the declared consequence of interest. Require
\[
x\to y\Longrightarrow\kappa(x)=\kappa(y).
\]
This proves soundness of every finite reduction. It does not prove that two states with the same consequence reduce to the same normal form: they could inhabit disconnected components.

A precise completeness condition is
\[
\kappa(x)=\kappa(y)
\Longrightarrow
\exists z,\quad x\to^*z\ \text{and}\ y\to^*z.
\]
If normal forms exist, this condition and soundness prove
\[
\operatorname{nf}(x)=\operatorname{nf}(y)
\quad\Longleftrightarrow\quad
\kappa(x)=\kappa(y).
\]
This is a strong theorem of lawful representation. It identifies exactly what has to be proved to turn “indistinguishable in consequence” into a normal-form decision principle.

## 5. Canonical height gives a useful arithmetic repair, with explicit limits

Let \(f:\mathbb P^1\to\mathbb P^1\) have degree \(d\ge2\) over a number field. With logarithmic Weil height h, its canonical height satisfies
\[
\widehat h_f(P)=\lim_{n\to\infty}d^{-n}h(f^n(P)),\quad
\widehat h_f(f(P))=d\widehat h_f(P),\quad
|\widehat h_f(P)-h(P)|\le C_f.
\]
These are statements for a polarized algebraic dynamical system, not a generic category of lenses. See [Call–Silverman, Canonical heights on varieties with morphisms](https://www.numdam.org/item/CM_1993__89_2_163_0/).

Forward iteration increases positive canonical height. Passing to an inverse branch decreases it, but does not force termination.

### Exact arithmetic counterexample to unrestricted height normalization

Take \(f(z)=z^2\), so \(\widehat h_f=h\). Set
\[
\alpha_k=2^{1/2^k}\quad(k\ge0).
\]
Then \(f(\alpha_{k+1})=\alpha_k\), and
\[
h(\alpha_k)=2^{-k}\log2>0.
\]
Every inverse step strictly decreases height, yet the sequence is infinite. Eisenstein's criterion at 2 gives
\[
[\mathbb Q(\alpha_k):\mathbb Q]=2^k.
\]
The missing quantity is arithmetic degree. This example locates the failure exactly rather than merely saying the height proposal is incomplete.

Similarly, the zero-height preperiodic set is not finite over \(\overline{\mathbb Q}\): all roots of unity are preperiodic for z². The finite statement is over a fixed number field, or under a uniform degree bound. Northcott's property and its use in proving zero-height/preperiodic equivalence are stated explicitly in [DeMarco's course notes, Section 12.3](https://people.math.harvard.edu/~demarco/Math274/Math274_LectureNotes_draft.pdf).

### Theorem 5.1: finite-degree height normalization

Fix \(D\ge1\), \(H\ge0\), and f as above. Let
\[
S_{D,H}=\{P\in\mathbb P^1(\overline{\mathbb Q}):
[\mathbb Q(P):\mathbb Q]\le D,\quad\widehat h_f(P)\le H\}.
\]
Suppose a reduction relation stays in \(S_{D,H}\) and strictly lowers \(\widehat h_f\) at every step. Then every reduction terminates.

**Proof.** Since \(h(P)\le H+C_f\), Northcott implies S is finite. Strict descent prevents repetition. Equivalently,
\[
\rho(P)=\#\{Q\in S_{D,H}:\widehat h_f(Q)<\widehat h_f(P)\}
\]
is a natural-number ranking. The previous Lean theorem applies to this ranking once the arithmetic hypotheses have been supplied. \(\square\)

This repairs the strong-normalization program, but the degree bound and invariance of the admissible set are substantive mathematical obligations.

### A quantitative version

Suppose an explicit \(C_f\) is known. Put
\[
B=\left\lceil2^D\exp(D(H+C_f))\right\rceil.
\]
For every finite \(\alpha\in S_{D,H}\), its primitive minimal polynomial
\[
a_eX^e+\cdots+a_0,\qquad e\le D,
\]
has coefficients bounded in absolute value by B. Indeed, its Mahler measure is
\[
|a_e|\prod_i\max(1,|\alpha_i|)=e^{e h(\alpha)}
\le e^{D(H+C_f)},
\]
and the elementary symmetric expansion bounds each coefficient by \(2^D\) times this measure. Therefore
\[
\#S_{D,H}
\le
1+\sum_{e=1}^{D}e(2B+1)^{e+1}.
\]
The extra 1 covers infinity. This deliberately loose explicit bound bounds every strictly decreasing chain length after subtracting 1.

If a one-step height distortion bound
\[
|h(f(P))-d\,h(P)|\le C_0
\]
is available, the defining limit telescopes to \(C_f\le C_0/(d-1)\). Thus the height program can lead to a finite certificate rather than only an existence argument. An executable normalizer still needs decidable legal moves and an effective strategy for choosing them; an abstract real comparison is not automatically a computable test.

### Theorem 5.2: lawful canonical-height transport under semiconjugacy

Let f and g be rational maps of common degree \(d\ge2\), and let \(\pi:\mathbb P^1\to\mathbb P^1\) have degree \(e\ge1\), all over a number field, with
\[
\pi\circ f=g\circ\pi.
\]
Then
\[
\widehat h_g(\pi(P))=e\,\widehat h_f(P).
\]

**Proof.** The ordinary height transformation law is \(h(\pi(Q))=e h(Q)+O(1)\), uniformly in Q. Consequently
\[
d^{-n}h(g^n(\pi(P)))
=d^{-n}h(\pi(f^n(P)))
=e\,d^{-n}h(f^n(P))+O(d^{-n}).
\]
Take the limit. \(\square\)

For a Möbius conjugacy, e=1 and the correctly transported canonical heights agree exactly. For an arbitrary geometric lens without semiconjugacy, this equality has no reason to hold. For a finite map with e>1, preimages and arithmetic degrees must also be tracked.

## 6. A real bridge visible in the proposed differential masses

The appearance of differential masses in the archive suggests a valid piece of connective mathematics. It does not reveal a proof of abc or Vojta.

### Theorem 6.1: coordinate-invariant mass of a pluricanonical differential

Let m be a positive integer and \(\omega=f(z)(dz)^{\otimes m}\) on a complex curve. The density
\[
|\omega|^{2/m}:=|f(z)|^{2/m}\,dA_z
\]
is coordinate-independent. Under \(w=w(z)\),
\[
f_z(z)=f_w(w(z))(w'(z))^m,\qquad
dA_w=|w'(z)|^2dA_z.
\]
Hence the two local densities coincide. Its total mass, when finite, obeys
\[
M(c\omega)=|c|^{2/m}M(\omega).
\]
Thus \(q(\omega)=M(\omega)^{m/2}\) is homogeneous of degree one.

For m=1 this is the L² norm; for m=2 it is an L¹ norm. For m>2 it is generally an Lᵖ quasi-norm with \(p=2/m<1\), and the triangle inequality is not automatic. On disjoint unit-mass supports, \(q(\omega_1+\omega_2)=2^{m/2}>2=q(\omega_1)+q(\omega_2)\). Restriction to a particular finite-dimensional holomorphic space needs its own analysis; calling every such quantity a norm conceals a hypothesis.

### Theorem 6.2: determinant-line mass still makes sense without an inner product

Let V be a finite-dimensional complex vector space of dimension \(r\ge1\), and let q be continuous, positive off zero, and absolutely homogeneous. Define for nonzero \(\xi\in\bigwedge^rV\)
\[
q_{\det}(\xi)=
\inf_{v_1\wedge\cdots\wedge v_r=\xi}\prod_{i=1}^r q(v_i).
\]
Then \(0<q_{\det}(\xi)<\infty\), it is independent of the chosen frame, and
\[
q_{\det}(a\xi)=|a|q_{\det}(\xi).
\]

**Proof.** Choose any Hermitian norm temporarily. Compactness of its unit sphere gives \(c\|v\|\le q(v)\le C\|v\|\) for constants c,C>0. Hadamard's inequality gives
\[
\prod_iq(v_i)\ge c^r\prod_i\|v_i\|
\ge c^r\|\xi\|_{\det}>0.
\]
A single frame gives the finite upper bound. Multiplying one vector by a gives one inequality in the scaling law; scaling back gives the reverse. Basis changes with determinant 1 enumerate exactly the same frames. \(\square\)

This establishes a controlled passage from coordinate-invariant differential densities to a determinant-line size, even when the original object is not Hilbertian. The archive's BMY file explicitly declares analogous mass, wedgeNorm, and detDegree constructions, together with unproved identities guaranteeing their finiteness and compatibility in its scheme-theoretic setting. The theorem above addresses a classical finite-dimensional analytic model; it does not fill those formal placeholders.

The next global step would require compatible integral lattices at finite places and a theorem relating their determinant degree to the desired conductor/height inequality. A product formula can make a completed degree independent of a rescaled rational frame. It does not itself provide the missing inequality. This is a concrete candidate interface for an adelic extension of RWLC.



---

# Part VII. The connective theory and its next acquisition target

## 7. The connection to the existing structural-mathematics program

The prior corpus organized source-derived interfaces, allowed continuations, residual distinctions, and the cost of acquiring a sufficient representation. The present work supplies analytic and arithmetic instances of that same construction.

The curve tower resembles an exact retained/residual decomposition. Norm recovers the old component up to multiplication by \(m\); the connected kernel contains the new component. On rational Tate modules, multiplication by \(m\) is invertible, producing an actual projection

\[
e=\frac1m\,\pi^*\pi_*,
\qquad e^2=e.
\]

It commutes with good-prime Frobenius. Thus the division into old and new arithmetic is operator-closed for this receiver and its continuation. In an integral Tate module with coefficient prime \(\ell\mid m\), this projector can require denominators; integral precision must be retained separately. Here the coefficient prime \(\ell\) is distinct from the prime \(p\) of good reduction. This is the same kind of issue that appears in the corpus’s \(p\)-adic finite-rank interfaces.

The transfer example supplies an explicit spectral residual. A finite coefficient truncation has a certified trace-norm tail, while a finite moment space is exactly invariant for the corresponding observations. The two compression methods have different warrants.

The adelic example supplies a source constraint that cannot be erased. A real contraction changes which denominators are possible unless the finite-place support moves with it. The theta identity is valid because both the values and their admissible rational source set transform coherently.

The cotangent lens supplies the reverse pullback of a requested consequence through a forward computation. It computes sensitivities by the chain rule. When paired with a strictly convex quadratic action, eliminating interior variables yields a unique optimum. Without convexity or a suitable global certificate, stationarity alone does not force optimality.

### 7.1 A precise answer to “solving without calculating the interior”

Let a problem have feasible objects \(x\), interface \(C(x)\), and requested consequence \(q(x)=\bar q(C(x))\). Suppose the feasibility constraints imply that every attainable interface belongs to a set \(B\), and suppose \(\bar q\) is constant on the attainable portion of \(B\). Then the consequence is forced without choosing or reconstructing an interior object.

This statement needs both an existence warrant and a coverage warrant. An empty candidate set forces every universal statement vacuously. A set \(B\) that omits a lawful interface cannot certify the original problem.

The quadratic-control example gives a constructive version: strict convexity eliminates the kernel, and the remaining boundary linear system has one solution. The Jacobian tower gives a different version: the old Frobenius factor is forced by a commuting idempotent, even though the new factor need not have been calculated. In both cases, the relational structure determines a consequence before all internal data are known.

## 8. What remains a research target

These constructions establish several exact connections. They do not establish the missing proofs in the December statement archive, an effective subspace theorem, or a Yang–Mills infrared contraction estimate.

For the Frobenius determinant, a source-derived interface is now constructed in the acquisition chapter: the rotation characters determine permutation cycles, and finite Jacobi sums acquire their basis-invariant cycle products. These products determine the determinant and every extension-field point count. Their Gauss-sum magnitudes also force the finite-field square-root spectral modulus. The sums can require fields of size \(p^{r_O}\), so this is not a uniform polynomial-time complexity claim.

The broader continuation is to extend this acquisition to richer arithmetic observers on the growing curve tower. The ingredients are now explicit:

1. the morphisms \(C_{mn}\to C_n\);
2. differential pullback and trace;
3. the old/Prym projectors;
4. their fields of definition and denominator primes;
5. Frobenius matrices on the retained pieces;
6. a chosen arithmetic consequence, such as a local zeta factor or a bounded collection of periods.

For an observer that only asks about the old factor, the new Prym directions can be excluded with a proof. For an observer that asks about all periods or a new prime-sensitive inequality, they may be essential. The discriminator is the operator action on the requested observation, not a judgment that the new detail is visually small.

An ambitious claim can now be stated in a way that admits proof or counterexample: **for a specified family of arithmetic observers and allowed tower operations, can its closed observation module be acquired with cost controlled by the retained arithmetic dimension, rather than the full genus?** The maps above provide the source of such an interface. The growth of the CM algebra and the denominator primes identify what a uniform bound must control.

This is a focused extension of the existing finite-rank acquisition program. It carries the recursive visual intuition into exact algebraic geometry, local arithmetic, and operator theory, while making the conditions for any further collapse explicit.


---

# Part VIII. Source audit and verification scope

## 1. What the December 7 statement release actually supplies

I fetched all 41 statement files and all five comparison files from Riccardo Brasca's repository, pinned to commit **cf33598912f22fb27710f3dc09dba2623aa1c0af**. The repository identifies its statement directory as an unmodified copy of Alpöge's release. The locally saved bytes match every Git blob SHA in that pinned repository tree. The 41 statement files contain exactly **7,424 lines**, **41 occurrences of sorry**, and **41 top-level theorem declarations**, all named statement. There are no custom axiom declarations, custom macro declarations, or comment markers. Three small proof terms occur inside definitions; the correct statement is that no proof of any main Statement proposition is supplied, rather than that no proof syntax occurs anywhere.

The direct compressed archive at alpo.ge returned HTTP 403. Its reported SHA-256 is retained in the inventory as **reported, not independently computed**. The Git-copy integrity checks do not establish the compressed archive's hash. I did not compile the Mathlib project: it targets Lean/Mathlib 4.33.1, whereas the available local kernel used for my new logical module is Lean 4.19.0 with Std.

These observations agree with the explicit status on [Waterloo's description page](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/) and [Brasca's repository](https://github.com/riccardobrasca/statements_12_07/tree/cf33598912f22fb27710f3dc09dba2623aa1c0af). Waterloo says its companion reconstruction is conjectural, that it has not established truth, and that its descriptive audit did not compile the source or verify all custom notions against the classical definitions.

### 1.1 The crucial distinction between three standard axioms and a placeholder

Lean's three usual logical axioms are propext, Classical.choice, and Quot.sound. The expression sorry elaborates to a term depending on **sorryAx**, which is different. A kernel may accept such a declaration while correctly reporting its admitted dependency. Thus:

\[
\text{successful elaboration/build with sorry}
\;\not\Rightarrow\;
\text{a proof from the three standard axioms}.
\]

I independently compiled a four-line Std demonstration asserting False with a sorry placeholder. It exited successfully, warned about the missing proof, and printed its sole dependency as sorryAx. This is a demonstration of the distinction, not a criticism of the honest label “statements only.” Lean's own [proof-validation documentation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) explains the same dependency test.

The new normalization development in Section 7 has no placeholders or custom axioms. That small development is separate from the unproved number-theory statements.

### 1.2 What the comparison files prove conditionally

The five files in Comparison contain proof bodies and no sorry tokens. Their theorem signatures explicitly take a Statement proposition as a hypothesis. Reading the current source yields:

| Comparison | Precise role |
|---|---|
| ABC | The explicit rational abc statement implies three formal-conjectures variants: finiteness of exceptions, a constant-multiple bound, and the quality formulation. |
| Erdos52 | The stated sum-product proposition implies the corresponding formal-conjectures Erdős problem. |
| ExtendedRiemannHypothesis | The stated entire continuation and zero-location condition implies the formal-conjectures ERH formulation. |
| Mathoverflow21003 | The FueterPolyaConjecture Statement implies the **negation** of the existence of a polynomial bijection in that formal-conjectures question. This is a conditional negative answer, not an inconsistency between two proved theorems. |
| SerreUniformity | The source derives the general uniformity statement with an additional CM-classification hypothesis. It does not derive the sharp bound 37 from its much larger explicit bound. |

All five include axiom-audit commands. I read those source checks but did not independently replay the Lean 4.33.1 project.

For example, the rational abc implication can be understood completely without accepting abc. Write
\[
K_n=2^{2^{2^{12n+90}}},\qquad
R=\operatorname{rad}(abc)\ge1.
\]
The proposed antecedent is
\[
c\le K_nR^{1+1/(n+1)}
\quad\text{for all }n\ge0.
\]
Given \(\varepsilon>0\), choose \(n\) with \(1/(n+1)<\varepsilon\). Then
\[
c<(K_n+1)R^{1+\varepsilon}.
\]
This is a valid conditional reduction. It supplies no instance of the antecedent.

### 1.3 Corrections to the supplied forensic narrative

The actual ArtinHolomorphy file uses ten **public Mathlib imports**: number fields, Dedekind zeta functions, Frobenius, inertia invariants, determinants, ideal norms, infinite products, complex powers, and calculus. It does define its Euler-factor condition explicitly, but the statement that it does not import Mathlib is incorrect.

“Forty-one statements” means 41 top-level theorem files. Many Statement definitions are conjunctions of numerous propositions. SkolemPositivity has ten top-level clauses; SharpMordellConjecture has eight large clauses, themselves containing many claims. The complete declaration names, imports, hashes, source links, and scope descriptions are preserved in claims_manifest.json. Treating the archive as precisely 41 atomic mathematical claims loses information.

The file inventory contains no public definition named “absolute shtuki.” The occurrence of masses, determinant degrees, logarithmic differentials, Lie lattices, and named constants is evidence about the language of the proposed statements. It does not establish a dependency graph for an unpublished proof, identify a unique missing definition, or prove that all conclusions arise from one engine.

The separately released November RH/Dirichlet-GRH work and the December statement-only archive require separate evidence ledgers. The presence or certification of the former cannot fill the latter's placeholders.



---

## 7. Independently checked logical deliverable

The file RWLCNormalization.lean is a **199-line, Std-only development with 16 proved theorems**, checked with Lean 4.19.0. The companion receipt records the compiler hash, source hash, return codes, exact theorem list, and output of every axiom audit.

Its coverage is deliberately precise:

- Dependent forward/backward interfaces compose associatively and have identities.
- Consequences explicitly preserved by one-step reduction are preserved by finite paths.
- A natural-number ranking gives well-foundedness, excludes infinite paths and inverse cycles, and gives normal-form existence.
- Confluence makes reachable normal forms unique.
- Completeness for equal consequences makes equality of normal forms equivalent to equality of consequences.
- A concrete terminating fork disproves uniqueness from termination alone.

Eleven theorems have no axiom dependencies. Five use subsets of the three standard Lean axioms. No theorem depends on sorryAx; no native-evaluation axiom or custom axiom appears. The code does **not** formalize Northcott, canonical heights, smooth derivatives, stationary phase, control theory, or any of the 41 number-theory propositions.



---

## Appendix A. Source-level inventory of all 41 theorem files

Every row below has the same main-proof status: **Statement admitted by sorry; no proof supplied**. The line counts and named clauses come from the pinned source bytes, not a secondary summary. The scope labels are descriptions of propositions, not assertions of their truth. Full imports, declaration inventories, hashes, pinned source links, and status flags are in claims_manifest.json.

| # | File | Lines | Proposition described in the source |
|---|---|---:|---|
| 1 | ExtendedRiemannHypothesis | 16 | Entire continuation of (s−1)ζ_F(s) for every number field, with positive-real-part zeros constrained to the critical line. |
| 2 | DedekindConjecture | 26 | Entire quotient for extensions and a second entire compositum/intersection quotient. |
| 3 | ArtinHolomorphy | 62 | Euler-factor existence and an entire continuation for each nontrivial irreducible finite-dimensional Galois representation. |
| 4 | AbcInequalityRationals | 51 | Rational abc with slope 1+1/(n+1) and an explicit height-three exponential tower. |
| 5 | AbcInequalityFields | 89 | Three number-field abc formulations with discriminant and degree terms. |
| 6 | AbcInequalityRelative | 72 | Relative-degree abc plus all-field slope-two and slope-one bounds. |
| 7 | SzpiroConjecture | 195 | Number-field and rational discriminant/conductor estimates and a computable constant. |
| 8 | SzpiroConjectureSharp | 255 | Sharper discriminant, j-height and generalized Szpiro bounds, plus rational specializations including Tamagawa terms. |
| 9 | HeightConjecture | 312 | Bounds for stable and Néron heights, stability of the declared degree, sharpness, and existence in families. |
| 10 | BogomolovMiyaokaYau | 331 | Computable Parshin-style bounds plus section, degree, node, rank and fibre identities and a global-model clause. |
| 11 | EffectiveRoth | 29 | Explicit denominator threshold beyond which rational approximation has the stated Roth lower bound. |
| 12 | EffectiveRidout | 55 | Explicit approximation lower bound including finitely many p-adic factors. |
| 13 | EffectiveSubspace | 77 | A small-height hyperplane containing a sufficiently large-height solution to a simultaneous local-form inequality. |
| 14 | MordellPlaneCurves | 72 | Explicit coordinate-height bound for plane models with genus encoded by valuation/Riemann–Roch data. |
| 15 | EffectiveMordell | 123 | Plane-curve height bound plus compatibility of its genus descriptions; a further JointStatement is defined but not the theorem target. |
| 16 | EffectiveMordellSharp | 126 | Smooth-plane and superelliptic estimates, plus all-degree Mordell and Siegel forms. |
| 17 | SharpMordellConjecture | 787 | Eight large packages concerning pointed curves, discs, canonical/Weil heights, comparisons, constants, families and Laurent rings. |
| 18 | EffectiveShafarevich | 104 | A small defining model for curves with prescribed good-reduction data, with Ackermann bound. |
| 19 | ShafarevichVarieties | 245 | Hypersurface and higher-dimensional variants for good reduction, models and counts. |
| 20 | EffectiveFaltings | 124 | Existence of a bounding function for points off subgroup translates, together with addition-law existence. |
| 21 | EffectiveFaltingsCosets | 433 | Explicit coset, boundary and abelian/semiabelian bounds; Ackermann and equation-weight clauses. |
| 22 | UniformMordellCount | 75 | Uniform rational-point count in terms of genus and field degree. |
| 23 | UniformMordellCountSharp | 118 | Ackermann-11 point count and a separate small-model conclusion when sufficiently many points exist. |
| 24 | VojtaConjecture | 390 | Explicit truncated height/counting inequalities in fixed-degree and all-degree forms. |
| 25 | BombieriLangConjecture | 228 | Bounded exceptional equations for general-type varieties and a logarithmic finiteness clause. |
| 26 | BombieriLangHypersurface | 194 | Single-exceptional-hypersurface bounds from forms or equations plus existence of sized input data. |
| 27 | BombieriLangHeights | 428 | Height/hyperbolicity bounds formulated with logarithmic forms, equation data and explicit computation clauses. |
| 28 | UniformBombieriLang | 104 | Uniformity, Lang and point-count packages for families of general-type varieties. |
| 29 | ZilberPinkConjecture | 315 | Pure and mixed Shimura optimal/atypical intersection assertions with effective bounds. |
| 30 | ZilberPinkHeights | 397 | Heights of pure/mixed Shimura models and optimal subvarieties, with equation/field complexity bounds. |
| 31 | LangSilvermanConjecture | 381 | Canonical-height lower bounds, bounds over the ground field, regulator terms and a height-gap/counting package. |
| 32 | TorsionConjecture | 90 | Polynomial-in-degree torsion bound at fixed dimension, a CM-fixed torsion clause and CM-field properties. |
| 33 | SerreUniformityQuestion | 113 | Four Galois-image uniformity clauses, including rational curves above 2^(2^161); its non-CM predicate uses lattices. |
| 34 | ClassGroupsAndFields | 142 | Five- and six-exponential packages for fields unramified outside a set, discriminant multiplicity, near-linear counts, Malle upper bounds and class-group torsion. |
| 35 | FourTermEquation | 39 | Explicit height bound off cancelling-pair lines for four-term power equations, N≥7 and N≠8. |
| 36 | FueterPolyaExplicit | 21 | Injectivity of (x,y)↦x^n+3y^n on rational pairs for odd n above six iterated exponentials applied to 421. |
| 37 | FueterPolyaConjecture | 284 | Integer pairing uniqueness/nonexistence and rational non-bijection/injection packages; the filename combines distinct questions. |
| 38 | PolynomialValues | 58 | Sparse bounded-below integer polynomial values and degree-two/rational-slope restrictions for sector packing. |
| 39 | ErdosSzemeredi | 65 | Three-set sum/product alternative and many-term sum-product bounds over bounded-degree number fields. |
| 40 | SkolemProblem | 183 | Seven clauses on decidability, zero sets, explicit thresholds, computability, eventual periodicity and positivity. |
| 41 | SkolemPositivity | 215 | Ten clauses on class decomposition, effective sign thresholds and several positivity/ultimate-positivity regimes. |


---

# Part IX. Acquiring the consequences that solve a problem

This extension pushes the existing mathematics into factoring, gauge spectra, and stochastic absorption. The shared operation is explicit: retain a set of source-derived observations, calculate how lawful operations leave and re-enter their span, and acquire the residual information needed to force the requested consequence.

The results are stronger than an analogy between separate subjects. An integer Pell matrix actually supplies a modular factor witness. A source-derived return enclosure actually proves a gap for an infinite-dimensional SU(2) one-plaquette Hamiltonian. A positive Gram residual actually decides whether a finite set of directions closes under every subsequent operator word. A Markov return law actually determines target absorption while retaining a separate escape probability, even when the eliminated full operator has no bounded inverse.

## Results established in this extension

| Construction | Acquired consequence | Exact scope |
|---|---|---|
| Unit-pivot observer acquisition over \(\mathbb Z/N\mathbb Z\) | A proper gcd factor, or a certified free interface preserving all future word observations | Explicit finite-dimensional operators and observations |
| Pell/norm-one torus, with a Cayley-acquired seed | A factor test and an exact conditional success probability | Known modular operations; the local-order success condition is stated and proved |
| Literal commutator defect | Arithmetic rank separation and real coercivity from the same equations | The coefficient system determines which certificate is valid |
| Positive Gram/Hankel residual | Exact cyclic closure, all future moments, and a finite spectral-sector certificate | Exact zero residual; density or a separate residual bound for a full-space conclusion |
| Physical Schur return and its finite moments | A full-space contraction certificate or a reconstructed violating state | The omitted sector has a certified bound below the proposed threshold |
| Kinetic return bracket for a finite gauge graph | Exact spectral inertia below a threshold without enumerating the omitted Hilbert space | Fixed graph, coupling, and source Hamiltonian |
| Seven SU(2) character modes with the entire tail enclosed | Unique ground and \(E_1-E_0>1731053/154045\) | The dimensionless one-plaquette Hamiltonian specified below |
| Monotone stochastic return with explicit escape output | Exact target-hitting probability and a complete finite-boundary absorption criterion | Actual transition law; all-state claims also need interior coverage |

The classical foundations include Pollard–Williams group factoring, Schur/Feshbach elimination, positive moment problems, representation theory, and stochastic complementation. The contribution of this extension is to prove and execute their common source-acquisition structure, to retain the precision and norm information required by each destination problem, and to give exact counterexamples when a proposed compression omits a consequential distinction. No priority claim is made for the classical tools.

## What the connection to the earlier geometry now does

The Pell unit \(3+2\sqrt2\), already related to the normalized exclusion area and modular geodesic, has an integer multiplication matrix. Over the reals it describes hyperbolic growth; modulo a prime it belongs to a finite torus of order \(p-(2/p)\). Reduction preserves its polynomial identities. A selected power can therefore become scalar at one hidden prime component while remaining nonscalar at another. The resulting nonunit coefficient reveals a factor.

The earlier return-operator and observer-closure work supplies the other half. In gauge theory, eliminating an interior leaves an energy-dependent self-energy. Its value determines the reduced spectral equation; its derivative determines the physical norm of the reconstructed state. Thus a lawful representation retains both the equation and the information required to interpret its solutions.

The earlier finite-field curve calculation remains valid with known primes. It is not silently used as an oracle for an unknown prime divisor. The factoring construction acquires every operational input directly over the composite ring.

## The next two substantial quantitative theorems

For factoring, the next target is a source-dependent family of filters whose hidden-component ranks or vanishing depths separate with a broadly controlled total cost. The present torus construction supplies a proved success law under explicit local-order conditions. It does not establish a uniformly efficient separating filter for every composite integer.

For four-dimensional Yang–Mills, the next target is a physical-block return certificate whose excitation bounds, coupling, reconstructed norm, and gluing error remain uniform in physical units as spatial volume grows and lattice spacing tends to zero. The finite-graph theorem supplies a source-exact method and proves that certificates exist at fixed graph and coupling. The one-plaquette calculation executes that method; continuum uniformity is a further theorem.

These targets share a disciplined form: acquire the distinction that matters from the actual source, prove closure under every operation that can expose it, and carry the costs and residual bounds through translation.


## Finite closure and spectral certificates

**Research date:** 9 December 2026, America/Resolute.  
**Status:** mathematical propositions with full proofs and exact rational/modular checks. These establish interface acquisition and its limitations. They do not establish a continuum Yang–Mills gap or a new general polynomial-time factoring algorithm.

## 1. The common operation is residual elimination, with different certificate laws

The useful connection between factoring and the spectral-gap problem is more precise than a shared diagram or a shared word such as “symmetry.” Both admit the following actual computation:

1. Acquire a small family of source-generated directions.
2. Express the effect of a lawful operation in those directions.
3. Calculate what remains after that expression.
4. Decide whether the remainder is zero, is a new distinction to acquire, or supplies the desired certificate.

In a Hilbert space, a squared norm can certify that the remainder is zero. Over a composite residue ring, noninvertibility can instead expose different behavior at different unknown prime factors. The formulas for eliminating a block are the same; the laws that interpret the remainder are different. That difference is mathematically necessary, as the explicit finite-field counterexample below demonstrates.

This is an acquisition procedure for a consequence-sufficient interface. Its cost is controlled by how large the acquired interface becomes and by the cost of obtaining its exact entries. A theorem about the size of an interface is not yet a theorem that its entries are easy to acquire.

## 2. A finite Gram certificate closes every future word

Let \(\mathcal H\) be a complex Hilbert space and let \(A_1,\ldots,A_s\) be bounded operators. Fix linearly independent vectors \(x_1,\ldots,x_r\), and write

\[
X:\mathbb C^r\longrightarrow\mathcal H,
\qquad Xc=\sum_{i=1}^r c_i x_i.
\]

Put

\[
G=X^*X>0,
\qquad
B_j=X^*A_jX,
\qquad
F_j=X^*A_j^*A_jX,
\]

\[
C_j=G^{-1}B_j,
\qquad
D_j=F_j-B_j^*G^{-1}B_j.
\]

The entries of these matrices are finite source pairings. In particular, \(F_j\) records the norm and mutual inner products of the actual images \(A_jx_i\), not just their projections back onto the retained vectors.

### Theorem C1 — Exact closure from finite residual matrices

Let \(K=\operatorname{ran}X\) and let \(P=XG^{-1}X^*\) be its orthogonal projection. Then

\[
R_j:=A_jX-XC_j=(I-P)A_jX,
\]

\[
\boxed{D_j=R_j^*R_j\succeq0.}
\]

Consequently, the following conditions are equivalent:

\[
D_j=0;\qquad R_j=0;\qquad A_jK\subseteq K.
\]

If they hold for every generator, then for every finite word \(w=j_m\cdots j_1\),

\[
A_{j_m}\cdots A_{j_1}X
=XC_{j_m}\cdots C_{j_1}.
\]

Thus for any retained initial vector \(Xc\) and any output functional \(q\), the entire word consequence is

\[
q(A_wXc)=(qX)C_wc.
\]

**Proof.** Since \(G=X^*X\) is positive definite, \(P^2=P=P^*\), with range \(K\). The displayed formula for \(R_j\) follows directly. Expanding its Gram matrix gives

\[
R_j^*R_j
=X^*A_j^*A_jX-X^*A_j^*XG^{-1}X^*A_jX
=F_j-B_j^*G^{-1}B_j.
\]

A linear map into a Hilbert space is zero exactly when its Gram matrix is zero: for every coefficient vector \(c\), \(\|R_jc\|^2=c^*D_jc\). This proves the equivalences. The word identity follows by induction on word length. Applying \(q\) proves the last assertion. \(\square\)

### What is acquired, and what is not

If the starting vectors are a prescribed collection of source states, iteratively adjoining a nonzero vector \(R_jc\) acquires their smallest common invariant subspace. Each addition increases the dimension by at least one. If that subspace has finite dimension \(r_*\), exact arithmetic terminates after at most \(r_*-r\) additions. One can use actual source-word images as basis candidates instead: \(A_jx_i\) differs from its residual only by a known retained combination.

The procedure acquires a vector space of dimension \(r_*\), rather than first acquiring the full algebra of operators, whose dimension can be as large as \(r_*^2\). This is a genuine distinction in the size of the mathematical object being constructed. It does not bound the cost of evaluating an oracle pairing such as \(\langle x_i,A_j^*A_jx_k\rangle\).

For a consequence observer rather than a prescribed initial state, apply the same construction to the adjoint operators and the Riesz representatives of the observers. Closure under \(A_j^*\) then makes the annihilator of the acquired observer space invariant under each \(A_j\). This is the quotient construction established earlier, now equipped with a finite residual certificate.

### A nonzero residual supplies the next exact distinction

If \(D_j\ne0\), there is a vector \(c\) with \(c^*D_jc>0\). The vector \(A_jXc\) lies outside the retained space, and its distance from that space is exactly

\[
\operatorname{dist}(A_jXc,K)^2=c^*D_jc.
\]

This is a source-derived witness that the proposed interface is not closed. An apparent compression failure becomes the next basis direction to acquire.

## 3. Exact finite moments can close a spectral sector

Let \(T=T^*\) satisfy \(0\preceq T\preceq I\), and fix \(v\in\mathcal H\). Define the moments

\[
m_k=\langle v,T^kv\rangle.
\]

For an integer \(r\ge1\), suppose the Krylov Gram matrix

\[
H_r=(m_{i+j})_{0\le i,j<r}
\]

is positive definite. Set

\[
b=(m_r,m_{r+1},\ldots,m_{2r-1})^T,
\qquad c=H_r^{-1}b,
\]

\[
p_r(t)=t^r-\sum_{i=0}^{r-1}c_it^i,
\qquad
\delta=m_{2r}-b^*H_r^{-1}b.
\]

### Theorem C2 — Flatness forces a polynomial relation

One has

\[
\boxed{\delta=\|p_r(T)v\|^2\ge0.}
\]

If \(\delta=0\), the space

\[
K_r=\operatorname{span}\{v,Tv,\ldots,T^{r-1}v\}
\]

is invariant under \(T\). Every future moment satisfies the exact recurrence

\[
m_{k+r}=\sum_{i=0}^{r-1}c_i m_{k+i},
\qquad k\ge0.
\]

The whole cyclic spectral measure of \(v\) is supported on the \(r\) distinct real roots of \(p_r\), all in \([0,1]\). The weights are positive and are uniquely determined by the first \(r\) moments.

**Proof.** The vector \(\sum c_iT^iv\) is the orthogonal projection of \(T^rv\) onto \(K_r\): the normal equations are exactly \(H_rc=b\). Its squared residual norm is the Schur complement \(\delta\). If this is zero, \(p_r(T)v=0\). Applying \(T^k\) and pairing with \(v\) gives the recurrence. Every basis vector except the last already maps to the next one; the polynomial relation closes the last image. Hence \(K_r\) is invariant, and because \(T\) is self-adjoint it is a reducing subspace.

On this \(r\)-dimensional subspace, \(v\) is cyclic. A self-adjoint operator with a cyclic vector has simple spectrum: if an eigenspace had dimension at least two, a nonzero vector in it could be chosen orthogonal to \(v\), and it would then be orthogonal to every \(T^kv\), contradicting cyclicity. Thus \(T|_{K_r}\) has \(r\) distinct eigenvalues. They lie in \([0,1]\), and each is a root of \(p_r\). Its degree is \(r\), so these are precisely its roots. Cyclicity makes every spectral weight nonzero; positivity makes it positive. The Vandermonde system for the first \(r\) moments determines the weights uniquely. \(\square\)

This is the one-variable operator form of the relationship between positive moment matrices, exact Krylov termination, and finitely atomic spectral measures. General flat moment problems are developed in Curto–Fialkow; the numerical matrix–moment–quadrature connection is developed by Golub–Meurant. The proof here is supplied explicitly and needs no claim that an approximate zero is an exact zero.

### Corollary C2a — A finite gap certificate for the entire closed cyclic sector

Put

\[
H_r^{(1)}=(m_{i+j+1})_{0\le i,j<r}.
\]

Under \(\delta=0\),

\[
\boxed{H_r^{(1)}\preceq qH_r
\quad\Longleftrightarrow\quad T|_{K_r}\preceq qI.}
\]

Indeed, for \(w=\sum_i a_iT^iv\),

\[
\langle w,Tw\rangle=a^*H_r^{(1)}a,
\qquad
\|w\|^2=a^*H_ra.
\]

If \(T=e^{-t_*H}\), \(K_r\subseteq\Omega^\perp\), and \(0<q<1\), this implies

\[
H|_{K_r}\succeq-\frac{\log q}{t_*}I.
\]

It proves the gap of that entire cyclic sector, not merely of its finite compression. The exact zero residual is what changes the conclusion.

### Corollary C2b — A rational resolvent, acquired without diagonalization

Let \(C\) be the companion matrix describing multiplication by \(T\) on the ordered basis \(v,Tv,\ldots,T^{r-1}v\). Its first \(r-1\) columns shift the basis, and its last column is \(c\). For \(z\) outside the spectrum,

\[
\langle v,(zI-T)^{-1}v\rangle
=e_0^*H_r(zI-C)^{-1}e_0.
\]

Thus the scalar resolvent, every future moment, and every permitted rational spectral consequence are determined by a finite source-derived interface. This is an exact finite representation because the annihilator was certified on the source vector, not guessed from a fit.

### A complete two-mode example

Take

\[
T=\begin{pmatrix}1/4&0\\0&1/2\end{pmatrix},
\qquad v=(1,1)^T.
\]

Then

\[
m_0=2,\quad m_1=3/4,\quad m_2=5/16,
\quad m_3=9/64,\quad m_4=17/256.
\]

The one-vector compression has value \(m_1/m_0=3/8\), but its squared escape residual is

\[
m_2-m_1^2/m_0=1/32>0.
\]

Therefore \(3/8\) is not a valid bound on the full cyclic spectrum. Acquiring one more direction gives

\[
H_2=\begin{pmatrix}2&3/4\\3/4&5/16\end{pmatrix},
\quad
p_2(t)=t^2-\frac34t+\frac18,
\quad \delta=0.
\]

Moreover,

\[
\frac12H_2-H_2^{(1)}
=\begin{pmatrix}1/4&1/16\\1/16&1/64\end{pmatrix}\succeq0.
\]

The complete cyclic-sector contraction is exactly \(q=1/2\). Its resolvent is

\[
\frac1{z-1/4}+\frac1{z-1/2}
=\frac{2z-3/4}{z^2-3z/4+1/8}.
\]

The calculation demonstrates what “forcing the consequence” means here: the positive residual requires another direction; the next residual vanishes, and a finite matrix inequality then controls every future continuation in the acquired sector.

## 4. What an approximate residual does prove

Suppose \(\delta>0\) in Theorem C2. Let \(\mu_v\) be the positive spectral measure of \(v\). Then

\[
\delta=\int_0^1|p_r(t)|^2\,d\mu_v(t).
\]

For every Borel set \(E\subseteq[0,1]\) on which \(|p_r(t)|\ge\eta>0\),

\[
\boxed{\mu_v(E)\le\delta/\eta^2.}
\]

This follows immediately by restricting the nonnegative integral to \(E\). More generally, the same inequality holds for any polynomial \(p\), with \(\delta=\|p(T)v\|^2\).

If the roots of a monic degree-\(r\) polynomial all lie at most \(q_0<q\), then \(|p(t)|\ge(q-q_0)^r\) on \([q,1]\), giving

\[
\mu_v([q,1])\le\frac{\|p(T)v\|^2}{(q-q_0)^{2r}}.
\]

This is a rigorous bound on the weight of slow spectral components. It does not assert that those components are absent.

For example, let

\[
\mu_\varepsilon
=\frac{1-\varepsilon}{2}(\delta_{1/4}+\delta_{1/2})
+\varepsilon\delta_1.
\]

For \(p(t)=(t-1/4)(t-1/2)\),

\[
\int |p|^2d\mu_\varepsilon=\frac9{64}\varepsilon\longrightarrow0,
\]

while \(1\) remains in the support for every \(\varepsilon>0\). An arbitrarily good finite approximation to closure need not certify a strict gap. This is a quantitative distinction between controlled prediction for a chosen observer and exclusion of every possible slow excitation.

For the multi-operator core of Theorem C1, the normalized residual norm is

\[
\|(I-P)A_j|_K\|^2
=\|G^{-1/2}D_jG^{-1/2}\|.
\]

If each source operator and each compressed operator is a contraction, and these residual norms are at most \(\epsilon\), the standard telescoping identity gives a length-\(m\) word error at most \(m\epsilon\) on a normalized retained input. Longer horizons require tighter residual control or a genuine contraction estimate. A small one-step residual is not automatically a small error for arbitrarily long continuations.

## 5. The exact arithmetic counterpart: rank distinctions across unknown primes

Let \(N\) be squarefree and let \(M\) be an integer matrix viewed modulo \(N\). For \(k\ge1\), let \(d_k\) be the gcd of \(N\) and every \(k\times k\) minor of \(M\). Then

\[
\boxed{d_k=\prod_{\substack{p\mid N\\\operatorname{rank}(M\bmod p)<k}}p.}
\]

**Proof.** A prime \(p\mid N\) divides every \(k\)-minor exactly when the rank over \(\mathbb F_p\) is less than \(k\). Since \(N\) is squarefree, the gcd contains each such prime exactly once and no other prime. \(\square\)

If the ranks differ at two hidden prime factors, some \(k\) gives \(1<d_k<N\), a proper factor. The determinantal ideal is basis-invariant: changing either side of \(M\) by an invertible matrix modulo \(N\) preserves it. Integer Smith invariants provide a way to represent all these determinantal divisors without explicitly listing every minor, but acquiring \(M\) itself remains part of the cost.

This is the intrinsic version of the constructive row-closure algorithm: if component dimensions differ, a uniformly free closed interface cannot exist over the product ring. A nonunit pivot then exposes a factor. If the ranks agree, factorization is not forced by rank data alone; differing pivot supports can still expose factors, and other arithmetic observations may be needed.

### Example: a moment-rank split

Let \(N=35\), \(A=\operatorname{diag}(1,6)\), and \(v=(1,1)^T\). Set \(m_k=v^TA^kv=1+6^k\). Then

\[
H_2=\begin{pmatrix}2&7\\7&37\end{pmatrix},
\qquad \det H_2=25,
\qquad \gcd(25,35)=5.
\]

Modulo \(5\), the two eigenvalues merge and the Hankel matrix has rank one. Modulo \(7\), they remain distinct and the matrix has rank two. The factor is obtained from a small rank certificate. This toy example illustrates the mechanism; its entries already make the arithmetic contrast easy, so it is not evidence of a new hard-instance factoring advantage.

The quadratic norm-one/Pell construction in the factoring chapter supplies a more structured source of such matrices. Its discriminant \(s^2-4\) is a trace-Hankel determinant, while the actual off-diagonal transport residual retains a less-squared version of the same distinction. This shows why retaining actual transport information can preserve finer prime-power precision than retaining only a scalar Gram determinant.

## 6. Why finite-field Gram flatness cannot replace literal closure

Over a finite field or a composite residue ring, a bilinear form may have nonzero isotropic vectors. Therefore

\[
r^Tr=0\quad\centernot\Longrightarrow\quad r=0.
\]

The precise point where the Hilbert-space proof used positivity cannot be discarded.

### An explicit symmetric counterexample over \(\mathbb F_5\)

Take

\[
A=\begin{pmatrix}0&1&2\\1&1&0\\2&0&0\end{pmatrix},
\qquad v=(1,0,0)^T.
\]

Then

\[
Av=(0,1,2)^T\ne0,
\qquad (Av)^TAv=1+4=0\pmod5.
\]

The observed moments are

\[
m_0=1,\quad m_1=0,\quad m_2=0,\quad m_3=1.
\]

Thus \(H_1=[1]\) is invertible and the next Hankel Schur complement is exactly zero. A false application of Hilbert-space flatness would conclude \(Av=0\) and hence \(m_k=0\) for all \(k\ge1\). The directly calculated \(m_3=1\) disproves that conclusion.

The repaired arithmetic certificate checks the actual vector relation \(p(A)v=0\), or checks actual operator row closure \(CA_j=B_jC\). Once that relation is established, applying further operators is lawful over any ring. Positivity is one sufficient route to proving the relation; it is not a field-independent substitute for the relation.

## 7. How this advances the Yang–Mills program

Suppose an Osterwalder–Schrader reconstruction gives the physical transfer operator \(T=e^{-t_*H}\) and the vacuum has been removed. A local gauge-invariant observable \(F\) supplies a vector \(v=[F]\), and its Euclidean time correlations supply

\[
m_k=\langle[F],e^{-kt_*H}[F]\rangle.
\]

The previous one-time Gram criterion tests all relevant vectors. The present construction adds a source-derived closure test: mixed time correlations can certify whether a proposed finite sector really contains every time continuation of an observable. If it does, a finite generalized matrix inequality determines the gap on that entire sector.

Three additional obligations remain for a full continuum conclusion:

1. **Acquisition:** the moments and their equality/inequality bounds must be obtained from the actual Yang–Mills measure, with cutoff errors controlled.
2. **Coverage:** the certified sectors must span a dense part of the physical vacuum-orthogonal Hilbert space, or the unobserved complement must be independently controlled.
3. **Uniformity:** a common \(q<1\) must survive both the sector enlargement and the continuum/infinite-volume limit at a fixed physical time \(t_*\).

A single finitely closed sector cannot cover a field theory with infinitely many independently accessible spectral directions. The value of the construction is therefore twofold: it supplies exact certificates for finite sectors when they exist, and it measures the precise residual that a scalable approximate construction must control. It does not replace these three physical obligations with a formal finite-dimensional fit.

For completeness, if \(\{K_\alpha\}\) is any family of closed invariant subspaces for a bounded self-adjoint \(T\), their linear span is dense in \(\Omega^\perp\), and \(T|_{K_\alpha}\preceq qI\) for the same \(q\), then \(T|_{\Omega^\perp}\preceq qI\). Each \(K_\alpha\) reduces \(T\); its spectral subspace above \(q\) is zero. The corresponding global spectral projection therefore annihilates a dense set and must be zero. This argument does not require the \(K_\alpha\) to be mutually orthogonal.

## 8. The transferable research target

The next theorem worth seeking is not that all mathematics has a single small representation. It is a family-specific acquisition theorem with explicit resources:

\[
\text{source conditions}
\Longrightarrow
\begin{cases}
\text{a closed finite interface of controlled size and precision},\\
\text{or a source-derived certificate resolving the target problem},\\
\text{or a quantitatively controlled residual that can be refined}.
\end{cases}
\]

Factoring already has a concrete arithmetic second branch: a proper nonunit gcd. The Hilbert-space branch has an equally concrete refinement object: a positive Gram residual identifying an escaping direction. The mass-gap task requires proving that this refinement terminates effectively or contracts uniformly on the physical observable sector. That is a sharply stated mathematical bridge between representation, acquisition, and consequence.

## Primary background sources and provenance

- R. E. Curto and L. A. Fialkow, *Flat Extensions of Positive Moment Matrices: Recursively Generated Relations*, Memoirs of the AMS 136 (1998), no. 648. Primary text: <https://cs.newpaltz.edu/~fialkowl/files/tcmp2.pdf>. The positive-moment finite-support mechanism is established mathematics; the present one-variable operator proof and certificate packaging are written out directly.
- G. H. Golub and G. Meurant, *Matrices, Moments and Quadrature*, primary manuscript: <https://gerard-meurant.fr/mmq_1993.pdf>. Background on Lanczos, matrix function pairings, and quadrature. No new general advantage over those methods is claimed.
- The earlier project reports establish the observer quotient, one-time physical Gram criterion, and retained/residual spectral bound. This chapter adds an explicit finite certificate for closure and shows precisely why its positivity argument cannot be transported unchanged to composite arithmetic.

The accompanying `common_structure_checks.py` verifies the displayed exact examples, matrix identities, recurrence, rational resolvent, rank split, and finite-field counterexample. These checks support the examples; the general theorems are proved above.

### Kernel-checked scope

`common_Closure.lean` checks eight theorems in Lean 4.19 using `Std`: closure transports every finite operator word; observations transport through the closed model; the dual quotient preserves all continuations; future indistinguishability is stable under another operation; equal codes preserve all decoded consequences; a current observation need not remain indistinguishable after an operation; and the two explicit modulo-five failures of squared-residual and moment-flatness inference. Every theorem's reported axiom dependency list is empty.

The formal module assumes the generator compatibility equations where appropriate. It does not formalize the Hilbert-space theorem that the positive Gram residual proves those equations, the spectral theorem, the continuum Yang–Mills construction, or a general factoring bound. The exact modular counterexample is evaluated inside the kernel, without a native-code proof oracle.


---

# Part X. Factoring through acquired arithmetic distinctions

**Research status.** The results below are explicit algebraic propositions with proofs and exact executable certificates. They supply a source-acquisition algorithm for a specified finite-dimensional operator system and a worked factoring translation of the existing Pell geometry. The Pell factoring mechanism belongs to the established Pollard–Williams algebraic-group family; no new general-purpose factoring complexity bound is claimed. The constructive extension in this project is to make the receiver, the closure certificate, the prime-dependent defect, and the real coercivity counterpart one exact mathematical object.

## 1. The useful target is a difference between hidden prime components

Let \(N>1\), \(R=\mathbb Z/N\mathbb Z\). A proper factor need not be acquired by searching for the unknown primes as numerical objects. It is enough to acquire a residue \(c\) whose vanishing differs between prime components:

\[
1<\gcd(c,N)<N.
\]

If \(N=\prod_p p^{e_p}\), then

\[
\gcd(c,N)=\prod_p p^{\min(e_p,v_p(c))}.
\]

This is an exact detector, including prime-power precision. It is not necessary to know the factorization in order to evaluate the gcd. The factorization is used only to prove what the returned gcd means.

For squarefree \(N\), the Chinese remainder isomorphism identifies \(R\) with a product of finite fields. A nontrivial idempotent \(e^2=e\), \(e\notin\{0,1\}\), is precisely a binary distinction between nonempty sets of those components. In fact, for any \(N\), a nontrivial idempotent produces a coprime factorization by

\[
\gcd(e,N)\,\gcd(e-1,N)=N.
\]

Conversely, from \(N=dh\), \(\gcd(d,h)=1\), take

\[
e=h(h^{-1}\bmod d)\pmod N.
\]

Then \(e=1\) modulo \(d\), \(e=0\) modulo \(h\), and \(e^2=e\). Thus a factor can be interpreted as an acquired projector onto an arithmetic component. This interpretation has mathematical content, but constructing the projector remains part of the computation.

For the worked example below, \(N=253\), the algorithm produces \(d=11\). Its consequent projector is simply \(e=23\):

\[
23^2\equiv23\pmod{253},\qquad
\gcd(23,253)=23,\quad \gcd(22,253)=11.
\]

The ordering is essential: the prime separation is obtained by a permitted modular computation, then the projector is reconstructed. Supplying the unknown CRT projector as an input would already supply a factorization.

## 2. A constructive theorem: acquire the closed interface or expose a factor

Suppose the source data are explicit:

\[
A_1,\ldots,A_m\in M_d(R),\qquad
q_1,\ldots,q_s\in R^{1\times d}.
\]

The allowed operations on column states are the \(A_j\). The specified observations after all allowed continuations are

\[
\mathcal O_R
=\operatorname{span}_R\{q_i A_w:\ i=1,\ldots,s,\ w\text{ a finite word}\}.
\]

Unlike a complex spectrum or a list of scalar moments, this row module records literal observation operators. Its closure can therefore be checked over a ring without assuming positivity.

### Proposition 2.1 — Unit-pivot acquisition dichotomy

There is an algorithm, using only the supplied matrices, arithmetic modulo \(N\), and gcd computations, which returns either:

1. a proper divisor \(1<g<N\) together with a literal nonunit-pivot certificate; or
2. matrices
   \[
   C\in R^{r\times d},\quad S\in R^{d\times r},\quad
   B_j\in R^{r\times r},\quad \bar q_i\in R^{1\times r}
   \]
   satisfying
   \[
   CS=I_r,\qquad CA_j=B_jC,\qquad q_i=\bar q_iC,
   \]
   where the rows of \(C\) form a basis of the entire observation module \(\mathcal O_R\).

In the second case every continuation is computed exactly by

\[
q_iA_wx=\bar q_iB_wCx.
\]

At most \(d\) independent rows are accepted. If \(r\) rows are accepted, at most \(s+mr\) candidates are examined. A coarse bound is

\[
O((s+md)d^2)
\]

ring operations and \(O(s+md)\) gcd/inversion operations. The ring elements remain residues of \(O(\log N)\) bits. Source-word certificates have length at most \(d\). This is polynomial in the explicit source dimension; it is not a claim that an implicitly exponential source can always be acquired in polynomial time.

**Construction and proof.** Maintain a reduced row-echelon basis whose pivots are units modulo \(N\). Initially queue the actual rows \(q_i\), with their source labels. Reduce a candidate \(v=q_iA_w\) against the current basis using unit pivots.

If the residual is zero, the candidate is already represented. Otherwise choose a nonzero coordinate \(c\) of the residual. Compute \(g=\gcd(c,N)\). Since \(c\ne0\) in \(R\), \(g<N\). If \(g>1\), the residue itself is a certificate for a proper factor. The reduction coefficients and source word reproduce that residue.

If \(g=1\), normalize this pivot, clear its column in the other basis rows, and accept the new independent row. Queue the images of the actual accepted source row under all \(A_j\). Keeping the actual row as well as its reduced form retains a genuine source-word witness, rather than an abstract vector purported to exist.

There are at most \(d\) pivots. When the queue is empty, every generator row and every image of an accepted generator row is in the resulting module. The module is thus closed under all \(A_j\), contains the initial observations, and is generated by actual source-word observations. It equals \(\mathcal O_R\).

In reduced row-echelon form, the pivot columns of \(C\) form \(I_r\). Let \(S\) select those columns. Then \(CS=I_r\). Every row \(v\) of the module has the unique coefficient row \(vS\); consequently

\[
B_j=CA_jS,\qquad \bar q_i=q_iS,
\]

and the intertwining identities follow. Induction on word length proves the output identity. \(\square\)

The right inverse is useful. It certifies a free quotient \(R^d/\ker C\cong R^r\), while the intertwining equation certifies that \(\ker C\) is invariant. The algorithm has acquired a sufficient interface together with its preservation proof.

### Corollary 2.2 — Different hidden observation dimensions force a factor

For every prime \(p\mid N\), let

\[
r_p=\dim_{\mathbb F_p}
\operatorname{span}_{\mathbb F_p}\{q_iA_w\bmod p\}.
\]

If \(r_p\ne r_q\) for two prime divisors \(p,q\), the algorithm must return a proper factor.

**Proof.** If it returned an interface of rank \(r\), \(CS=I_r\) would remain true modulo each prime, so the rows of \(C\) would have rank \(r\) there. Closure, containment of the original observations, and actual-word provenance would identify their span with the full observation space modulo that prime. Hence every \(r_p=r\), a contradiction. \(\square\)

A factor can also appear when all local ranks happen to agree: a selected entry may still be a zero divisor. The corollary is a sufficient condition, not an equivalence.

### What has become concrete

The abstract instruction “acquire a receiver-sufficient operator-closed interface” now has a deterministic implementation over a composite residue ring. A breakdown in ordinary field-style elimination is useful information: it may separate the hidden prime fibers. If no such breakdown occurs, the output is an exact interface, rather than an unverified truncated moment model.

The unresolved factoring question is now sharply located: how can one construct, from an arbitrary \(N\), small source operators whose observable ranks provably differ at hidden prime components, with a total acquisition cost better than established methods? The theorem does not assume such operators are free.

## 3. The Pell lens is already a modular factoring operator

The previous RWLC construction contains the matrix

\[
U=\begin{pmatrix}3&4\\2&3\end{pmatrix},
\qquad \det U=1.
\]

Over the real quadratic field, it is diagonalized by the two asymptote directions and has eigenvalues \(3\pm2\sqrt2\). Its positive powers generate Pell solutions. Reduce the same integer matrix modulo \(N\). Its characteristic identity still holds:

\[
U^2-6U+I=0.
\]

This is a lawful translation: an integer polynomial identity is preserved by reduction to every residue ring.

The correct general setting is the quadratic algebra

\[
R_D=R[\sqrt D]=R[t]/(t^2-D),
\]

where \(N\) is odd and \(\gcd(D,N)=1\). An element \(u=a+b\sqrt D\) has norm \(a^2-Db^2\), and multiplication by \(u\) has matrix

\[
M_u=\begin{pmatrix}a&Db\\b&a\end{pmatrix}.
\]

When \(a^2-Db^2=1\), this matrix lies in \(\mathrm{SL}_2(R)\).

### Proposition 3.1 — Local torus order

For an odd prime \(p\nmid D\), the norm-one subgroup has order

\[
\#T_D(\mathbb F_p)=p-\left(\frac Dp\right).
\]

**Proof.** If \(D\) is a square modulo \(p\), the algebra splits as \(\mathbb F_p\times\mathbb F_p\), conjugation exchanges the factors, and norm-one elements are \((z,z^{-1})\). There are \(p-1\) of them. If \(D\) is a nonsquare, the algebra is \(\mathbb F_{p^2}\), conjugation is the \(p\)-power Frobenius, and the norm-one subgroup is the kernel of \(z\mapsto z^{p+1}\). Since the multiplicative group is cyclic of order \(p^2-1\), the kernel has order \(p+1\). \(\square\)

Thus the same real hyperbolic motion becomes a finite cyclic motion at each prime, with different periods at different prime components. A common power can close the motion at one hidden prime while leaving it open at another.

This is the algebraic mechanism of Williams's \(p+1\) method and its \(p-1\) specialization. Pollard's method uses \(\mathbb F_p^\times\); Lenstra's ECM replaces that group with points on a varying elliptic curve. These are established algorithms, not new names for a newly discovered complexity result [F1–F4].

### Proposition 3.2 — The trace detects a return without acquiring the order

Write

\[
u^M=a_M+b_M\sqrt D,\qquad V_M=u^M+u^{-M}=2a_M.
\]

For every odd \(p\mid N\), \(p\nmid D\),

\[
V_M\equiv2\pmod p
\quad\Longleftrightarrow\quad
u^M=1\text{ in }T_D(\mathbb F_p).
\]

Similarly \(V_M\equiv-2\) if and only if \(u^M=-1\).

**Proof.** Trace \(2\) means \(a_M=1\), and the norm equation implies \(D b_M^2=0\), so \(b_M=0\). The converse is immediate. The negative case is identical. \(\square\)

If \(P=2a\), the sequence obeys

\[
V_0=2,\quad V_1=P,\quad V_{k+1}=PV_k-V_{k-1},
\]

with exact doubling identities

\[
V_{2k}=V_k^2-2,\qquad
V_{2k+1}=V_kV_{k+1}-P.
\]

The pair \((V_k,V_{k+1})\) is a closed interface for binary exponentiation. It computes \(V_M\bmod N\) in \(O(\log M)\) modular operations, without the real eigenvalues, the unknown primes, or any local group order. The two gcds

\[
\gcd(V_M-2,N),\qquad \gcd(V_M+2,N)
\]

then separate positive and negative returns.

For stage-one smoothness, take \(M=\operatorname{lcm}(1,\ldots,B)\). The sufficient condition is that the local element order divides \(M\); it is stronger but simpler to require the whole torus order to divide \(M\). Merely saying the order has only primes \(\le B\) omits a prime-power multiplicity condition unless \(M\) was constructed to include those powers.

### Actual acquisition: factoring 253

Take \(D=2\), \(u=3+2\sqrt2\), and \(M=60=\operatorname{lcm}(1,\ldots,5)\). The exact modular calculation gives

\[
u^{60}=166+55\sqrt2\pmod{253},
\]

\[
U^{60}=
\begin{pmatrix}166&110\\55&166\end{pmatrix},
\quad V_{60}=79\pmod{253}.
\]

Therefore

\[
\boxed{\gcd(79-2,253)=\gcd(77,253)=11.}
\]

No prime factor is provided to the powering or gcd routine. For independent verification afterward, the element order is \(12\) modulo \(11\) and \(11\) modulo \(23\). The power \(60\) kills the former and does not kill the latter.

The acquired interface finds exactly the same distinction. Start with \(q=(1,0)\) and the allowed operator \(B=U^{60}\). Then

\[
qB=(166,110),\qquad qB-166q=(0,110).
\]

Its nonunit pivot yields

\[
\gcd(110,253)=11.
\]

Modulo \(11\), the observation module has dimension one; modulo \(23\), it has dimension two. Proposition 2.1 therefore cannot finish with one free interface valid across both prime fibers. The failed unit pivot exposes the obstruction as a factor.

This example also shows that the choice of allowed operation matters. With the original \(U\), the residual is \((0,4)\), whose pivot is a unit modulo \(253\); the algorithm returns a correct two-dimensional interface and no factor. The power \(U^{60}\) is a deliberately selected filter that makes the hidden prime behaviors different.

### 3.3 Acquiring seeds, with an exact success probability

The norm-one point need not be supplied either. Choose \(t\) uniformly modulo \(N\), and first compute

\[
\delta=t^2-D,\qquad g=\gcd(\delta,N).
\]

A proper \(g\) is already a factor. If \(g=1\), construct the Cayley seed

\[
u(t)=\frac{t+\sqrt D}{t-\sqrt D}
=\frac{t^2+D}{t^2-D}
+\frac{2t}{t^2-D}\sqrt D.
\]

All divisions are by a verified unit, and the norm is identically one.

For each odd \(p\nmid D\), this is a bijection from the allowed finite parameters \(t\), satisfying \(t^2\ne D\), to \(T_D(\mathbb F_p)\setminus\{1\}\). The inverse is \(t=Db/(a-1)\); over the field, the norm equation shows that \(a=1\) occurs only at the excluded identity.

Now suppose \(N\) is squarefree. Conditional on \(\delta\) being a unit modulo \(N\), the local parameters remain independent and uniform by CRT. Write

\[
m_p=p-\left(\frac Dp\right),\qquad
\alpha_p=\frac{\gcd(M,m_p)-1}{m_p-1}.
\]

The cyclic group has exactly \(\gcd(M,m_p)\) elements killed by \(M\); excluding the identity leaves the numerator in \(\alpha_p\). Hence the **exact conditional probability** that the positive-return gcd is a proper factor is

\[
\boxed{
\Pr(1<\gcd(V_M-2,N)<N\mid\delta\in R^\times)
=1-\prod_{p\mid N}\alpha_p
 -\prod_{p\mid N}(1-\alpha_p).
}
\]

The unknown primes occur in the analysis, not in the acquisition procedure. One trial needs a random residue, a denominator gcd/inversion, \(O(\log M)\) modular operations, and a final gcd.

If \(m_p\mid M\) for one prime but \(m_q\nmid M\) for another, then \(\alpha_p=1\), while a proper subgroup has index at least two and gives \(\alpha_q<1/2\). Thus the conditional success probability is greater than \(1/2\). This proves a quantitative acquisition result under a clear local-order condition.

Two exhaustive checks illustrate what the formula adds:

- For \(N=253,D=2,M=60\), the torus orders are \(12,22\), so \(\alpha_{11}=1,\alpha_{23}=1/21\). Of 231 unit-denominator seeds, 220 return a proper factor: exactly \(20/21\). The other 22 seeds have a nonunit denominator and directly return the factor \(23\). The whole one-trial success rate is therefore \(242/253\).
- For \(N=8051,D=2,M=60\), the fixed Pell seed failed. The acquired Cayley family nevertheless has \(\alpha_{83}=11/83,\alpha_{97}=11/95\). Of 7,885 unit-denominator seeds, 1,716 separate the components, and 166 further seeds factor at the denominator. No whole torus order divides \(60\); some element orders still do.

This distinction prevents an overstrong failure claim: nonsmooth full group orders do not mean every element test fails. Conversely, changing the seed does not change the full group orders. The probability formula quantifies precisely what seed variation can improve and what would require changing the group, as in ECM.

## 4. A receiver can be strengthened without recovering the full orbit

For the powered torus matrix \(B\), the observer \(q=(1,0)\) gives the literal residual

\[
qB-a_Mq=(0,D b_M).
\]

Consequently the observation rank drops modulo \(p\) precisely when \(b_M=0\), which is equivalent to \(B=I\) or \(B=-I\). This receiver observes either central return, rather than only the positive return.

For example, with \(N=391\), \(M=4\),

\[
u^4=186+17\sqrt2\pmod{391},\quad V_4=372.
\]

Then

\[
\gcd(V_4-2,391)=1,\qquad
\gcd(V_4+2,391)=17,\qquad
\gcd(b_4,391)=17.
\]

The local element orders are \(8\) modulo \(17\) and \(11\) modulo \(23\). The fourth power reaches \(-1\) at the first prime, and the positive-return test alone misses it.

The opposite risk also exists. If one hidden component returns to \(+I\) and another to \(-I\), the coordinate receiver \(b_M=0\) merges the two. The signed traces can still split them. A lawful interface must retain whichever distinction the subsequent task can use.

### Prime-power precision is real information

The exact integer identity

\[
(a_M-1)(a_M+1)=D b_M^2
\]

has a useful valuation consequence. Let \(p\nmid2D\), \(p\mid b_M\), and let \(\varepsilon\in\{1,-1\}\) be determined by \(a_M\equiv\varepsilon\pmod p\). Since the opposite factor is a unit,

\[
\boxed{v_p(a_M-\varepsilon)=2v_p(b_M).}
\]

Trace-based detectors square the vanishing order relative to the literal off-diagonal coordinate. This can saturate a modulus and lose a proper factor that the coordinate retains.

The exact twelfth Pell solution is

\[
a_{12}=768398401,\qquad b_{12}=543339720.
\]

It satisfies \(v_{11}(a_{12}-1)=2\) and \(v_{11}(b_{12})=1\). Hence

\[
\gcd(2a_{12}-2,121)=121,\qquad
\boxed{\gcd(b_{12},121)=11.}
\]

Prime powers are independently easy to recognize by integer root tests. The point of this example is structural: even where two receivers have the same vanishing set over fields, they can carry different useful information over a ring with nilpotents.

The two-by-two trace Hankel matrix makes the same issue visible:

\[
H=
\begin{pmatrix}
2&V_M\\
V_M&V_M^2-2
\end{pmatrix},
\qquad
\det H=V_M^2-4=4D b_M^2.
\]

The determinant correctly detects rank loss modulo primes, but it doubles the valuation. The literal row residual preserves the unsquared arithmetic distinction.

## 5. A direct bridge to Yang–Mills: one commutator defect has two lawful interpretations

Take

\[
K=\begin{pmatrix}0&D\\1&0\end{pmatrix},\quad
B=aI+bK,\quad
S=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
\]

On traceless two-by-two matrices define the defect operator

\[
\mathscr D_{B,S}(X)=([B,X],[S,X]).
\]

Its kernel is the common traceless centralizer. This is the same type of literal operator used in the previous gauge analysis: directions commuting with every retained holonomy are precisely the directions not seen by the commutator defect. The following calculation is finite-dimensional algebra; it does not identify these chosen matrices with the physical Wilson transfer operator.

Write

\[
X=xH+yE+zF
=\begin{pmatrix}x&y\\z&-x\end{pmatrix}.
\]

Direct multiplication gives

\[
[S,X]=zH-2xE,
\]

\[
[B,X]=b\big((Dz-y)H-2DxE+2xF\big).
\]

### Proposition 5.1 — Arithmetic rank and real coercivity from the same defect

Over a field of characteristic different from two,

\[
\dim\ker\mathscr D_{B,S}=
\begin{cases}
1,&b=0,\\
0,&b\ne0.
\end{cases}
\]

Indeed, commuting with \(S\) forces \(x=z=0\), leaving \(X=yE\). Commuting with \(B\) then forces \(by=0\).

Over the real numbers, for the Frobenius norm,

\[
\begin{aligned}
\|\mathscr D_{B,S}(X)\|_F^2
&=4[1+b^2(D^2+1)]x^2
 +2z^2+2b^2(Dz-y)^2\\
&\ge
\frac{2b^2}{1+(D^2+1)b^2}\|X\|_F^2.
\end{aligned}
\]

**Proof of the bound.** The \(x\)-coefficient, divided by the coefficient \(2\) in \(\|X\|_F^2=2x^2+y^2+z^2\), is \(2[1+b^2(D^2+1)]\). On \((y,z)\), the quadratic form is represented by

\[
2\begin{pmatrix}
b^2&-Db^2\\
-Db^2&1+D^2b^2
\end{pmatrix}.
\]

Its determinant is \(4b^2\) and trace is \(2[1+(D^2+1)b^2]\). For a positive two-by-two matrix, its least eigenvalue is at least determinant divided by trace. This gives the displayed constant, which is also no larger than the \(x\)-ratio. \(\square\)

The two consequences are distinct but rigorously related:

- Over \(\mathbb Z/N\mathbb Z\), a change in the rank of the literal stacked commutator matrix between prime components can force a factor through Proposition 2.1.
- Over \(\mathbb R\), a lower bound on the same literal defect's singular values gives a coercivity inequality.

For \(N=253\), \(a=166\), \(b=55\), \(D=2\), the stacked matrix has rank two modulo \(11\), rank three modulo \(23\), and the acquisition algorithm returns \(11\).

The real inequality also reveals the exact remaining uniformity issue: its constant tends to zero as \(b\to0\). Excluding a common centralizer at each individual configuration does not imply a configuration-uniform spectral floor. In Yang–Mills, one must control the distribution, scale dependence, and coupling of near-centralizing directions under the actual dynamics. The theorem supplies an appropriate defect to measure; it does not assume that missing estimate.

### Why a positive-moment argument cannot be imported unchanged to finite fields

Over a real or complex Hilbert space, \(\|r\|^2=0\) forces \(r=0\). Over finite fields, a Gram form can have nonzero isotropic vectors. For example over \(\mathbb F_5\), with

\[
A=\begin{pmatrix}0&1&2\\1&1&0\\2&0&0\end{pmatrix},
\qquad v=e_1,
\]

the moments satisfy \(m_0=1,m_1=m_2=0,m_3=1\). Yet

\[
Av=(0,1,2)^T\ne0,\qquad (Av)^TAv=1+4=0.
\]

The first scalar Schur residual is zero without annihilating the vector residual. The factoring algorithm therefore checks literal row identities. It never infers closure from a vanishing sum of squares in a finite field.

This is a useful example of what lawful cross-domain translation requires: retain the algebraic defect, and change the test of that defect to match the coefficient system. A positivity certificate and a determinantal-ideal certificate are not interchangeable.

## 6. Vanishing ideals and batching preserve different distinctions

For test values \(c_1,\ldots,c_k\), two common compressions have different meanings:

\[
g_\cap=\gcd(N,c_1,\ldots,c_k)
\]

detects common vanishing, while

\[
g_\cup=\gcd\!\left(N,\prod_i c_i\right)
\]

detects the union of prime supports, with valuations added before truncation.

At squarefree \(N\), \(g_\cap\) selects components where every test is zero, whereas \(g_\cup\) selects components where at least one test is zero. Neither can replace the other without checking the requested consequence.

A product can saturate:

\[
N=77,\quad c_1=7,\quad c_2=11,\quad
\gcd(c_1c_2,N)=77.
\]

Each leaf nevertheless provides a factor. Retaining a product tree allows a saturated product to be recursively split and checked until a proper factor is located or the leaves themselves are shown uninformative. The factor witness survives batching if the tree needed to retrieve it survives too.

The same principle applies to determinantal ideals. The ideal generated by the \(r\times r\) minors controls rank strata, but listing all minors can be expensive. Unit-pivot acquisition probes an adaptive sequence of residues and either separates components early or constructs a globally free interface. It avoids materializing every minor or every operator word.

## 7. What the Frobenius-cycle acquisition can and cannot contribute to factoring

The previous construction of the curves

\[
C_n:y^2=1-x^{2n}
\]

acquired their good-prime zeta numerators from character cycles and Jacobi sums. Over a known prime \(p\), that argument computes a cycle scalar using a sum over \(\mathbb F_{p^r}\). It is an exact source-derived computation of an arithmetic operator.

For factoring \(N\), however, \(p\) is unknown. Calling that finite-field routine “modulo \(N\)” is not a valid replacement. In particular, \(x\mapsto x^N\) is generally not additive on \(\mathbb Z/N\mathbb Z\):

\[
2^{15}\equiv8\pmod{15},\qquad 1^{15}+1^{15}\equiv2\pmod{15}.
\]

Conversely, a positive test need not separate the components. For the composite Carmichael number \(561\),

\[
x^{561}=x\pmod{561}
\]

for every residue \(x\). Its scalar power map is the identity across all prime components and has no rank contrast to expose.

The lawful extension is to choose a group scheme or a matrix representation defined directly over \(R\), perform its available operations there, and use failed inversions, projective coordinates, or literal rank defects to extract a factor. Pell tori and elliptic curves meet this requirement. Lenstra's original ECM paper explicitly formulates the distinction as a multiple of a point becoming the identity modulo one prime and not another [F3,F4].

The CM tower offers structured Jacobians, endomorphisms, quotient maps, and Prym factors. Those may organize composite-ring group operations, but this does not automatically improve factoring:

1. A local Frobenius trace or Jacobi sum whose evaluation requires knowing \(p\) is not an acquired input.
2. A fixed isogeny over \(\mathbb F_p\) preserves the abelian variety's rational-point count. Moving only within its fixed isogeny class does not create the group-order diversity that varying curves gives ECM.
3. A higher-dimensional Jacobian introduces larger group orders and more costly group operations; any promised smoothness advantage must be proved or measured.
4. Old/Prym decompositions available only after denominators are inverted need those denominator gcds retained. A bad denominator may be a useful factor witness, while silently treating it as a unit is unlawful.
5. Knowledge of a short characteristic polynomial does not by itself provide a cheap way to acquire its coefficients at unknown primes.

These statements do not prohibit a new method. They specify the missing arithmetic input a new method must supply.

## 8. Executed checks and what they establish

The accompanying Python implementation uses only exact integers, modular arithmetic, and the standard library. It includes:

- source-word-preserving unit-pivot acquisition;
- reconstruction of each factor certificate from its original observer word;
- exact checks of \(CS=I\), \(CA_j=B_jC\), and \(q_i=\bar q_iC\) for every returned interface;
- 420 seeded matrix systems over seven composite moduli and four dimensions;
- all 31 tested cases with unequal local observation ranks returning a proper factor;
- 173 factor returns and 247 closed-interface returns in that sample;
- 3,196 norm-one elements over ten small odd fields, checking the exact torus order bound and signed-return equivalences;
- five Pell examples covering successful separation, negative return, saturation, no separation, and prime-power precision;
- complete enumeration of 253 and 8,051 Cayley seeds, verifying the exact conditional factor probabilities and denominator returns;
- the stacked commutator factor certificate and 120 exact evaluations of its real quadratic identity and lower bound;
- the composite-power counterexamples, an acquired CRT idempotent, and the batching-saturation example.

These finite checks support the implementation and the stated examples. The general propositions are established by the proofs above. The sample is not a factoring benchmark and is not evidence of a new asymptotic complexity bound.

| Input and filter | Exact result | Meaning |
|---|---|---|
| \(N=253,\ U^{60}\) | \(a=166,b=55\), proper factor \(11\) | Local return at one prime |
| \(N=391,\ U^4\) | \(a=186,b=17\), positive-return gcd \(1\), negative-return gcd \(17\) | Signed receiver matters |
| \(N=77,\ U^{60}\) | \(a=1,b=0\), gcd \(77\) | Both components return; no separation from this test |
| \(N=8051,\ U^{60}\) | \(a=4365,b=7315\), gcds \(1\) | Neither central-return discriminator separates |
| \(N=121,\ U^{12}\) | trace gcd \(121\), coordinate gcd \(11\) | Squaring the defect can discard useful valuation |

## 9. The next precise research target

The shared program now has a concrete acquisition problem:

> Given \(N\), produce a small algebraic operator grammar and a receiver such that a low-cost filtered continuation has different literal observation ranks, or different finite-order vanishing depths, at hidden prime components.

One route is to select polynomial filters \(f(A)\) adaptively from the residual module, preserving a certificate for every discarded continuation. Another is to use quotient and Prym structure to expose multiple return tests without computing an entire Jacobian orbit. A third is to choose a small family of noncommuting operators and acquire their common-centralizer defect directly.

For any proposed improvement, the decisive measurement is total acquisition cost: modular operations, coefficient bit lengths, extension degrees, required precisions, and success conditions. The answer is forced once a separating defect is obtained. Establishing that the defect can be obtained efficiently and broadly is the mathematical work still needed.

The Yang–Mills side asks the corresponding real analytic question: can the actual dynamical measure supply a scale-uniform lower control of the literal defect, together with a valid transfer to the physical spectral operator? The finite commutator calculation shows that these two problems use a common algebraic structure while demanding different quantitative theorems.

## Primary references

- **[F1]** J. M. Pollard, *Theorems on factorization and primality testing*, Mathematical Proceedings of the Cambridge Philosophical Society 76 (1974), 521–528. Publisher page: https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/theorems-on-factorization-and-primality-testing/6762E84DBD34AEF13E6B1D1A8334A989 ; DOI https://doi.org/10.1017/S0305004100049252
- **[F2]** H. C. Williams, *A \(p+1\) method of factoring*, Mathematics of Computation 39 (1982), 225–234. DOI https://doi.org/10.1090/S0025-5718-1982-0658227-7 . The AMS PDF endpoint was unavailable during this run. The current direct implementation was inspected in FLINT: https://github.com/flintlib/flint/blob/5b0b5bef3f04e624da914704a287c7279e526773/src/fmpz_factor/factor_pp1.c ; documentation https://flintlib.org/doc/fmpz_factor/fmpz_factor_pp1.html . The elementary torus argument and success hypotheses used here are proved above rather than inferred from documentation.
- **[F3]** H. W. Lenstra, Jr., *Factoring integers with elliptic curves*, Annals of Mathematics 126 (1987), 649–673. Publisher: https://annals.math.princeton.edu/1987/126-3/p09 ; original paper mirror: https://pages.cs.wisc.edu/~cs812-1/Lenstra1987.pdf
- **[F4]** Lenstra, same paper, Introduction and §2, particularly the distinction between a fixed curve and varying curves, and Proposition 2.6. These explain the classical source of group-order diversity and the sufficient conditions for a factor to be returned.

All new notation, algebraic derivations, and checks in this chapter are self-contained. Source attribution identifies the established algorithms whose exact structure is being translated into the present operator/receiver framework.


---

# Part XI. Gauge spectra through an acquired residual-return interface

## What this extension establishes

The earlier work reduced the physical mass gap to a uniform inequality for the centered physical transfer operator. The new step is to replace a coarse estimate of discarded directions by an **exact return operator**. The interface remembers how an excitation enters omitted directions, propagates there, and returns. It need not reconstruct the omitted state space.

This produces three concrete results here:

1. A finite list of positive return moments, together with a proved residual spectral bound, gives a certified physical-transfer bound. It can succeed when the earlier three-number block bound fails.
2. For a finite gauge lattice, electric-energy coercivity and the finite representation support of the Wilson potential yield finite, source-derived upper and lower bounds on the entire omitted resolvent. This supplies a terminating spectral certificate at fixed graph and coupling, without replacing the infinite Hilbert space by an uncontrolled truncation.
3. Applied to an actual one-plaquette SU(2) gauge Hamiltonian, seven retained characters and an exact infinite-tail enclosure prove a unique ground state and the strict gap bound
   \[
   E_1-E_0>\frac{1731053}{154045}=11.237320\ldots
   \]
   in the explicitly chosen dimensionless normalization below. No floating-point eigenvalue is used in that certificate.

The continuum Yang–Mills problem then has a more specific target: obtain comparable **relative** return bounds that remain uniform when the cutoff is removed and spatial volume grows. The finite-graph theorem does not supply that uniformity. Its value is that it specifies the exact retained information, proves the elimination law, and executes the procedure on a genuine gauge source.

The underlying operator tool is the classical Feshbach–Schur map, not a new claim to have invented Schur elimination. The point of this construction is its use as the corpus's source-acquired return interface. See [Dusson–Sigal–Stamm, *The Feshbach–Schur map and perturbation theory*](https://arxiv.org/abs/2105.02058) and their [Fourier spectral discretization analysis](https://arxiv.org/abs/2008.10871). The gauge Hamiltonian setting is the canonical Wilson formulation of [Kogut–Susskind](https://doi.org/10.1103/PhysRevD.11.395).

## 1. The exact return operator and the physical transfer test

Let \(0\le T\le I\) be the physical transfer operator at a fixed positive physical time \(t_*\), restricted to the orthogonal complement of the selected vacuum. Let \(P\) be an orthogonal projection and \(Q=I-P\). Write

\[
T=\begin{pmatrix}A&B\\B^*&C\end{pmatrix},
\qquad A=PTP,\quad B=PTQ,\quad C=QTQ.
\]

Assume an independently established residual bound

\[
0\le C\le\beta I,\qquad \beta<q<1.
\tag{Y1}
\]

Define the return self-energy

\[
\Sigma(q)=B(qI-C)^{-1}B^*.
\tag{Y2}
\]

### Theorem Y1: exact contraction through the return interface

Under (Y1),

\[
\boxed{T\le qI\quad\Longleftrightarrow\quad A+\Sigma(q)\le qI.}
\tag{Y3}
\]

For \(x\in P\mathcal H\), \(y\in Q\mathcal H\), put \(D=qI-C\). Completing the square gives

\[
\begin{aligned}
\langle(x,y),(qI-T)(x,y)\rangle
={}&\langle x,(qI-A-BD^{-1}B^*)x\rangle\\
&+\|D^{1/2}(y-D^{-1}B^*x)\|^2.
\end{aligned}
\tag{Y4}
\]

Since \(D\ge(q-\beta)I>0\), this proves both implications. If the finite retained test fails on \(x\), the lifted vector

\[
w=(x,D^{-1}B^*x)
\tag{Y5}
\]

is an actual full-space witness to \(\langle w,Tw\rangle>q\|w\|^2\). Thus the reduction returns a counterexample in the same physical space when the consequence is false.

When \(T=e^{-t_*H}\) on the centered physical Hilbert space, (Y3) forces

\[
H\ge -\frac{\log q}{t_*}I.
\]

This conclusion requires the physical time-transfer operator. Replacing it by a heat-bath or gauge-coordinate sampler does not preserve the conclusion.

### Why this retains more information than the previous block envelope

The earlier scalar envelope kept only \(\|A\|,\|C\|,\|B\|\). It allowed the worst coupling vector to align with the worst residual mode whether or not the actual source permitted that alignment. The operator \(\Sigma(q)\) retains the alignment as a relation.

For example, consider the positive contraction

\[
T=\begin{pmatrix}
3/5&1/4&0\\
1/4&1/5&0\\
0&0&19/20
\end{pmatrix},
\qquad P=\operatorname{diag}(1,0,0).
\tag{Y6}
\]

The scalar criterion at threshold one fails:

\[
(1-3/5)(1-19/20)-(1/4)^2=-17/400<0.
\]

It has lost the fact that the coupling reaches the \(1/5\) residual mode and never reaches the \(19/20\) mode. At \(q=39/40\), the actual return is

\[
\Sigma(q)=\frac{(1/4)^2}{39/40-1/5}=\frac5{62},
\]

and the Schur margin is

\[
q-A-\Sigma(q)=\frac{73}{248}>0.
\]

The retained relation therefore proves \(T\le39/40\), even though the coarser summary cannot prove \(T<I\). This is an explicit example of the user's proposed gain from a better relational representation.

## 2. Acquiring the return from positive moments

For \(k\ge0\), define

\[
M_k=BC^kB^*\ge0.
\tag{Y7}
\]

These are actual source-return moments. If \(P\) has finite rank, each is a finite matrix even when \(Q\mathcal H\) is infinite dimensional. The convergent Neumann expansion is

\[
\Sigma(q)=\sum_{k\ge0}q^{-k-1}M_k.
\tag{Y8}
\]

### Theorem Y2: a finite moment certificate with a directional tail

Let

\[
S_N(q)=\sum_{k=0}^{N-1}q^{-k-1}M_k,\qquad S_0=0.
\]

Then

\[
\boxed{
S_N(q)+q^{-N-1}M_N
\le\Sigma(q)\le
S_N(q)+\frac{q^{-N}}{q-\beta}M_N.
}
\tag{Y9}
\]

**Proof.** The remainder is

\[
\Sigma(q)-S_N(q)=q^{-N}BC^N(qI-C)^{-1}B^*.
\]

The scalar inequalities \(q^{-1}\le(q-x)^{-1}\le(q-\beta)^{-1}\) on \([0,\beta]\), applied by spectral calculus and multiplied by the commuting positive \(C^N\), give (Y9). ∎

Consequently the finite matrix test

\[
A+S_N(q)+\frac{q^{-N}}{q-\beta}M_N\le qI
\tag{Y10}
\]

proves the full transfer bound. Unlike \(\|B\|^2\beta^N\), \(M_N\) records which residual modes the source can actually return from.

For (Y6),

\[
M_k=\frac1{16}\left(\frac15\right)^k.
\]

With only \(M_0,M_1,M_2\), (Y9) gives

\[
\Sigma(39/40)\le\frac{185}{1014},
\qquad \frac35+\frac{185}{1014}<\frac{39}{40}.
\]

Thus three source-return moments already certify the contraction; no diagonalization of \(C\) is needed.

### Conditional finite completeness

If \(T\le(q-\delta)I\) for some \(\delta>0\), then the exact Schur margin is at least \(\delta I\), because the completed vector in (Y4) has norm at least \(\|x\|\). The upper-enclosure excess tends to zero at a geometric rate bounded by

\[
\frac{\|B\|^2}{q-\beta}\left(\frac\beta q\right)^N.
\]

Therefore some finite \(N\) satisfies (Y10). This is a completeness theorem **conditional on acquisition of the residual bound (Y1)** and the matrix entries to the required accuracy. It is not a theorem that those entries or that bound are uniformly cheap for Yang–Mills.

### A finite witness when the proposed contraction is false

The same return interface also generates a genuine failure witness without evaluating an infinite resolvent. Define

\[
R_N(C)=\sum_{k=0}^{N-1}q^{-k-1}C^k,
\qquad y_N=R_N(C)B^*x.
\]

If the finite lower test gives

\[
\langle x,(A+S_N(q)-qI)x\rangle>0,
\]

then the explicitly acquired vector \(w_N=(x,y_N)\) violates \(T\le qI\). Indeed,

\[
\begin{aligned}
\langle w_N,(qI-T)w_N\rangle
={}&\langle x,(qI-A-S_N(q))x\rangle\\
&-q^{-N}\langle B^*x,R_N(C)C^N B^*x\rangle<0.
\end{aligned}
\]

The last term is nonnegative before its minus sign because both factors are commuting nonnegative polynomials in \(C\). If \(T\not\le qI\), the exact Schur margin has a negative direction; convergence of \(S_N\) eventually finds one. Thus, once the residual bound is certified, this interface has finite positive certificates when \(\|T\|<q\) and finite actual-state counterexamples when \(\|T\|>q\). Equality at the threshold can remain undecided. A failed upper enclosure alone is not a counterexample; the lower test supplies the distinction.

### Which omitted information is really irrelevant

The closed cyclic return space

\[
\mathcal R_B=\overline{\operatorname{span}\{C^kB^*x:k\ge0,\ x\in P\mathcal H\}}
\]

reduces \(C\). The self-energy depends only on \(C|_{\mathcal R_B}\), and \(B\) kills \(\mathcal R_B^\perp\). This permits receiver-directed acquisition of the return dynamics. Nevertheless the dark sector \(\mathcal R_B^\perp\) remains part of a universal physical gap assertion. It needs its own spectral bound; it cannot be discarded merely because the selected probes do not couple to it.

## 3. The self-energy derivative is the missing physical norm

The Hamiltonian version exposes an additional invariant of lawful elimination. Let

\[
\mathbb H=\begin{pmatrix}A&B\\B^*&D\end{pmatrix}
\]

be self-adjoint, with \(P\) finite dimensional and \(B\) bounded. For real \(E<\inf\operatorname{spec}D\), define

\[
F(E)=A-EI-B(D-EI)^{-1}B^*.
\tag{Y11}
\]

The lift of an effective eigenvector is

\[
J_E x=(x,-(D-EI)^{-1}B^*x).
\]

Direct differentiation gives the exact identity

\[
\boxed{-F'(E)=I+B(D-EI)^{-2}B^*=J_E^*J_E.}
\tag{Y12}
\]

The derivative of the return self-energy supplies the physical Gram metric of the lifted state. A reduced eigenvalue equation alone does not preserve normalized matrix elements; this additional metric is required. It is another instance of the corpus's rule that an elimination must retain the consequences enabled by what was removed.

### Theorem Y3: a metric-corrected relative excitation bound

Suppose \(E_0=\inf\operatorname{spec}\mathbb H\), \(D-E_0\ge\delta I>0\), and \(F(E_0)\ge0\) has a one-dimensional kernel with all other eigenvalues at least \(\gamma>0\). Let \(\|B\|\le b\). If \(0<m<\delta\) satisfies

\[
\boxed{m\left(1+\frac{b^2}{(\delta-m)^2}\right)<\gamma,}
\tag{Y13}
\]

then the ground state is unique and the next spectral point is strictly above \(E_0+m\).

**Proof.** Schur completion at \(E_0\) identifies the kernel of \(\mathbb H-E_0\) with the kernel of \(F(E_0)\). For \(0\le s\le m\),

\[
I\le -F'(E_0+s)\le
\left(1+\frac{b^2}{(\delta-m)^2}\right)I.
\]

Integrating and applying the finite-dimensional min–max principle shows that the second eigenvalue of \(F(E_0+m)\) is positive under (Y13). The ground-state direction makes its first eigenvalue negative. Since \(D-(E_0+m)>0\), Schur inertia identifies exactly one eigenvalue of \(\mathbb H\) below \(E_0+m\), with no eigenvalue at that threshold. ∎

This theorem depends on relative excitation quantities. It does not require an upper bound on the absolute vacuum energy to be small. That is relevant to volume limits, where the vacuum energy can be extensive. Establishing uniform \(\delta,\gamma,b\), or the sharper operator-valued metric bound replacing \(b\), is a substantive source-law problem.

## 4. A finite source certificate for finite gauge lattices

Consider a finite gauge lattice with compact connected matrix group \(G\). On the gauge-invariant subspace of \(L^2(G^E)\), let

\[
H=K+V,
\qquad K=\kappa\sum_{e\in E}(-\Delta_e),\qquad\kappa>0,
\tag{Y14}
\]

where \(V\) is a nonnegative Wilson plaquette potential. A finite sum of terms

\[
\nu_p\bigl(d_R-\operatorname{Re}\chi_R(U_p)\bigr),\qquad\nu_p\ge0,
\]

obeys

\[
0\le V\le vI,
\qquad v=2d_R\sum_p\nu_p.
\tag{Y15}
\]

The electric Laplacian has compact resolvent; restriction to the closed gauge-invariant subspace retains this property. Bounded \(V\) preserves self-adjointness, lower boundedness, and compact resolvent.

Let \(P\) retain finitely many electric-energy eigenspaces and commute with \(K\). Put \(Q=I-P\), assume

\[
QKQ\ge\Lambda Q,\qquad E<\Lambda,
\]

and define

\[
A=PHP,\quad B=PHQ=PVQ,\quad D=QHQ.
\]

### Theorem Y4: finite kinetic brackets for an infinite residual space

Set

\[
\Sigma_-(E)=B(QKQ+vI-EI)^{-1}B^*,
\]

\[
\Sigma_+(E)=B(QKQ-EI)^{-1}B^*.
\]

Then

\[
\boxed{\Sigma_-(E)\le B(D-EI)^{-1}B^*\le\Sigma_+(E).}
\tag{Y16}
\]

Thus

\[
F_-(E):=A-EI-\Sigma_+(E)
\le F(E)\le
F_+(E):=A-EI-\Sigma_-(E).
\tag{Y17}
\]

If \(F_-(E)\) and \(F_+(E)\) are nonsingular and have the same number \(r\) of negative eigenvalues, then the full infinite-dimensional \(H\) has exactly \(r\) eigenvalues below \(E\), counting multiplicity, and no eigenvalue at \(E\).

**Proof.** From \(0\le QVQ\le vQ\),

\[
QKQ-EI\le D-EI\le QKQ+vI-EI.
\]

All three are strictly positive. Operator inversion reverses their order, proving (Y16). The bounds (Y17) imply that every ordered finite-dimensional eigenvalue of \(F(E)\) has the same strict sign as the corresponding endpoint eigenvalues. Completing the square for \(H-E\) yields a bounded invertible triangular congruence with the direct sum of \(F(E)\) and \(D-E\). The latter is positive, so the negative inertia is exactly \(r\), and invertibility excludes a threshold eigenvalue. ∎

### Why these are acquired finite matrices

The eigenfunctions of \(K\) are built from finite-dimensional group matrix coefficients. A Wilson plaquette function has finite Peter–Weyl support. Multiplying it by any of finitely many retained basis functions creates only finitely many representation types, by the finite tensor-product decomposition of finite-dimensional representations.

Consequently \(B^*=QVP\) has known finite representation support. Both inverses appearing in \(\Sigma_\pm\) are diagonal in the electric basis. Computing these two finite matrices therefore requires only the finitely many electric modes actually reached by one application of \(V\). It does not require generating every residual mode or replacing \(D\) by an unproved finite truncation.

For SU(2), the relevant coefficients can be obtained from exact Clebsch–Gordan and character identities. For a general computational gauge-group presentation, the certificate must include exact or certified enclosures of its representation coefficients and kinetic eigenvalues. The finite-support theorem does not, by itself, prove a uniform efficient representation algorithm across every group and rank.

### Completeness at fixed graph and coupling

As the retained kinetic cutoff grows, put \(d=\Lambda-E\). The bracket width satisfies

\[
0\le\Sigma_+(E)-\Sigma_-(E)
\le\frac{v}{d(d+v)}BB^*,
\]

and hence

\[
\|\Sigma_+-\Sigma_-\|\le\frac{v^3}{d(d+v)}\longrightarrow0.
\tag{Y18}
\]

Here \(\|B\|\le\|V\|\le v\). If \(E\notin\operatorname{spec}H\), the inverse Schur formula gives

\[
F(E)^{-1}=P(H-EI)^{-1}P,
\]

so its eigenvalues have absolute value at least \(\operatorname{dist}(E,\operatorname{spec}H)>0\). Eventually the bracket width is smaller than that distance, and both endpoint inertias agree with the exact inertia.

This proves finite completeness for each fixed finite graph, fixed positive electric coefficient, fixed bounded Wilson potential, and spectral threshold off the spectrum. It supplies no uniform bound on the cutoff dimension or certificate cost as volume and coupling vary.

## 5. An executed SU(2) one-plaquette certificate

On one plaquette, after quotienting the gauge redundancy, the gauge-invariant Hilbert space is the space of class functions on SU(2). Let \(\chi_\ell\), \(\ell=0,1,\ldots\), denote the irreducible characters of dimension \(\ell+1\). They are an orthonormal basis for normalized Haar measure. Use the round-S3 Laplacian normalization

\[
-\Delta\chi_\ell=\ell(\ell+2)\chi_\ell.
\]

The fundamental character obeys the exact fusion rule

\[
\chi_1\chi_\ell=\chi_{\ell+1}+\chi_{\ell-1},
\qquad\chi_{-1}=0.
\tag{Y19}
\]

These statements can also be checked through a second lawful representation. Write the eigenvalues of an SU(2) matrix as \(e^{\pm i\theta}\), \(0\le\theta\le\pi\). Normalized Haar measure on class functions is \((2/\pi)\sin^2\theta\,d\theta\), and

\[
\chi_\ell(\theta)=\frac{\sin((\ell+1)\theta)}{\sin\theta}.
\]

The unitary map \((\mathcal U\psi)(\theta)=\sqrt{2/\pi}\sin\theta\,\psi(\theta)\) sends the characters to the ordinary orthonormal sine basis of \(L^2(0,\pi)\). Direct differentiation transforms the radial Laplacian into \(-d^2/d\theta^2-1\) with Dirichlet boundary conditions. Thus the same operator is simultaneously a gauge-invariant rotor, an infinite character recurrence, and a one-dimensional differential operator; no observable or norm has been dropped.

For

\[
H_{\kappa,\nu}=\kappa(-\Delta)+\nu(2-\chi_1),
\qquad\kappa>0,\quad\nu\ge0,
\tag{Y20}
\]

the potential lies between zero and \(4\nu\). This is the single-plaquette electric-plus-Wilson Hamiltonian, with geometric and coupling constants absorbed into \(\kappa,\nu\). It acts by the infinite Jacobi matrix

\[
(Ha)_\ell=
\bigl(\kappa\ell(\ell+2)+2\nu\bigr)a_\ell
-\nu a_{\ell-1}-\nu a_{\ell+1}.
\tag{Y21}
\]

Equivalently,

\[
\mathcal U H_{\kappa,\nu}\mathcal U^{-1}
=\kappa\left(-\frac{d^2}{d\theta^2}-1\right)
+2\nu(1-\cos\theta),
\quad\theta\in(0,\pi),
\]

with Dirichlet endpoints. This is an exact differential representation of the same spectral problem, not a semiclassical replacement.

Take \(\kappa=1,\nu=10\), retain \(\ell=0,\ldots,6\), and test the threshold

\[
E=97/5.
\]

The first omitted electric eigenvalue is \(7\cdot9=63>E\). The retained-to-residual coupling reaches only \(\chi_7\). Consequently the entire infinite residual return is a scalar acting on the last retained character:

\[
\Sigma(E)=\sigma(E)|\chi_6\rangle\langle\chi_6|,
\]

with

\[
\frac{250}{209}\le\sigma(E)\le\frac{250}{109}.
\tag{Y22}
\]

For the upper bound alone, even the weaker lower endpoint zero suffices. The retained diagonal is

\[
(20,23,28,35,44,55,68),
\]

with all off-diagonal entries \(-10\). Subtract \(E\) from the diagonal and \(\sigma\) from the final entry. Exact LDL pivots are generated recursively by

\[
d_0=20-E,\qquad
d_j=j(j+2)+20-E-\frac{100}{d_{j-1}}\quad(1\le j\le6),
\]

with an additional \(-\sigma\) in \(d_6\). At \(\sigma=0\), these pivots are

\[
\left(
\frac35,
-\frac{2446}{15},
\frac{56339}{6115},
\frac{1336942}{281695},
\frac{11798183}{3342355},
\frac{428899074}{58990915},
\frac{37363508741}{1072247685}
\right).
\]

At the other endpoint \(\sigma=250/109\), only the final pivot changes, to

\[
\frac{3804560531519}{116874997665}>0.
\]

Both endpoint matrices are nonsingular and have the exact sign pattern

\[
(+,-,+,+,+,+,+).
\]

Theorem Y4 proves that the **full infinite character-space Hamiltonian** has exactly one eigenvalue below \(97/5\), with no eigenvalue equal to that threshold.

For the ground energy, use the explicit trial vector with coefficients

\[
v=(100,118,76,32,9,2,0,0,\ldots).
\]

Its exact norm squared is \(30809\), and its exact energy form is \(251484\). Therefore

\[
E_0\le\frac{251484}{30809}=8.162679\ldots<97/5.
\]

The inertia count shows the ground state is unique and the next eigenvalue satisfies \(E_1>97/5\). Hence

\[
\boxed{E_1-E_0>
\frac{97}{5}-\frac{251484}{30809}
=\frac{1731053}{154045}>11.23.}
\tag{Y23}
\]

The result is a proof about the infinite-dimensional Hamiltonian (Y20), not merely a numerical eigenvalue calculation on seven modes. The seventh mode is an interface; the discarded infinity is bounded by the electric operator and the sign of the original Wilson potential.

The attached exact-check script verifies the character fusion identities, rational endpoint inertias, trial energy, return moment inequalities, explicit finite failure witnesses, and the Schur identities. It produces 70 exact rational or symbolic assertions and a JSON certificate. The analytic tail and operator-order arguments are the written proofs above. No claim is made that this analytic theorem has been compiled in Lean.

## 6. What this does and does not transfer to four-dimensional Yang–Mills

The three mechanisms are now separated precisely:

- **Gauge reduction:** Gauss-law invariance selects the physical state space. It does not itself produce a gap.
- **Return acquisition:** the Schur self-energy preserves the influence of eliminated electric modes on the retained physical states, including the derivative metric needed for their norms.
- **Coercive closure:** a source-derived kinetic or other residual bound closes the infinite tail. This is the part that makes the finite certificate a theorem about the full operator.

The finite-graph procedure applies to Abelian groups as well. That is correct: a finite compact Abelian rotor can be gapped. It cannot, by this fact alone, distinguish the four-dimensional weak-coupling Abelian continuum from a proposed non-Abelian mass gap. For example at \(\nu=0\), the SU(2) class-function gap in this normalization is \(3\kappa\), while the U(1) rotor gap is \(\kappa\). Both disappear if \(\kappa\to0\).

On a growing gauge lattice, the elementary bound \(v\) in (Y15) grows with the number of plaquettes. The vacuum energy is generally extensive, and a kinetic cutoff above it can require an enormous retained space. In a continuum scaling limit, the graph and couplings change together. The fixed-source completeness theorem does not justify exchanging those limits or give a positive lower bound independent of them.

### The sharpened next theorem to seek

Construct physical block interfaces for the actual Wilson or Hamiltonian family, with their joint boundary law and gauge constraints retained, such that:

1. the omitted excitation sector has a uniform relative coercivity bound;
2. the acquired return operator has a uniform spectral enclosure on the retained sector;
3. the derivative metric \(-F'(E)\), or its transfer analogue, remains controlled;
4. the interaction between blocks is preserved with certified tails, rather than independently refreshing their boundary variables;
5. the resulting physical-time bound passes to a dense continuum observable domain at one fixed physical time.

In the Hamiltonian formulation, a sufficient finite-block target is the relative inequality (Y13), with constants that survive the gluing and scaling limit. In the transfer formulation, it is (Y10) with common \(q<1\), together with a bound on all dark residual sectors. The two are exact versions of the same principle: **a description forces a gap when every retained excitation and every way it can return from omitted structure is quantitatively excluded from the low-energy window.**

The one-plaquette computation demonstrates this principle end to end. The missing continuum theorem is now an acquisition and uniformity statement about those actual return quantities, not an invitation to infer a gap from noncommutativity or from a change of coordinates alone.

## Primary references and attribution

1. J. Kogut and L. Susskind, *Hamiltonian formulation of Wilson's lattice gauge theories*, Physical Review D 11 (1975), 395–408. [DOI](https://doi.org/10.1103/PhysRevD.11.395).
2. G. Dusson, I. M. Sigal, B. Stamm, *The Feshbach–Schur map and perturbation theory* (2021). [Author preprint](https://arxiv.org/abs/2105.02058).
3. G. Dusson, I. M. Sigal, B. Stamm, *Analysis of the Feshbach–Schur method for the Fourier spectral discretizations of Schrödinger operators*, Mathematics of Computation 92 (2023), 217–249. [Author preprint](https://arxiv.org/abs/2008.10871).
4. K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Annals of Physics 110 (1978), 440–471. [DOI](https://doi.org/10.1016/0003-4916(78)90039-8).

The source papers establish the classical setting and tools. The explicit formulations, moment enclosure, rational numerical certificate, and connecting arguments above are derived and checked in this work. No priority claim is made for Schur, min–max, representation-theoretic, or resolvent identities.


---

# Part XII. The shared determinantal and coercive defect

The factoring and gauge-theory constructions share a concrete algebraic object: a matrix of failures to preserve a relation. The coefficient field determines how the same matrix can be used.

## 1. A rank certificate that transports across coefficient systems

Let \(M\) be an \(r\times d\) matrix, with \(r\geq d\), over a commutative ring. Its maximal minors generate the determinantal ideal

\[
I_d(M)=\langle\det M_J: J\subset\{1,\ldots,r\},\ |J|=d\rangle.
\]

For any map of the coefficient ring into a field \(k\), the specialized matrix has full column rank exactly when at least one of those minors remains nonzero. This statement follows from ordinary field rank and commutes with specialization. It does not use positivity.

For an integral matrix, rank loss modulo different hidden primes can therefore be tested through integer determinants and gcds. The observer-acquisition algorithm in this package finds useful nonunits during elimination rather than requiring enumeration of all minors.

Over \(\mathbb C\), equip the spaces with their stated Euclidean inner products. Cauchy–Binet gives the additional identity

\[
\det(M^*M)=\sum_{|J|=d}|\det M_J|^2.
\tag{1}
\]

Consequently, if \(\|M\|^2\leq L\) and one maximal minor has magnitude at least \(\eta>0\), then

\[
M^*M\succeq\frac{\eta^2}{L^{d-1}}I.
\tag{2}
\]

**Proof.** Let \(\lambda_1\leq\cdots\leq\lambda_d\) be the eigenvalues of \(M^*M\). Equation (1) implies \(\prod_i\lambda_i\geq\eta^2\), while each \(\lambda_i\leq L\). Hence \(\lambda_1\geq\eta^2/L^{d-1}\). \(\square\)

Over a finite field, the terms in (1) can cancel, so the Gram determinant is not an interchangeable rank test. For example, the nonzero column \((1,2)^T\) over \(\mathbb F_5\) has zero square norm. The determinantal ideal remains the lawful common object; a positive Gram operator is an additional consequence available over the real or complex numbers.

## 2. One commutator matrix, two useful consequences

Set

\[
K_D=\begin{pmatrix}0&D\\1&0\end{pmatrix},\quad
B=aI+bK_D,\quad
S=I+E_{12}.
\]

For a traceless matrix \(X=xH+yE_{12}+zE_{21}\), with \(H=\operatorname{diag}(1,-1)\), define

\[
\mathcal M_{b,D}X=([B,X],[S,X]).
\]

Over any field of odd characteristic, \([S,X]=0\) forces \(x=z=0\). The remaining equation is \(b y=0\). Thus

\[
\operatorname{rank}\mathcal M_{b,D}=
\begin{cases}2,&b=0,\\3,&b\ne0.\end{cases}
\tag{3}
\]

If \(b\) vanishes modulo one prime divisor of \(N\) and remains nonzero modulo another, this same centralizer defect splits the two components. The arithmetic certificate is \(1<\gcd(b,N)<N\).

Over the reals, direct multiplication instead gives

\[
\|\mathcal M_{b,D}X\|_F^2
=4[1+b^2(D^2+1)]x^2+2z^2+2b^2(Dz-y)^2.
\tag{4}
\]

With \(\|X\|_F^2=2x^2+y^2+z^2\), the quantitative lower bound is

\[
\boxed{
\|\mathcal M_{b,D}X\|_F^2
\geq
\frac{2b^2}{1+(D^2+1)b^2}\,\|X\|_F^2.
}
\tag{5}
\]

To verify the \((y,z)\) part, its positive matrix has trace \(2[1+(D^2+1)b^2]\) and determinant \(4b^2\), so its smaller eigenvalue is at least determinant divided by trace. The \(x\)-coefficient satisfies the same bound. At \(b=0\), the \(E_{12}\) direction survives exactly. As \(b\to0\), the displayed coercivity tends to zero.

In the Pell example \(D=2\), powering the source matrix modulo \(253\) produces \(b=55\). Equation (3) has rank two modulo \(11\) and rank three modulo \(23\); \(\gcd(55,253)=11\). The real version (5) is a finite-dimensional analogue of controlling a common Lie-algebra centralizer. Rewriting this gcd as a centralizer computation does not make the factor algorithm faster. It identifies an exact structure shared with the gauge-theory compatibility problem.

For actual gauge holonomies, the corresponding matrix stacks \(I-\operatorname{Ad}_{h_e}\), and its kernel is the Lie centralizer of the generated holonomy group. A local coercivity theorem for this matrix is not automatically a physical Hamiltonian gap. The physical transfer or Hamiltonian comparison remains necessary.

## 3. Turning noncommuting patterns into an actual measure inequality

Pointwise full rank does not give a uniform lower bound under a changing source measure. Here is an exact way to acquire such a bound from measurable events.

**Theorem (finite-pattern covariance certificate).** Let \(F(\omega):V\to W\) be a square-integrable random operator between finite-dimensional Hilbert spaces. Suppose disjoint events \(E_1,\ldots,E_s\) satisfy

\[
\mathbb P(E_i)\geq w_i>0,
\qquad
\|F(\omega)-M_i\|\leq\delta\quad(\omega\in E_i),
\]

and

\[
\sum_i w_i M_i^*M_i\succeq\kappa_0I.
\]

Then for every \(0<\theta<1\),

\[
\boxed{
\mathbb E[F^*F]\succeq
\left[(1-\theta)\kappa_0-
(\theta^{-1}-1)\delta^2\right]I.
}
\tag{6}
\]

In particular, \(\theta=1/2\) yields \(\kappa_0/2-\delta^2\).

**Proof.** For \(\omega\in E_i\), write \(Fv=M_iv+e\), where \(\|e\|\leq\delta\|v\|\). The inequality \(2ab\leq\theta a^2+\theta^{-1}b^2\) gives

\[
\|Fv\|^2\geq(1-\theta)\|M_iv\|^2
-(\theta^{-1}-1)\delta^2\|v\|^2.
\]

Integrate on each event. Positive matrix terms use \(\mathbb P(E_i)\geq w_i\), while the negative scalar term uses \(\sum_i\mathbb P(E_i)\leq1\). The contribution outside the events is nonnegative. This proves (6). \(\square\)

For independent identically distributed unitary transports \(U,U'\), put \(P=\mathbb EU\). The exact identity

\[
I-P^*P=\frac12\mathbb E[(U-U')^*(U-U')]
\tag{7}
\]

converts (6), applied to \(F=U-U'\), into a strict contraction theorem for the averaged transport. In particular, a finite collection of relatively separated transport patterns, together with source-derived probability floors, is sufficient. The law in (7) must be the actual law being studied.

### How a probability floor can be proved from a specified source

If the source measure has density

\[
d\mu=Z^{-1}e^{-S}\,d\nu,
\qquad \sup S-\inf S\leq C,
\]

relative to a probability reference measure \(\nu\), then

\[
\mu(E)\geq e^{-C}\nu(E).
\tag{8}
\]

The two-copy measure needed in (7) has lower bound \(e^{-2C}\nu\otimes\nu\). The estimate follows by bounding the numerator below by \(e^{-\sup S}\nu(E)\) and \(Z\) above by \(e^{-\inf S}\).

For a finite Wilson conditional law in actual free-link coordinates, the action terms touching the variable links give a concrete finite value of \(C\). Boundary constraints must be included in the reference law. Equation (8) yields a finite-cutoff certificate whenever the chosen patterns are attainable. It does not by itself give a useful continuum-uniform bound: the action oscillation, relevant event volumes, or transport directions can deteriorate with the cutoff and volume.

This makes a next non-Abelian acquisition problem concrete. Choose gauge-invariant or gauge-covariant physical-block patterns whose relative transport matrices form a coercive frame; prove probability and perturbation bounds from the same Wilson law; then compare that contraction with the full physical return operator. A frame obtained by changing the measure, or a bound only for a sampler, cannot discharge the physical spectral step.

## 4. The useful distinction between arithmetic and analytic failure

The matrix of relational defects is common. Its interpretation is typed:

| Coefficient system | Certificate | Forced consequence |
|---|---|---|
| \(\mathbb Z/N\mathbb Z\) | Nonzero nonunit pivot or differing prime ranks | A proper gcd factor |
| \(\mathbb F_p\) | A nonzero maximal minor | No common kernel in the tested directions |
| \(\mathbb R\) or \(\mathbb C\) | A minor lower bound and operator norm ceiling | Quantitative coercivity |
| A specified probability law | Coercive patterns with probability floors | Positive covariance or averaged-transport contraction |
| A physical Hilbert-space decomposition | Retained matrix plus a certified residual response | Exclusion of a spectral interval |

This gives a lawful way to translate methods. It preserves the common equations and replaces the certificate according to the coefficient system, instead of silently importing real positivity into modular arithmetic or a modular rank test into continuum dynamics.


---

# Part XIII. What finite observations can force

This section supplies an exact test for a proposed shortcut from finite correlations to a mass gap. It also explains why an independently certified residual bound, or an exact closure identity, changes the problem decisively. These are theorems about positive transfer operators; the countermodels are not asserted to be Yang–Mills theories.

## 1. Equal finite correlations, different spectral conclusions

**Theorem (finite-moment ambiguity with a unique vacuum).** For every integer \(m\geq0\), there exist two positive self-adjoint transfer contractions \(T_0,T_\infty\), each with a unique eigenvector of eigenvalue one, and centered unit probes \(v_0,v_\infty\), such that:

1. The probes are cyclic in the respective orthogonal complements of the vacuum.
2. For every \(0\leq k\leq m\),
   \[
   \langle v_0,T_0^k v_0\rangle=
   \langle v_\infty,T_\infty^k v_\infty\rangle.
   \]
3. The first transfer operator has a strictly positive Hamiltonian gap, whereas the second has positive energies accumulating at zero and no additional vacuum eigenvector.

**Proof.** Choose distinct rational nodes \(0<x_0<\cdots<x_m<a<1\), and positive rational weights \(w_i\) summing to one. Set

\[
\mu_0=\sum_{i=0}^m w_i\delta_{x_i}.
\]

Let \(L_i(t)=\prod_{j\ne i}(t-x_j)/(x_i-x_j)\) be the Lagrange polynomials. For every polynomial \(p\) of degree at most \(m\),

\[
p(t)=\sum_i L_i(t)p(x_i).
\tag{1}
\]

Choose any probability measure \(\nu\) on \((a,1)\) with infinitely many atoms tending to one and no atom at one. Since the \(L_i\) are bounded on \([a,1]\), choose \(\eta>0\) so small that

\[
\widetilde w_i=w_i-\eta\int L_i(t)\,d\nu(t)>0
\]

for every \(i\). Define

\[
\mu_\infty=\sum_i\widetilde w_i\delta_{x_i}+\eta\nu.
\]

The identity \(\sum_iL_i=1\) proves that \(\mu_\infty\) has mass one. Integrating (1) proves

\[
\int p\,d\mu_\infty=\int p\,d\mu_0
\qquad(\deg p\leq m).
\tag{2}
\]

On \(\mathbb C\Omega\oplus L^2(\mu_\bullet)\), define

\[
T_\bullet=1\oplus M_x,
\qquad v_\bullet=0\oplus1.
\]

Because neither measure has an atom at one, \(\Omega\) is the unique eigenvector of eigenvalue one, up to scaling. Polynomials are dense in \(L^2(\mu_\bullet)\): Stone–Weierstrass gives density in the continuous functions on the compact support, and continuous functions are dense in \(L^2\). Thus each probe is cyclic. Equation (2) is precisely the required finite-correlation identity.

For any fixed physical time \(t_*>0\), put \(H_\bullet=-t_*^{-1}\log T_\bullet\). The first operator has gap \(-t_*^{-1}\log x_m>0\). The second has energies \(-t_*^{-1}\log t_j\downarrow0\), where \(t_j\) are the tail atoms. Its vacuum is still unique. This proves all assertions. \(\square\)

### An entirely rational infinite-tail example

For \(m=4\), take \(x_i=(i+1)/12\), \(w_i=1/5\), and

\[
\nu=\sum_{j=2}^\infty2^{1-j}\delta_{1-2^{-j}}.
\]

The infinite-tail moments are exactly

\[
\int t^k\,d\nu(t)=
\sum_{h=0}^k(-1)^h\binom{k}{h}
\frac{1}{2^h(2^{h+1}-1)}.
\tag{3}
\]

This follows by expanding \((1-2^{-j})^k\) and summing geometric series. Therefore no numerical cutoff is involved. The choice \(\eta=1/15400\) gives positive corrected weights

\[
\left(
\frac{9756757}{50127000},
\frac{320723}{1432200},
\frac{121013}{759500},
\frac{1449202}{6265875},
\frac{1365887}{7161000}
\right).
\]

Both measures have the same moments through degree four:

\[
\left(1,\frac14,\frac{11}{144},\frac5{192},\frac{979}{103680}\right).
\]

One has transfer spectral radius \(5/12\) on its centered sector. The other has centered spectral radius one, no atom at one, and a tail of arbitrarily small positive energies. The accompanying exact-rational script checks the construction for all orders \(0\) through \(16\), with 153 moment equalities and 153 independent coefficientwise interpolation identities.

### What this changes in the research strategy

The distinction between these models is not a disconnected sector that the probe can never see. The probe is cyclic. The distinction appears in later correlations, beyond the chosen finite horizon. A finite collection of exact measurements can therefore leave the mass-gap consequence unresolved even when it comes from a positive transfer operator and the vacuum is known to be unique.

The positive route has two precise forms:

- An **exact closure identity** can force every later correlation from finitely many measurements. The positive Hankel/Gram theorem in this package does exactly this for a finite cyclic sector.
- A **residual inequality** can control infinitely many omitted correlations without representing them one by one. The Schur return and finite-graph Hamiltonian certificates in this package do exactly this under explicit tail estimates.

The theorem does not show that finite certificates of Yang–Mills are impossible. It proves that a finite certificate needs mathematical information beyond an arbitrary finite moment list. Positivity together with exact rank stabilization, source identities, or a uniform tail bound supplies such additional information.

## 2. Static geometry versus acquired arithmetic separation

The following elementary observation locates another acquisition cost precisely.

**Proposition (a fixed integral observation module has finitely many exceptional rank primes).** Let \(A_1,\ldots,A_s\) be fixed \(d\times d\) integer matrices and let \(q_1,\ldots,q_b\) be fixed integer row vectors. Form the finite matrix \(W\) whose rows are

\[
q_iA_w,\qquad |w|\leq d-1.
\]

Let \(r=\operatorname{rank}_{\mathbb Q}W>0\), and let \(\Delta\) be the positive greatest common divisor of all nonzero \(r\times r\) minors of \(W\). For every prime \(p\), the full observer module over \(\mathbb F_p\) has rank less than \(r\) if and only if \(p\mid\Delta\).

**Proof.** Over any field, let \(O_k\) be the row span for words of length at most \(k\). If \(O_k=O_{k+1}\), the space is stable under every right multiplication \(A_j\), so it already equals the full observer module. If the initial row space is nonzero, every strict increase raises its dimension by at least one; hence stabilization occurs by \(k=d-1\). If every initial row vanishes, all rows vanish. Thus \(W\) gives the full observer rank over every field.

All \((r+1)\)-minors of the integral matrix vanish, so the rank over \(\mathbb F_p\) cannot exceed \(r\). It drops exactly when all \(r\)-minors vanish modulo \(p\), which is exactly \(p\mid\Delta\). \(\square\)

The case \(r=0\) is identically zero over every prime and gives no rank distinction.

This proposition does not imply that a fixed recurrence has only finitely many useful factor tests. A fixed Pell matrix can generate infinitely many different outputs as its exponent varies. The proposition distinguishes **acquiring its fixed closed representation** from **selecting a useful arithmetic test inside that representation**. Powering, evaluating a polynomial in the matrix, changing a curve, or choosing a new source-dependent observer can introduce new discriminating integers. Their acquisition is an additional mathematical task.

Consequently, the small dimension of the Pell representation is an exact compression result. It is not, by itself, a theorem that an exponent separating arbitrary hidden prime factors can always be found in polynomial time.

## 3. The constructive common conclusion

For both factoring and spectral exclusion, an acquired representation must preserve the distinction on which the requested consequence depends. The certificates differ in type:

- Over \(\mathbb Z/N\mathbb Z\), a nonzero coefficient that cannot be inverted supplies a gcd witness. It can resolve the factoring task immediately.
- In a positive Hilbert space, a zero residual norm supplies an equality, and a coercive lower bound for the actual spectral quadratic form or omitted tail operator can exclude a whole spectral interval. An unmeasured small tail can still change whether a gap exists.

The algebra tells us which finite relations to seek. The source law determines whether those relations can be acquired with the required size, precision, and uniformity. The program advances when both parts are supplied together.


---

# Part XIV. Absorption, return, and permanent escape

The return-operator construction also applies to stochastic absorption problems. This connects the present work to the earlier absorption-versus-escape program, while preserving the part that still needs proof for its arithmetic walk. The result below is general Markov-chain mathematics; no absorption claim for that particular walk is assumed.

Finite-state stochastic complementation is classical; see C. D. Meyer, [*Stochastic Complementation, Uncoupling Markov Chains, and the Theory of Nearly Reducible Systems*](https://doi.org/10.1137/1031050). Here the entrywise nonnegative formulation makes an infinite interior and its possible nonreturn explicit.

## 1. Exact elimination without an invertible full residual operator

Let a discrete-time Markov chain have an absorbing target \(\partial\), a finite retained set \(K\), and a countable interior \(I\). Its transition matrix on non-target states is substochastic and has the block form

\[
P=\begin{pmatrix}A&B\\C&D\end{pmatrix}.
\]

The vectors of immediate target probabilities are

\[
a=\mathbf1_K-A\mathbf1_K-B\mathbf1_I,
\qquad
d=\mathbf1_I-C\mathbf1_K-D\mathbf1_I.
\]

All entries are nonnegative. Define the retained first-return kernel and the probability of target absorption before the next retained return by monotone sums:

\[
R=A+\sum_{n=0}^{\infty}BD^nC,
\qquad
r=a+\sum_{n=0}^{\infty}BD^n d.
\tag{1}
\]

Each matrix entry in (1) is a sum of probabilities of disjoint events, so the sums exist and are bounded even when \(\sum D^n\) is not a bounded operator.

The interior survival vector

\[
h=\lim_{n\to\infty}D^n\mathbf1_I
\]

exists because the sequence decreases pointwise. It is the probability of never reaching either \(K\) or \(\partial\) after starting in the interior. Define

\[
e=Bh.
\]

Then the exact conservation law is

\[
\boxed{R\mathbf1_K+r+e=\mathbf1_K.}
\tag{2}
\]

**Proof.** Since \(C\mathbf1_K+d=(I-D)\mathbf1_I\), the finite telescoping identity gives

\[
\sum_{n=0}^{M-1}BD^n(C\mathbf1_K+d)
=B\mathbf1_I-BD^M\mathbf1_I.
\]

Take the monotone limit and use \(A\mathbf1_K+a+B\mathbf1_I=\mathbf1_K\). \(\square\)

Thus a row deficit in the retained first-return kernel has two possible causes: successful target absorption and permanent loss into the omitted interior. They must remain distinct outputs. Declaring every nonreturn to be successful absorption would change the problem.

## 2. Absorption is determined by the retained return law and its loss channels

Let \(u_K\) be the probability of eventually hitting the target from \(K\). Decomposing by the number of retained returns before absorption yields

\[
\boxed{u_K=\sum_{j=0}^{\infty}R^j r.}
\tag{3}
\]

Equivalently, it is the least nonnegative solution of \(u=r+Ru\). If \(\rho(R)<1\), then

\[
u_K=(I-R)^{-1}r.
\]

In particular, if \(e=0\), conservation gives \(r=\mathbf1-R\mathbf1\), and telescoping again gives

\[
\boxed{u_K=\mathbf1-\lim_{j\to\infty}R^j\mathbf1.}
\tag{4}
\]

Therefore absorption from every retained state is certain exactly when both there is no loss into the interior and the retained return process does not persist forever without absorption. Because \(K\) is finite, an equivalent certificate is

\[
e=0,\qquad R^m\mathbf1\leq q\mathbf1
\quad\text{for some }m\geq1,\ 0\leq q<1.
\tag{5}
\]

For necessity, certain absorption implies \(e=0\) and \(R^j\mathbf1\to0\). Finiteness of \(K\) then allows a common \(m\) with every entry at most \(1/2\). For sufficiency, (5) gives geometric decay in the number of retained returns. This is completeness of the certificate once the actual return and loss data have been acquired; it does not give an algorithm for acquiring them. It need not bound the elapsed physical number of original-chain steps.

Coverage of starting states is also explicit. From the interior,

\[
u_I=\sum_{n\geq0}D^n(d+C u_K).
\]

If \(u_K=\mathbf1\), this becomes \(u_I=\mathbf1-h\). Thus absorption from **every** state requires \(h=0\) throughout the required interior. Merely knowing \(e=Bh=0\) can miss escaping interior states inaccessible from the chosen boundary.

An exact finite example already shows why the full inverse is unnecessary. Take

\[
A=1/6,\quad B=(1/3,1/6),\quad C=(1/2,0)^T,
\quad D=\operatorname{diag}(1/4,1),
\]

with immediate target probabilities \(a=1/3\), \(d=(1/4,0)^T\). The second interior state is a permanent trap, so \(I-D\) is singular. Nevertheless the return and target series converge exactly:

\[
R=7/18,\qquad r=4/9,\qquad e=1/6,
\qquad u_0=8/11.
\]

The trap is invisible to the return series but remains visible to the escape output. Both outputs are required for the requested absorption consequence.

## 3. A worked infinite interior: the same finite boundary can absorb or escape

Take \(K=\{0\}\). From \(0\), the chain is absorbed with probability \(a>0\), enters state \(1\) with probability \(b\), or stays at \(0\) with probability \(c\), where \(a+b+c=1\). In \(I=\{1,2,\ldots\}\), move upward with probability \(p\in(0,1)\) and downward with probability \(q=1-p\).

Let \(s\) be the probability of returning from \(1\) to \(0\). Solving the finite gambler's-ruin recurrence on \(\{0,\ldots,L\}\), then letting \(L\to\infty\), gives

\[
s=\begin{cases}1,&p\leq q,\\q/p,&p>q.\end{cases}
\]

For completeness, the probability of reaching zero before \(L\), starting from \(i\), is \((L-i)/L\) when \(p=q\), and

\[
\frac{(q/p)^i-(q/p)^L}{1-(q/p)^L}
\]

otherwise. Each expression satisfies the finite recurrence and boundary values; its monotone event limit proves the infinite formula.

The exact retained interface is now

\[
R=c+bs,\qquad r=a,\qquad e=b(1-s),
\]

and hence

\[
\boxed{u_0=\frac{a}{a+b(1-s)}.}
\tag{6}
\]

With \(a=b=1/2,c=0\), the symmetric interior \(p=q=1/2\) gives \(u_0=1\). The upward-biased interior \(p=2/3,q=1/3\) gives \(u_0=2/3\). Both have the same immediate boundary transitions. Their difference is entirely in the acquired return and escape data of the interior.

## 4. The derivative retains the time cost that the return probability forgets

For \(|z|<1\), the first-return generating kernel is

\[
R(z)=zA+z^2B(I-zD)^{-1}C.
\tag{7}
\]

At \(z=1\), its entrywise monotone limit gives the first-return probabilities. Its derivative at one, when finite, gives the corresponding first moment of the original elapsed return time. A boundary law can therefore be sufficient for absorption while being insufficient for expected duration.

For the half-line walk, let \(g(z)=\mathbb E_1[z^{\tau_0};\tau_0<\infty]\). A first-step decomposition and the strong Markov property give

\[
g(z)=z\bigl(q+p\,g(z)^2\bigr),
\]

so the solution vanishing at zero is

\[
g(z)=\frac{1-\sqrt{1-4pqz^2}}{2pz}.
\tag{8}
\]

For \(p=q=1/2\), \(g(1)=1\) but \(g'(1)=\infty\). The chain returns almost surely and has infinite expected return time. Also \(\|D^n\|_{\ell^\infty\to\ell^\infty}=1\) for every \(n\), since a state farther than \(n\) from zero cannot hit the boundary in \(n\) steps. More strongly, \(\|\sum_{n=0}^{M}D^n\|=M+1\). If \(I-D\) had a bounded inverse on \(\ell^\infty\), the telescoping identity would bound this norm by \(2\|(I-D)^{-1}\|\), a contradiction. Thus the full residual inverse is genuinely unavailable in this space.

Nevertheless the particular sandwiched series \(\sum BD^nC\) converges and supplies the exact absorption answer. This is a substantive instance of solving the required consequence without solving the entire omitted operator.

The same distinction appears in the Hamiltonian return construction. The reduced equation \(F(E)x=0\) retains spectral locations; its derivative \(-F'(E)=J_E^*J_E\) retains the norm of the reconstructed state. Here \(R(1)\) retains return probabilities; \(R'(1)\) retains return-time cost. The additional observable determines which derivative information the interface must preserve.

## 5. What this gives the arithmetic-walk program

For a particular absorption-versus-escape walk, one may choose a finite low-state boundary and treat the higher states as the interior. Equations (1)–(4) then give an exact target:

- acquire or bound the true return kernel from the actual arithmetic transitions;
- retain the permanent nonreturn vector \(e\), rather than converting it into absorption;
- prove \(h=0\) for all required interior starting states, or prove an explicit coverage statement that reduces those starts to the verified component;
- control repeated retained returns using the same source law;
- distinguish almost-sure return from finite expected duration.

For the previously discussed stochastic \(3n\pm1\) problem, the hard estimate is precisely an actual-law control of this interior loss and regenerated return mass. The biased-walk computation does not supply that estimate. It does show that the required boundary representation can be far smaller than the interior and can remain meaningful when the full residual resolvent is unbounded.


---

# Part XV. Verification and the continuing research object

## What was checked

The new factor constructor was exercised on 420 seeded explicit operator/observer systems over seven composite moduli and four dimensions. Every returned interface was checked against its intertwining identities; every returned factor was reconstructed from its actual source-word residual. The sample contained 173 factor returns, 247 closed interfaces, and 31 unequal-local-rank cases, all of which returned a factor. It also checked 3,196 norm-one points, 120 real commutator identities and inequalities, and exhaustive Cayley-source enumerations for 253 and 8051. These are exact algebraic checks, not a practical factoring benchmark.

The new gauge/return script checks 70 exact rational or symbolic statements. The independent review checks 15 additional identities, including an independent computation of the one-plaquette inertia through leading principal determinants, its trial energy, and the centralizer minors. The common-interface script checks 51 exact rational/modular statements. The finite-moment completion script checks 153 moment equalities and 153 coefficientwise interpolation identities. The Markov script checks the singular-interior example and 273 finite gambler's-ruin recurrence identities.

The general mathematical assertions are proved in the text. Finite tests support their implementations and concrete examples; they do not replace those general proofs.

## Lean scope

The new `common_Closure.lean` module contains eight theorems checked by Lean 4.19.0 with Std. Every audited declaration has an empty axiom-dependency list. The statements concern operator-word transport, preservation of factorized consequences, future-stable observations, and exact finite-field counterexamples to importing positive-norm reasoning into modular arithmetic.

The earlier normalization module contains sixteen separately checked theorems. Both modules and their compiler/source hashes are retained in the archive. Neither module formalizes the analytic spectral theorem, the infinite-dimensional gauge-tail bound, the complete factoring complexity result, or four-dimensional continuum Yang–Mills. Those results have the stated written proofs and supporting exact computations.

## Completion boundaries

| Statement | Standing after this extension |
|---|---|
| The Pell representation can be lawfully used to acquire a factor | Proved and executed |
| Given explicit finite operators, closure acquisition either succeeds with a checkable interface or returns a proper zero divisor | Proved and implemented |
| Different hidden-prime observer ranks force the constructor to factor | Proved |
| A random Cayley seed has the displayed exact conditional success law | Proved and exhaustively checked on two moduli |
| Every integer has a cheaply acquired separating operator/filter | Not proved by this construction |
| Seven retained modes certify the specified full SU(2) rotor gap | Proved with an infinite-tail enclosure and independently checked exact arithmetic |
| Finite-gauge-graph spectral thresholds away from the spectrum eventually admit the kinetic-bracket certificate | Proved at fixed source |
| These certificates stay uniformly small and retain a positive gap in the 4D continuum/infinite-volume limit | Not proved by the finite-source theorem |
| An arbitrary finite correlation list alone forces a mass gap | Disproved for general positive transfer operators by the explicit cyclic-probe completion theorem |
| Exact positive Hankel closure plus a finite inequality certifies the entire closed cyclic sector | Proved |
| A return law can determine absorption although the full residual inverse is unbounded | Proved and demonstrated |
| The particular stochastic arithmetic walk has no escape | Requires its actual interior nonreturn/transport estimate; not asserted here |

## What remains one coherent framework

The arithmetic and analytic branches do not identify all their source objects. They share exact operations: generate a family of consequences, acquire its closed span, identify the residual, eliminate only with a suitable certificate, and reconstruct the permitted outputs. Real positivity, finite-field rank, prime-power valuation, physical norms, and stochastic escape remain distinct typed data.

This preserves the original principle that equivalence and indistinguishability are different. The trace and coordinate return tests on a Pell torus have the same vanishing set over a field but different vanishing depth over a prime-power ring. A finite correlation list can agree for a gapped and gapless cyclic model, while a certified polynomial annihilator distinguishes them. A return probability can determine absorption but fail to determine expected duration. A reduced energy equation can locate an eigenvalue but requires its derivative metric to normalize the reconstructed state.

The framework gains strength by acquiring precisely those additional distinctions when the requested consequence or the lawful continuation demands them.
