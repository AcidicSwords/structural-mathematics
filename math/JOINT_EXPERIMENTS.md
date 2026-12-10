# Joint experiments: what a representation must preserve

Continuation of [SI.01–06](OPERATOR_CLOSED_INTERFACES.md). [Reproduction, pins and proof scopes](../applications/sufficient_interfaces/README.md).

## SI.07 — Joint experiments, lawful replacement and proof transfer

### A sufficient interface is a claim about a joint experiment

#### A formal model of replacement

A source has a set \(X\) of states, a family of admissible experiments \(\mathcal D\), and a relation \(R_d(x)\subseteq Y_d\) of possible *complete* observed transcripts. Include refusals, prices, time, and register restoration in the transcript precisely when the receiver can inspect them. An experiment may itself condition later actions on earlier output. Let
\[
 \mathsf P(x)=(R_d(x))_{d\in\mathcal D},\qquad
 N=\{(x,x'):\mathsf P(x)=\mathsf P(x')\}.
\]
A code \(C:X\to B\) has an exact decoder for these experiments iff \(\ker C\subseteq N\) (kernel pair). Necessity follows by composing the decoder. Sufficiency defines the decoder by any representative of a nonempty fiber; the kernel inclusion proves independence. This statement gives no effective choice. For deterministic transitions, if experiments include every allowed prefix followed by any experiment and test action availability, \(N\) is a congruence: apply the equality to that prefixed experiment. For nondeterminism one must choose trace, branching or distributional semantics; equality of final trace sets alone need not identify successors. For distributions take the distribution itself as the observation. For a linear source this construction specializes to SI.01. For a single yes/no decision the profile may have just two values while acquiring the bit is the entire problem.

**Replacement under overlap.** Suppose two modules can interact through a boundary \(B\), with relations \(L\subseteq X\times B\), \(R\subseteq B\times Z\). At each \((x,z)\) the actual composition tests \(L_x\cap R^z\ne\varnothing\). If \(C:B\to D\) is used independently on both sides, the new test is \(C(L_x)\cap C(R^z)\ne\varnothing\). It never loses a true witness. It is exact precisely when each apparent intersection implies a genuine one for that pair. If the right-hand tests include every singleton, exactness for all of them is equivalent to every \(L_x\) being a union of \(C\)-fibers: test \(\{b\}\) for each \(b\) in the saturation of \(L_x\). This proves a receiver-relative necessity as well as a sufficiency law.

The stronger test of observing a shared output at a specified code \(d\) requires the same implication *inside each fiber*. With costs, define \(\ell(b),r(b)\) with value \(+\infty\) for refusal. On a fixed fiber with finite attained separate minima, the joint price equals their sum precisely when the two argmin sets intersect, assuming the joint minimum is attained. Subtract the two separate minima: the resulting nonnegative slacks sum to zero exactly at a common minimizer. In infinite spaces distinct argmin sets may still allow a limiting sequence of joint slack zero; a positive lower bound requires a **uniform** separation. The gap between exact equalities and uniform estimates is already present here.

**Negative test.** For boundary pairs in \(\{0,1\}^2\) the diagonal and antidiagonal have identical individual projections but are disjoint. This small example is the logic behind retaining the actual mixed minors at 527, the cap at 31, a common exchange sector and metric for two loops, one order for the Santa credits, and one complementary pair for every transverse cubic term of a quantum phase. These are different realizations, not interchangeable proofs. In each case the repair is computed from actual transitions below.

#### What the new work borrows, and what it proves separately

* [OpenAI's fixed-width counting paper](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026) isolates shared measurements and then interpolates. [Its stated Lean scope](https://github.com/openai/math/blob/main/lean/docs/378.md) and [Anthropic's 3-SAT materials](https://github.com/anthropics/formal-math/blob/main/eth/README.md) concern subexponential time; one cannot substitute polynomial time. JP.04 bounds a specific moving-jet recovery grammar. The cubic construction below uses a different receiver: exact cancellation on affine fibers, with an algorithm to obtain the fibers. It pays in a different parameter, which can be linear. No external ETH premise is required.
* [Alpöge's November account, preserved in a source mirror](https://github.com/TomasOrtega/RH/blob/main/remark.md), and [CMI's December 4 statement](https://www.claymath.org/news/millennium-prize-problems-update/) concern RH, separate from the [December 7 files](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/). The latter supply 41 statements with missing main proofs, not an available absolute-shtuki construction. See the foundation inventory for every file, hash scope and comparison premise. We use no unproved arithmetic result. The transferable tactic is to impose independent local restrictions and bound the exceptional directions globally. In the integer theorem this is a literal root budget and a Bézout certificate over a composite ring. It is not a deduction of, or from, a claimed proof of abc, effective Roth, or Skolem. Infinite integer zero occurrence is stronger than modular nonvanishing on a bounded source window.
* The [Yang–Mills assessment](https://github.com/yang-mills-group/YM/blob/main/README.md) expressly separates existence from the mass gap and infinite-volume uniqueness. [OpenAI's O(n) scope](https://github.com/openai/math/blob/main/lean/docs/215.md) protects spin correlations on finite free-boundary graphs; it does not identify the full excited space. The useful test is to name the exact sector and prove a bound uniform in an indicated family. The two-loop proof retains both exchange sectors and interpolates a *positive form* with one shared penalty, not an observed eigenvalue.
* In the original polynomial geometry, an inverse branch requires a sheet, and a crossing has a local contact order. The arithmetic tower retained the old part by the deck involution. Here the exchange involution splits the gauge calculation, exterior contractions detect cubic and quartic compatibility, and the unobserved record ceiling changes a future probability. Neither similarity of a picture nor invertibility of a coordinate change pays for discovering the right detector. The constructions below include that cost or explicitly isolate it.
* The motion/phase and cable examples in SI.03 supply another diagnostic: if a port that appears invisible now returns later, the reduced model must carry the memory kernel or an error estimate summable against the actual occupation. In the record calculation monotone progress supplies such a bound **without** uniform one-step contraction. In the spectral problem it is a coercive tail floor. In counting it is an exactly vanishing third difference. Their proof obligations cannot be exchanged without a comparison theorem.

The primary sources above were checked for the stated scope; the external proof developments have not been independently rebuilt here. All six new records share the same question: which *simultaneously attainable* consequences must be preserved, and can we acquire or certify their compatibility at less cost than enumerating the interior?

## SI.08 — Composite-ring acquisition, scalar focusing and ordered witnesses

### A finite focusing law for integer factors and the cost of knowing a witness

A pair of measurements can each have identical local sizes and yet occupy different relative positions at different primes. That difference can split an integer. This chapter constructs a finite way to look for it, explains when the *whole* residual behavior reduces to one recurrence, and identifies why a similar demand on Boolean witnesses can be much stronger than deciding that one exists.

The decisive example uses \(N=527\). Both individual filtered Hankel determinants vanish modulo \(527\); in fact **no individual minor of the source or of either separately filtered matrix gives a proper factor**. Add the two filtered matrices, and their determinant becomes \(403\bmod527\), exposing \(\gcd(403,527)=31\). The proof below tells us how many such mixtures suffice when local ranks differ. It does not assume the factorization when constructing the measurements.

#### 1. Source, receiver and the future being purchased

Use \(R=\mathbb Z/N\mathbb Z\), \(N>1\), a finite explicit source \(A\in R^{D\times D}\), column \(v\), row \(q\), and \(h_k=qA^kv\). A polynomial acts via forward shift \(S\). Require a monic \(\mu\in R[x]\) of degree \(r\ge1\) with \(\mu(S)h=0\) and a unit pairing

\[
H=(h_{i+j})_{0\le i,j<r},\qquad \gcd(\det H,N)=1.
\]

These premises are checkable without factoring. For the recurrence evaluate the first \(D\) terms of \(qA^k\mu(A)v\). Cayley–Hamilton over a commutative ring propagates zero forever, so \(D+r\) source observations suffice for that check; the pairing needs \(2r-1\) observations. A proposal fitted to a short prefix has no such authority. A nonzero proper determinant gcd already splits \(N\); a zero determinant modulo \(N\) means this particular free-pairing certificate has failed.

Let \(C=R[x]/(\mu)\), free with ordered basis \(1,x,\ldots,x^{r-1}\). For a filter \(f\) write \(c_f\) for its remainder vector and \(M_f\) for multiplication by it on \(C\). The observed response \(e^{(f)}_k=qA^kf(A)v\) satisfies

\[
(e^{(f)}_0,\ldots,e^{(f)}_{r-1})^T=Hc_f,\qquad
H_f=(e^{(f)}_{i+j})_{i,j<r}=H M_f=M_f^T H.
\]

Indeed the \(j\)-th column is obtained by reducing \(x^jf\) modulo \(\mu\) before evaluation. Symmetry gives the final equality. Consequences:

* \(f(S)h=0\) exactly when \(\mu\mid f\); the unit pairing rules out a hidden smaller relation, including nonmonic ones.
* The ideal of every future response equals that of its first \(r\) terms, which equals the coordinate ideal of \(c_f\). In integer notation the observable divisor is \(\gcd(N,e_0,\ldots,e_{r-1})=\gcd(N,c_0,\ldots,c_{r-1})\).
* With a nonunit pairing the response formula remains true, but the last equality may fail. Locally modulo \(p^b\), write \(UHV=\operatorname{diag}(p^{s_i})\) with invertible \(U,V\), clipped zero exponent \(s_i=b\). Then
  \[
  \min_i v_p((Hc)_i)=\min\{b,\min_i(s_i+v_p((V^{-1}c)_i))\},
  \]
  with valuations on the left clipped at \(b\). The orientation of the input matters as much as the Smith exponents.

This is a one-generator specialization of the repository's receiver contract. The actual filtered response is the source, a specified linear combination of shifts. It is not necessarily one literal unfiltered trajectory. Read [AC.03–06](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/research/reconstructed/AC_and_positive.md), [FI.01–06](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/math/INTERFACES.md), the [Hankel formulation](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/formal/SpectralCertificates/HankelRealization.lean) and the [graded-wave FI.02 receiver section](https://github.com/AcidicSwords/structural-mathematics/blob/17d3d8753538c9be629c99a7ff9aba8a6516d7c2/math/FI02_DIRECT_RETURN_ACQUISITION.md). Here we retain the relative placement of several probe images and use it without first choosing a hidden prime.

#### 2. Exact common recurrence or a structural divisor

For filters \(f_1,\ldots,f_m\), \(m\ge1\), form

\[
Y=[H_{f_1}\ \cdots\ H_{f_m}],\qquad
D_j=\gcd(N,\text{all }j\times j\text{ minors of }Y),\quad D_0=1.
\]

A proper layer means \(1<D_j<N\). This refers to the **gcd of a whole layer**, not the gcd of each entry individually. A proper individual minor can exist even when the layer gcd is 1.

**Theorem 1 (joint regularity).** Under the source hypotheses, the following are equivalent:

1. Every \(D_j\) is \(1\) or \(N\).
2. The ideal \((\mu,f_1,\ldots,f_m)\) in \(R[x]\) has a monic generator \(g\). Equivalently \(g\) divides every input and is a polynomial Bézout combination of them.
3. The *entire* common annihilator
   \[
   \{a\in R[x]:a(S)e^{(f_i)}=0\text{ for every }i\}
   \]
   is generated by one monic polynomial \(\nu\).

In that case \(\mu=g\nu\), \(s=\deg\nu\) is the largest \(j\) with \(D_j=1\), and the quotient of continuations by complete joint silence is free of rank \(s\). This statement concerns the specified cyclic shifts and probes. It is stronger than having some shortest monic relation.

**Proof of 1 ⇒ 2.** The image of \(Y\) is carried by \(H^{-1}\) to the ideal \(I=\sum_i f_i C\). Work first over each local factor \(R_p=\mathbb Z/p^b\), where \(p^b\parallel N\). The unit determinantal layer \(s\) permits invertible row and column operations exposing an identity block of size \(s\); vanishing of all \((s+1)\)-minors forces the leftover block to be zero. This includes \(s=0,r\) with empty blocks. Equivalently all local Smith diagonals are made up of \(s\) units followed by zeros, with the same \(s\) everywhere.

Thus \(C/I\) is free of rank \(d=r-s\) over each local factor. Reducing further modulo \(p\) gives the quotient by a degree-\(d\) monic field gcd. Therefore \(1,x,\ldots,x^{d-1}\) form a basis modulo \(p\) and hence over \(R_p\): the corresponding square change-of-basis determinant is a unit. The same list works globally by CRT. Express \(x^d\) in that basis and subtract its expression to obtain a monic \(g\) vanishing in \(C/I\). Division by \(g\) leaves a remainder of degree \(<d\), which can vanish there only if zero. The kernel is precisely \((g)\). For the zero quotient take \(g=1\).

**Proof of 2 ⇒ 3.** Write \(\mu=g\nu\), \(f_i=g b_i\), and \(g=u_0\mu+\sum_i u_i f_i\). A polynomial \(a\) is silent precisely when \(\mu\mid af_i\) for every \(i\). The Bézout identity then gives \(\mu\mid ag\), hence \(g\nu\mid ag\). A monic polynomial is cancellable even over this ring with zero divisors: the leading coefficient of its product with a nonzero polynomial is the latter's leading coefficient. Hence \(\nu\mid a\). Conversely every multiple of \(\nu\) is silent. The common quotient is \(R[x]/(\nu)\).

**Proof of 3 ⇒ 1.** Since \(\mu\) itself is silent, \(\nu\mid\mu\). Let \(s=\deg\nu\). The kernel of \(Y^T\) consists of precisely the degree-\(<r\) coefficient vectors divisible by \(\nu\), by the symmetric Hankel formula. Every column of \(Y^T\) is a combination of the first \(s\) by monic reduction, and those first \(s\) columns give an injective map \(R^s\to R^{mr}\). This stays injective on each local CRT factor. If the columns lost rank modulo \(p\), a nonzero residue-kernel vector lifted and multiplied by \(p^{b-1}\) would be a nonzero kernel vector modulo \(p^b\). Thus the rank modulo every prime is \(s\); \(D_s=1\), while all larger minors vanish globally. This proves the equivalence and degree formulas. ∎

**The nonfree case is real.** Over \(R=\mathbb Z/8\), let \(\mu=x^2-1\), \(h=(1,0,1,0,\ldots)\) and \(f=4\). Then \(H=I_2\), \(H_f=4I_2\), \((D_1,D_2)=(4,8)\). The common annihilator is \((2,x^2-1)\): a remainder \(a+bx\) is silent iff both coefficients are even. A least-degree monic relation exists, but no monic polynomial generates the annihilator. The quotient has four elements, rather than the \(8^2\) possible windows suggested by an unconstrained order-two state. Nor does a free quotient imply a dynamical direct-sum decomposition into old and new sectors: for \(\mu=x^2\), \(f=x\), both \(g,\nu\) equal \(x\), and the nilpotent Jordan extension does not split as an \(R[x]\)-module over a field.

#### 3. Acquiring the alternative without knowing the primes

Reduce each filter modulo \(\mu\). For an exponent \(M\), computing \((x+b)^M-1\bmod\mu\) uses binary powering, at most \(2\lfloor\log_2 M\rfloor+1\) polynomial products for \(M\ge1\), and no division by a nonunit. Fold the filters into the current monic gcd, initially \(\mu\), by extended polynomial Euclid. Before each division, compute the integer gcd of the nonzero leading coefficient and \(N\).

* A nonunit yields a proper divisor and a polynomial witness that is a combination of the source recurrence and filter remainders. The coefficient's integer gcd can be checked independently.
* Otherwise division is valid, degrees decrease, and back-substitution yields a monic \(g\), quotients of every input, and a Bézout expression. Theorem 1 gives the exact residual generator \(\mu/g\). Filters need not be expanded: replacing one by its remainder changes the ideal with \(\mu\) by nothing.

Thus a proper determinantal layer **forces** this acquisition to split \(N\). No enumeration of minors is necessary. The converse fails because an intermediate bad pivot may reveal a factor even when the ideal is regular: modulo 15 use \(\mu=x^2-1\), \(f=1+3x\). Its multiplication determinant is \(-8\), a unit; the leading coefficient 3 still splits 15. This separates a structural obstruction from an opportunistic pivot.

The Euclid-or-factor alternative itself is established; compare Donadze and Vasiu, [Proposition 9 and Algorithm 1](https://doi.org/10.3390/math14132378), and the [FLINT dynamic-evaluation discussion](https://flintlib.org/doc/algorithms/polynomials/gcd.html). The use here joins it to source-certified common annihilators, precision and joint probe placement. No priority claim is made for the constituent algebra.

**Costs.** The explicit source certificate uses \(O((D+r)D^2)\) ring operations for dense propagation and a determinant check; the reference implementation computes this determinant by exact integer elimination on representatives. For \(m\) power filters of degrees described by exponents of at most \(L\) bits, schoolbook monic powering costs \(O(mr^2L)\) modular operations. Classical Euclid for each reduced pair uses \(O(r^2)\) modular operations and \(O(r)\) coefficient gcd/inversion tests. A chain of pairwise Bézout receipts suffices; the optional expanded multi-input weights and checking all response blocks cost more. Retaining all \(H_f\) by direct multiplication costs at most \(O(mr^3)\). Exhaustive minor checks are for small verification fixtures only. The number of source and filter trials, and success on those trials, are separate costs.

#### 4. A finite way to rotate several observations into one

**Theorem 2 (deterministic scalar focusing).** Suppose the ranks of the joint \(Y\) differ over two hidden prime fields dividing \(N\). Write \(T=r(m-1)\). Test \(\gcd(j,N)\) for \(2\le j\le T\), skipping \(j\ge N\). If none splits, use the scalar filters

\[
F_t=f_1+t f_2+\cdots+t^{m-1} f_m,\qquad t=0,1,\ldots,T.
\]

For at least one \(t\), the scalar Hankel \(H_{F_t}=\sum_i t^{i-1}H_{f_i}\) still has different ranks at those two primes. The preceding Euclid-or-factor test on these mixtures therefore splits \(N\). If the larger joint rank is \(r\), a single determinant for the successful mixture suffices.

**Proof.** Name the two primes only for analysis, with \(s_p>s_q\). Over \(\mathbb F_p\), put \(g_p=\gcd(\mu,f_1,\ldots,f_m)\), \(\nu_p=\mu/g_p\), \(b_i=f_i/g_p\). For every distinct monic irreducible \(\pi\mid\nu_p\), at least one \(b_i\) is nonzero modulo \(\pi\). Therefore \(\sum_i b_i t^{i-1}\) is a nonzero polynomial of degree at most \(m-1\) over \(\mathbb F_p[x]/(\pi)\). It excludes at most \(m-1\) residues \(t\in\mathbb F_p\). There are at most \(r\) such \(\pi\), even allowing repeated roots of \(\mu\). A prime \(p\le T\) would already have been found by the preliminary scan. Thus the \(T+1\) tested residues are distinct modulo \(p\); at least one avoids all exclusions. For that scalar mixture \(\gcd(\mu,F_t)=g_p\) modulo \(p\), retaining rank \(s_p\). At \(q\), the scalar image lies in the joint image and has rank at most \(s_q\). ∎

This is a bounded choice of observation direction, with no local factorization in the procedure. The mixture exploits commutativity and a single cyclic source. Arbitrary matrix families need not admit a single combination with the rank of their concatenation. Nor does this residue-field argument guarantee visibility of torsion when all prime ranks agree. Folding the original filters often costs less; focusing is useful when a single transmitted polynomial channel is required.

##### 4.1 Two independent ways to fail, followed by two repairs

**Intermediate layer, \(N=77\).** Use \(h_k=2^k+3^k+5^k\), \(\mu=(x-2)(x-3)(x-5)\). Its source Hankel determinant is \(36\), a unit. For \(f=x^{15}-1\) the remainder is \(c=1+53x+3x^2\), and

\[
H_f=\begin{pmatrix}31&40&58\\40&58&39\\58&39&23\end{pmatrix},\qquad
(D_1,D_2,D_3)=(1,11,77).
\]

The first response ideal is the whole ring. The determinant, equivalently the resultant times the unit \(\det H\), vanishes. The leading two-by-two minor is \(44\bmod77\). Polynomial acquisition reaches the same divisor by the literal identity

\[
\mu+(52+51x)c=22+66x\pmod{77},\quad \gcd(66,77)=11.
\]

**Relative placement, \(N=527\).** Retain the same \(\mu\) but take \(h_k=2^k+3^k+6\cdot5^k\). Use \(f_1=x^{24}-1\), \(f_2=(x+1)^{24}-1\). Their remainders in ascending order are \((8,227,454)\) and \((311,58,33)\). The individual matrices are

\[
H_1=\begin{pmatrix}326&2&379\\2&379&333\\379&333&73\end{pmatrix},
\qquad H_2=\begin{pmatrix}411&395&253\\395&253&507\\253&507&118\end{pmatrix}.
\]

Each has profile \((1,1,527)\). Exhausting the minors of each separately, and those of the source Hankel, gives no proper gcd. Their individual regular generators are \(x+491\) and \(x+150\); their difference gives \(\gcd(341,527)=31\). The joint profile is \((1,1,31)\); the first, second and fourth columns of \([H_1\ H_2]\) give determinant \(155\bmod527\). A single scalar sum is enough:

\[
\boxed{\det(H_1+H_2)=403\bmod527,\qquad\gcd(403,527)=31.}
\]

After factoring, the explanation is transparent. Modulo 17 the two filters kill different source modes (2 and 3); modulo 31 they both kill mode 5. They have equal individual ranks everywhere but different intersections. These are teaching sources, not examples of cryptographic advantage: the supplied small diagonal modes can also be probed directly. The advance is a proof of the sufficient relative information and a finite search for a scalar channel that retains it.

##### 4.2 Pell source, prime powers and changing the experiment

Let \(A=\begin{pmatrix}3&4\\2&3\end{pmatrix}\), \(q=v^T=(1,0)\), \(\mu=x^2-6x+1\). Here \(H=\begin{pmatrix}1&3\\3&17\end{pmatrix}\) has determinant 8. For odd \(N\) it is a unit pairing. At \(N=121\), \(f=x^{12}-1\), the remainder vector is \((77,55)\); its observed first window is \((0,77)\). The profile is \((11,121)\). The determinant of \(A^{12}-I\) is \(2-\operatorname{tr}(A^{12})\), which vanishes modulo 121. A scalar trace has spent both available 11-adic digits; the response still exposes one.

The executable scan takes \(N\) and a budget, testing distinct \(M_B=\mathrm{lcm}(1,\ldots,B)\). No local order or factor is an input.

| Integer | Outcome | First successful or terminal test |
|---:|---|---|
| 121 | factor 11 via a nonunit pivot | \(B=3,M=6\) |
| 253 | factor 11 via a nonunit pivot | \(B=3,M=6\) |
| 8051 | factor 83 via the whole response ideal | \(B=7,M=420\) |
| 10403 | saturated, no split | \(B=17,M=12252240\) |
| 100160063 | no split through \(B=50\) | last change at \(B=49\) |

Saturation means \(x^M-1\equiv0\bmod(\mu,N)\); later multiples must vanish too. A larger bound along this divisibility chain cannot restore information. The code changes the source to the norm-one element

\[
a+b\sqrt D=(t+\sqrt D)/(t-\sqrt D)
=(t^2+D+2t\sqrt D)/(t^2-D).
\]

It checks the denominator and coefficient gcds before constructing the multiplication matrix. On 10403, \(D=2\), seeds \(t=2,\ldots,11\), \(B\le30\) gave no split. Changing \(D\) to 3 succeeded at \(t=2,B=13,M=360360\), revealing 103. The hidden local group orders are not prerequisites for the code. Smooth group orders are still a condition for reliable success by this style of experiment; see H. C. Williams, [A p+1 Method of Factoring](https://doi.org/10.1090/S0025-5718-1982-0658227-7). A small certified representation and a favorable filter family are separate resources.

#### 5. Which version of the same demand would decide NP witnesses?

Let a finite verifier \(V_x(w)\in\{0,1\}\) be computable in polynomial time for witnesses of polynomial length \(n\), with padding as necessary. There are three distinct requests:

1. Verify one supplied witness.
2. Decide if some witness exists.
3. Compile a representation that retains the verifier's answer for every prefix and every possible continuation.

A uniform polynomial-time construction, from \(x\) and a fixed verifier, of a polynomial-size object with an exact polynomial-time existence decoder for **every** NP verifier would imply \(P=NP\) by composition. Conversely a polynomial-time decision algorithm can itself emit one bit for that weak contract. Reapplying it to constrained prefixes retrieves an actual witness in at most \(n+1\) decision calls. This equivalence does not buy request 3.

If instead the object is an exact deterministic ordered branching program for every witness and can be acquired with polynomially many explicit states and arcs, counting accepting paths also gives the number of witnesses in polynomial time. Each count needs at most \(n+1\) bits. This is a stronger demand, and the following simple family obstructs it regardless of the chosen read-once order.

**A positive construction.** For a CNF and an ordering of its variables, a live clause has variables on both sides of the cut. Store the subset of live clauses still unsatisfied. When the next variable arrives, insert the newly opened clauses, remove those it satisfies, and reject if an unsatisfied clause closes. This update depends only on the stored subset and the chosen bit. Induction on the prefix proves the state is sufficient for every suffix. If at most \(b\) clauses are live, at most \(2^b\) nonrejecting states occur at a cut. Merging identical states while adding path counts and retaining a predecessor gives an explicit exact counting and witness algorithm in \(2^b\operatorname{poly}(|V_x|,n)\) bit time. For \(b=O(\log |V_x|)\) it is polynomial. Width discovery or a good variable ordering is not free; the procedure takes an order and computes its live sets from the actual clauses.

**Theorem 3 (a fixed verifier requiring large ordered interfaces).** On an even \(k\times k\) square grid put a bit \(x_v\) at each vertex and a clause \(\neg x_u\lor\neg x_v\) on each edge. Satisfying assignments are independent sets. Every variable order has a cut requiring at least \(2^{k/64}\) distinct states for an exact deterministic continuation interface and at least that much dimension for a linear factorization of the Boolean answer matrix over any field, or through a free module over any \(\mathbb Z/N\). In contrast, row order gives at most \(2^{k+1}\) nonrejecting live-clause states at each cut. Thus the exponent is of order \(k=\sqrt n\) for these ordered models even though the all-zero witness immediately satisfies the formula.

**Proof.** Cut after half the grid has been read. If at least \(k/2\) rows contain both colors, there are at least \(k/2\) crossing edges. Otherwise there is both a full read row and a full unread row, since the mixed rows cannot account for either half. Every column then contains a crossing edge. Greedily choose a crossing edge and delete all crossing edges incident to its endpoints or their neighbors. The union of the two closed neighborhoods has at most eight vertices of degree at most four, so each choice removes at most 32 crossing edges. This leaves an induced crossing matching of \(a\ge k/64\) edges.

Set all bits outside the matching endpoints to zero. The prefix-by-suffix answer matrix on the endpoints is precisely

\[
\begin{pmatrix}1&1\\1&0\end{pmatrix}^{\otimes a}.
\]

Its integer inverse exists because the base determinant is \(-1\). There are \(2^a\) distinct rows and full rank after reduction over every prime; a smaller deterministic or linear boundary cannot reproduce the answers. In row order a cut crosses at most \(k\) vertical edges and one horizontal edge, proving the upper bound. ∎

This proof uses the established graph-CNF matching approach; see Bova and Slivovsky, [On Compiling Structured CNFs to OBDDs](https://doi.org/10.1007/s00224-016-9715-z). The integral tensor witness also certifies the linear obstruction at every modular precision. At \(k=12\) the executable compiler computes **162481813349792588536582997** independent sets with 466 maximum reachable nonrejecting states and 13 maximum live clauses. The grid theorem is about preserving all answers in an ordered pass, not a lower bound for unrestricted SAT or independent-set counting algorithms.

**An exact acquisition distinction under weaker access.** If the verifier is available only as a membership oracle on \(2^n\) witnesses, any correct exact deterministic algorithm must query all witnesses on the all-negative run. Otherwise put a unique positive answer at an unqueried witness. The transcript, adaptive choices and verdict do not change. Compactness of a supplied positive certificate is compatible with this exponential query cost. An explicit circuit, formula or matrix gives additional access, so the oracle statement is not a lower bound for those models.

#### 6. Verification and next construction

The package contains `residual_ideals.py`, `verifier_interfaces.py`, `check_integer_interfaces.py`, `integer_checks.json`, `RegularFilter.lean`, `formal/check_RegularFilter_axioms.lean`, `verify_lean.py` and `evidence/lean_receipt.json`. Run `python check_integer_interfaces.py` and, with Lean 4.19 on the path or `RWLC_LEAN` pointing to it, `python verify_lean.py`.

* 800 exact small composite-ring fixtures independently enumerated the whole degree-two annihilator and all monic generator possibilities. There were 222 nonregular and 578 regular cases. All nonregular cases forced a factor; 382 regular cases also had opportunistic nonunit pivots. These counts characterize this test population only.
* Twenty-four additional joint-rank-separated examples checked the scalar focusing schedule. The replay checks source recurrences, remainder combinations, the 77 and 527 minor profiles, success and saturation examples, and the nonfree and opportunistic edge cases.
* 160 small CNF results agreed with brute-force counts and witness existence. Six even grids were compiled; the induced matching was independently checked in row order and 120 shuffled orders.
* Lean 4.19 checked five declarations: finite combination transport, regular family cancellation, its transfer to a supplied source silence predicate, and the two adaptive-query results. The two first declarations use no axioms; the remaining declarations use at most the standard Lean axioms shown in the receipt. The Smith equivalence, focusing bound, full source producer, grid theorem and numerical examples are **not** claimed as Lean formalizations.

The next arithmetic problem is now quite specific: construct, from the integer alone and with a bounded source budget, probes whose *joint* vanishing multiplicities differ across hidden components often enough to justify the cost. The focusing theorem removes the need to guess the right scalar combination once such probes exist. It does not supply the separating family. The grid example explains why the analogous demand for Boolean problems needs a carefully chosen consequence: retaining every continuation can itself be the expensive part, even when finding a witness is immediate.

### Addendum: a finite scalar schedule detects every joint obstruction

The two theorems in the preceding integer section can be combined more strongly. Observing **only the ranks** of scalar mixtures is insufficient over prime powers. Retain the coefficients of each exact scalar annihilator in the same shift coordinate, and the very same finite schedule detects even the missing torsion.

**Theorem (aligned scalar acquisition).** Use the certified unit Hankel pairing of degree \(r\) over \(R=\mathbb Z/N\), with \(m\ge1\) labelled polynomial filters \(f_i\). Put
\[
T=r(m-1),\qquad F_t=\sum_{i=1}^m t^{i-1}f_i,\qquad 0\le t\le T.
\]
First test the gcds with integers \(2,\dots,\min(T,N-1)\). If \(N\le T\) and no factor appears, complete trial division has certified primality. Otherwise, for each scalar mixture acquire a regular monic generator \(g_t\) of \((\mu,F_t)\) or return the factor found by polynomial Euclid. Equivalently a certified exact principal scalar annihilator \((\nu_t)\) suffices, via \(g_t=\mu/\nu_t\). Mere fitted recurrences do not suffice.

Among the certificates of smallest generator degree, compare the coefficients in the common monomial basis. If two such coefficients differ, **the gcd of their difference with \(N\) is necessarily a proper factor**. Otherwise their common polynomial \(g\) generates \((\mu,f_1,\ldots,f_m)\), and the joint annihilator is exactly \((\mu/g)\). In particular the schedule must find a factor whenever a joint determinantal layer is proper, even if there is only one hidden prime.

**Proof.** Suppose no initial test splits \(N>T\), and all scalar acquisitions succeed. At every hidden prime \(p\mid N\) the residues \(0,\ldots,T\) are distinct. The scalar Bézout receipts specialize to monic field gcds of unchanged degree. Put \(g_p^*=\gcd(\mu,f_1,\ldots,f_m)\) over \(\mathbb F_p\), \(d_p=\deg g_p^*\). Every specialized \(g_t\) is divisible by \(g_p^*\). The irreducible-factor avoidance argument in Theorem 2 of the main chapter shows that at most \((r-d_p)(m-1)\) of the sampled residues fail to attain this exact gcd. Thus the global smallest sampled degree equals \(d_p\) for every \(p\); denote it by \(d\).

Every minimum-degree \(g_t\) reduces to \(g_p^*\) at **every** hidden prime. Consequently any difference between corresponding coefficients is divisible by all those primes. If it is nonzero modulo \(N\), its integer gcd with \(N\) is strictly between 1 and \(N\). This is the part that can detect a prime power invisible to ranks.

If there is no difference and \(d=0\), a scalar Bézout combination already yields 1. If \(d\ge1\), there are at least
\[
T+1-(r-d)(m-1)=d(m-1)+1\ \ge\ m
\]
minimum-degree samples. This sharper count is why no extra samples beyond \(r(m-1)+1\) are needed. All their pairwise node differences are units by the initial tests. The Vandermonde matrix on any \(m\) such nodes is therefore invertible over \(R\). Since the common \(g\) divides each of these scalar mixtures, it divides every original \(f_i\) by inversion. Conversely one scalar Bézout expression already places \(g\) in the full ideal. This proves equality; regular cancellation gives the claimed annihilator. ∎

**A case where the scalar summaries have to be compared.** Let \(N=25\), \(\mu=x^2\), \(h=(0,1,0,\ldots)\), \(f_1=x\), \(f_2=x+5\). The source Hankel is a permutation matrix. The joint ideal is \((x,5)\) with \(x^2\) redundant; it is not generated by a monic polynomial. For \(t=0,1,2\),
\[
F_t=(1+t)x+5t,\qquad
g_t=x+c_t,\quad (c_0,c_1,c_2)=(0,15,20)\pmod{25}.
\]
Each leading coefficient is a unit and each \(g_t\) divides \(x^2\), since \(c_t^2=0\). Each scalar interface has rank one, a regular gcd, and a principal exact annihilator. The degree profiles are identical. Comparing \(0\) with \(15\) gives \(\gcd(15,25)=5\). This example deliberately builds in a visible 5 to isolate the torsion mechanism; it is not an unknown-factor benchmark.

**What must cross the interface.** The comparison needs monic generators or their exact annihilators, with a common polynomial variable, modulus, source recurrence and filter schedule. It needs neither eigenvalues nor eigenvectors nor the entire joint matrix. If a source emits certified scalar windows rather than the polynomials, \(c_{F_t}=H^{-1}e^{(F_t)}\) recovers the reduced filter. This requires the supplied unit pairing and certified continuation contract; an arbitrary finite observation transcript has no such guarantee. The theorem bounds scalar directions, not the cost of obtaining physically inaccessible measurements. With explicit filters, folding pairwise gcds is usually cheaper.

Run `python aligned_focus.py`. The proof above is written mathematics. The independent checks in `aligned_checks.json` include the torsion example and 300 small cyclic sources: 90 regular returns, 210 factor returns, and successful splitting in each of the 15 structurally nonregular cases identified by enumerating the entire annihilator. As always, a factor can also appear from an intermediate pivot in a structurally regular case.

## SI.09 — Cubic phase counting, optimal linear fibers and constructive acquisition

### Quadratic fibers of cubic phases: finding the change of representation

#### From a verifier to one phase

Work in the algebra of Boolean functions over \(\mathbb F_2\), in squarefree algebraic normal form. Let \(X=\mathbb F_2^n,\ Y=\mathbb F_2^m\), and let \(q=(q_i):X\to Y\) be a list of quadratic or lower degree constraints. Set \(V=X\oplus Y\), \(N=n+m\), and
\[
 P(x,y)=y\cdot q(x),\qquad
 Z(P)=\sum_{z\in V}(-1)^{P(z)}.
\]
Then \(\#\{x:q(x)=0\}=2^{-m}Z(P)\). Each multiplier sums to 2 or 0. Arithmetic is integral until this exact division. A CNF maps parsimoniously to this problem: multiply the indicators that each literal is false, using a new uniquely forced bit per binary product, then require the final product to vanish. The empty product is 1. A Boolean circuit similarly uses one constrained bit per gate. Neither transformation asserts that the resulting tensor is small in the sense below.

Write \(T(u,v,w)=\Delta_u\Delta_v\Delta_wP(0)\), where \(\Delta_a f(x)=f(x+a)+f(x)\). Each cubic monomial contributes the alternating determinant of the three coordinate rows on these vectors; lower terms contribute zero. This follows by expansion: repeated variables of direction cancel, leaving the six permutations. Therefore \(T\) is alternating trilinear and the third difference is independent of the base point. On every affine coset of a linear space \(B\) the translated polynomial has degree at most two **iff** \(T(B,B,B)=0\). The coefficients on a basis are its third differences. One coset already suffices to test this. The index of interest is
\[
 \kappa(T)=\min_{B:T(B,B,B)=0}\operatorname{codim}_V B.
\]
It is invariant under invertible affine reparametrization and addition of an arbitrary quadratic phase. It is the minimum number of linear binary measurements whose fibers all admit this particular quadratic evaluation, not a minimum for arbitrary algorithms.

**The calculation on a fiber.** Choose complement representatives and restrict by evaluating at the origin, the basis, and pairs of basis vectors in the translated coordinates. This determines the whole quadratic function. If a cross term \(uv\) occurs, write the phase \(uv+uA+vB+C\) in those two bits. Here \(A,B\) are affine functions of the same remaining bits and \(C\) is quadratic. Summing the four possibilities gives
\[
 \sum_{u,v}(-1)^{uv+uA+vB+C}=2(-1)^{AB+C}.
\]
The degree stays at most two, with squares reduced to single bits. A remaining nonconstant affine phase sums to zero; a constant sums to its sign times the size of its domain. An acquired codimension \(b\) certificate costs \(2^b\operatorname{poly}(N)\) bit operations to exploit; a running total needs only \(O(N+1)\) bits. This is an exact signed contraction, not a nonnegative factorization.

#### Input directions and constraint directions are exchangeable

For the verifier phase let \(B_i(a,b)=q_i(a+b)+q_i(a)+q_i(b)+q_i(0)\). These are alternating bilinear forms. For any \(W\le X\) set \(r(W)=\dim\langle B_i|_{W\times W}\rangle\). Then
\[
 \boxed{\displaystyle \kappa(T)=\min_{W\le X}
       \{\operatorname{codim}_X W+r(W)\}.} \tag{1}
\]

**Proof.** For any isotropic \(B\le X\oplus Y\), project onto \(W\le X\), and write \(Y_0=B\cap Y\). Insert one pure multiplier \(y\in Y_0\) and two arbitrary lifts of \(a,b\in W\) in \(T\). The result is \(\sum_i y_iB_i(a,b)=0\). Thus \(\operatorname{codim}Y_0\ge r(W)\). Rank-nullity gives the lower bound. Conversely take precisely the kernel \(Y_0\) of that restriction map. Then \(W\oplus Y_0\) is isotropic: every potentially nonzero term has one multiplier leg and two input legs, and each is killed. This proves (1). In particular, an oblique optimum can always be straightened to a product optimum **for this verifier embedding**. This statement does not hold by definition for arbitrary cubic tensors.

The same proof yields a constructive decoder without summing a redundant multiplier space. Enumerate the input cosets. Perform invertible row operations on the equations so only \(r(W)\) have quadratic parts on that coset. Solve all remaining affine equations by elimination. An empty fiber contributes zero. On the resulting affine space introduce only the remaining \(r(W)\) multipliers and sum quadratics. This gives the same exponent. The reference implementation uses full phase coordinates so arbitrary invertible mixing of the input and multiplier axes is allowed.

**Exact obstruction and a way around a naive obstruction.** For a simple graph \(G\), take \(q_{ij}=x_i x_j+\text{arbitrary affine terms}\) for its edges. If \(W\) has dimension \(d\), choose \(d\) coordinate functionals restricting to a basis on \(W\); call their indices \(S\). The \(e(S)\) induced edge wedges are independent in that basis, so (1) is at least \(n-|S|+e(S)\). Removing every vertex outside \(S\) and one endpoint of each remaining edge gives a cover of that size or smaller. Conversely fixing a minimum cover kills every product. Consequently
\[
 \boxed{\kappa(T_G)=\tau(G).}
\]
This proves NP-hardness of optimizing this index, even if the *answer to satisfiability* is trivially yes (all affine terms zero). A basis with vanishing triple tests is a polynomial certificate, so threshold recognition for explicit Boolean cubics is NP-complete by the classical vertex-cover problem. No decision-time lower bound for SAT follows. Disjoint edges give direct sums of volume triples with index equal to the number of edges. In particular a uniform small-index claim for all verifier presentations is false.

In contrast the source \(q_j=x_j(x_1+\cdots+x_n)\) has optimum one for \(n\ge2\): its polar is nonzero, and a single input parity kills it. A coordinate-only restriction of the cubic must hit each of the disjoint triples \(y_{2i-1}x_{2i-1}x_{2i}\), hence requires at least \(\lfloor n/2\rfloor\) coordinates, even allowing multiplier coordinates. This is an exponential separation in the number of enumerated fibers **inside this representation class**. At \(n=24\) the implementation finds this without receiving the parity. It counts \(8,388,608\) solutions in two Gaussian sums; independently the solution set is the even parity hyperplane. The apparent diagonal products \(x_j^2\) contribute linear terms and cannot be dropped.

#### Finding the hidden slice without knowing it

Here are two deterministic algorithms for explicit polar tensors, both implemented in cubic_ports.py. All ranks, kernels and complements in this section are binary. These are derivations for the *same* subspace in all three arguments. The slice rank of a three-part tensor, with separately chosen subspaces, is a related but different invariant.

**Quick acquisition theorem.** In \(2^{O(k)}\operatorname{poly}(N)\) time one can return either a checkable proof of \(\kappa>k\), or an isotropic basis of codimension at most \(6k^2+k\). The second outcome does not assert that the optimum is at most \(k\). In particular if \(\kappa=O(\sqrt{\log N})\), acquisition and exact counting together take polynomial time, with no basis supplied. Try budgets from zero upward if unknown. The cost of counting with an actual smaller basis uses its actual codimension.

**Proof and algorithm.** Work in the current subspace \(V'\), initially \(V\), with the restricted tensor. Under the promise, \(W'=W\cap V'\) is still isotropic of relative codimension at most \(k\). Every \(a\in W'\) has a contraction \(T(a,-,-)|_{V'}\) of rank at most \(2k\): the block on \(W'\times W'\) is zero, and the remaining rows and columns are covered by \(k\) of each. Call a direction with this rank bound cheap.

Grow an independent list of cheap directions. Whenever its span has codimension greater than \(k\), take \(k+1\) independent complement vectors. Among their \(2^{k+1}-1\) nonzero combinations one must lie in \(W'\) by dimension. Test ranks and keep **any** cheap combination, without asserting membership in the unknown space. If none exists, the complement and all its contraction ranks are a lower certificate. We can also test leftover basis directions individually. If the resulting span is isotropic, return it. Otherwise three of its cheap basis vectors \(a,b,c\) have \(T(a,b,c)=1\). Record the triple and replace \(V'\) by the intersection of the radicals of their three contractions, losing at most \(6k\) dimensions.

The selected triples are internally nonsingular volume forms. All mixed entries vanish because after selection a later vector lies in all three radicals; the triple spans form a direct sum, since no nonzero linear combination of one triple belongs to this common radical. On the sum of \(j\) triples the tensor is precisely the disjoint-edge case of (1), with index \(j\). Restricting any isotropic subspace to this sum cannot increase its codimension there. Thus \(k+1\) such triples refute the promise. At most \(k\) cuts plus the final \(k\) lost directions prove the bound. The algorithm never presupposes an oracle for the hidden subspace.

**Exact threshold theorem.** One can decide \(\kappa\le k\), and construct such a space if it exists, in \(2^{O((k+1)^3)}\operatorname{poly}(N)\) time by iterative compression. The core is a radical bound which exploits the fact that all trial completions must share the same directions.

**Proof.** Process a coordinate flag, keeping an isotropic space of codimension exactly \(k\) at each dimension at least \(k\); at dimension \(k\) start with zero. Failure on a prefix refutes the full promise. After adjoining one direction there is a known isotropic \(B\) of codimension \(k+1\). Choose \(V'=B\oplus U\). Enumerate all projected subspaces \(D\le U\) of codimension \(s\le k\). If \(W\) is a solution projecting onto \(D\), it lies in \(A=B\oplus D\) with relative codimension at most \(r=k-s\); \(W\cap B\) has codimension at most \(r\) in \(B\).

For a basis \(d_i\) of \(D\), the forms \(T(d_i,-,-)\) restricted to \(B^2\) vanish on \((W\cap B)^2\): lift \(d_i\) into \(W\), using \(T(B,B,B)=0\) to remove the lift correction. Thus each has rank at most \(2r\). Their common radical \(J\) in \(B\) loses at most \(2r\dim D\) directions. For \(x\in J\cap W\), the evaluations \(T(x,B,B)\) and \(T(x,D,B)\) vanish. The remaining \(T(x,D,D)\) vanish by lifting both \(D\) arguments to \(W\); all correction terms already vanish. Consequently
\[
 J\cap W\subseteq\operatorname{rad}(T|_A),\qquad
 \dim A/\operatorname{rad}(T|_A)\le (1+2r)\dim D+r.
\]
Compute this radical directly from the source. If the bound fails discard only this candidate projection. Otherwise the quotient dimension is \(O((k+1)^2)\). Enumerate codimension \(r\) kernels on it, or use zero if the quotient is smaller. Adding the radical can never harm isotropy, so this search is complete. Any passing lift of sufficient dimension suffices, even if its actual projection differs from \(D\); trim if necessary. RREF presentations give at most \(2^{O((k+1)^2)}\) projections and \(2^{O((k+1)^3)}\) kernels per projection. This proves the claim including acquisition. No large-field genericity step was used.

**Connection to paid gates.** In a fixed-record Boolean phase model with free affine updates and quadratic phases, every Toffoli-like update can be made affine on a current affine fiber by fixing one currently affine control bit. For a cubic phase insertion, fix one of its three current affine arguments. Each paid operation costs at most one new linear condition on the surviving original input directions. Keep a nonempty branch; all subsequent wires remain affine there by induction. The accumulated phase is then quadratic. Hence a realized cubic target in this grammar needs at least \(\kappa\) paid operations. This transfers *lower certificates* between counting and synthesis. Arbitrary coherent basis changes with interference are not covered, nor does a low index synthesize an arbitrary circuit at that price. A pure quartic phase has an additional obstruction, treated in the competition chapter.

**Verification and literature.** PhaseSum.lean checks the exact multiplier filter, shared-state pair elimination, consistent-count weighting and a collision implication. The rank, vertex-cover, radical and complexity proofs above are written mathematics. check_cubic_ports.py compares 90 signed phase sums, 54 quadratic systems and 94 exact threshold tests to direct methods, checks 57 rejected slices, both obstruction types, an invertible mixing, five CNF edge cases and the 24-input family. Read the raw receipts for dimensions and witnesses. Related work: [Haramaty–Shpilka on biased cubics and quartics](https://eccc.weizmann.ac.il/report/2009/080/), [Lampert on trilinear slice rank](https://arxiv.org/abs/2404.19704), and [Karp's graph-cover reduction](https://doi.org/10.1007/978-1-4684-2001-2_9). Our premise is a common isotropic subspace, not high bias. No priority claim is made. The representation may be changed *before* acquiring its tensor: even a perfect optimizer of this fixed representation cannot rule out a cheaper proof in another one.

## SI.10 — Full two-loop SU(2) response and common interval certificates

### From independent traces to an interacting two-loop spectral certificate

#### The receiver that a single plaquette misses

Normalize the group \(SU(2)\) as the unit three-sphere, with positive kinetic eigenvalues \(m(m+2)\) for spherical degree \(m\). Work in the **full simultaneously conjugation-invariant** subspace of \(L^2(SU(2)^2)\) for probability Haar measure. Write \(x=\operatorname{tr}U,\ y=\operatorname{tr}V,\ z=\operatorname{tr}(UV^{-1})\), real fundamental traces. The operator tested here is
\[
 H_g=-\Delta_U-\Delta_V+10(4-x-y)+g(2-z).
\]
It has compact resolvent and is self-adjoint on the kinetic domain by bounded real perturbation. This is a specified two-loop Hamiltonian with a mixed Wilson trace; it is not an identification of a continuum or thermodynamic Wilson transfer operator. All gap numbers use this normalization.

**Theorem.** With eigenvalues repeated according to multiplicity, \(E_1(g)-E_0(g)>11\) for every real \(0\le g\le20\). At \(g=10\) the gap is greater than 12. The proof below reduces the infinite-dimensional claim to seven rational positive-definiteness checks, reproduced by two_loops.py.

If \(U,V\) are pure unit quaternions, the separate traces are both zero, yet \(z=2\) for identical directions and zero for orthogonal directions. Thus the separate-trace receiver fails already on multiplication by the potential applied to the constant. In general put \(x=2\cos\theta,\ y=2\cos\phi\) and \(t=\mathbf u\cdot\mathbf v\), the dot product of unit imaginary directions. Simultaneous conjugation rotates both by the same spatial rotation. A pair of directions is fixed up to this rotation by \(t\); degeneracies of coordinates have measure zero. In these variables
\[
 z=(xy+\sqrt{4-x^2}\sqrt{4-y^2}\,t)/2,\quad
 d\mu=\frac{\sqrt{4-x^2}}{2\pi}dx\,\frac{\sqrt{4-y^2}}{2\pi}dy\,\frac{dt}2 .
\]
Hence the third trace repairs the observed configuration almost everywhere. It does not diagonalize the dynamics.

#### Rational acquisition from the group action

For \(m,n\ge l\ge0\) use
\[
 R_{ml}(x)=(4-x^2)^{l/2} C_{m-l}^{l+1}(x/2),\qquad
 e_{mnl}=R_{ml}(x)R_{nl}(y)P_l(t),
\]
where \(C\) is Gegenbauer and \(P\) Legendre normalized by \(P_l(1)=1\). Their squared norms are
\[
 h_{ml}=\frac{(m+l+1)!}{(m-l)!(m+1)(l!)^2},\qquad
 G_{mnl}=h_{ml}h_{nl}/(2l+1).
\]
These follow by substitution in [Gegenbauer orthogonality, DLMF 18.3](https://dlmf.nist.gov/18.3). Legendre completeness first, then polynomial density in each weighted radial space after dividing out its positive interior radial factor, proves completeness. The spherical operator in the first angle is
\(-\partial_\theta^2-2\cot\theta\,\partial_\theta-\sin^{-2}\theta\,\Delta_{S^2}\).
The direction polynomial \(P_l(t)\) has angular eigenvalue \(l(l+1)\) for either direction. Substituting the radial factor leaves the Gegenbauer equation \((1-u^2)C''-(2l+3)u C'+(m-l)(m+l+2)C=0\). The kinetic diagonal is therefore \(T_{mn}=m(m+2)+n(n+2)\).

Here are all matrix-generation rules. They follow from the [classical recurrences](https://dlmf.nist.gov/18.9), or by comparing coefficients in \((1-2us+s^2)^{-\lambda}\):
\[
 xR_{ml}=\frac{m-l+1}{m+1}R_{m+1,l}+
          \frac{m+l+1}{m+1}R_{m-1,l},\qquad
 \sqrt{4-x^2}\,R_{ml}=\frac{l+1}{m+1}
           (R_{m+1,l+1}-R_{m-1,l+1}).
\]
Omit terms with invalid indices. For the downward change from \(l\) to \(l-1\), take the transpose of the upward rule with radial weight \(h\): the coefficient at \(j,l-1\) is the upward coefficient from \((j,l-1)\) to \((m,l)\) times \(h_{ml}/h_{j,l-1}\). Both radial expansions represent multiplication by the same square root in the indicated destination basis. Use these rules in both variables together with
\(tP_l=((l+1)P_{l+1}+lP_{l-1})/(2l+1)\).
In particular the mixed trace changes the two angular labels **together**. Treating the hidden angular channels independently would give the wrong matrix.

Retain all indices \(T_{mn}<70\), not merely the first characters in each separate trace. There are 111. At most 64 distinct outside basis vectors can be reached in one application, using the union of the allowed moves over the family. They are sufficient to compute the complete return bound; the unobserved space remains infinite. The exchange \(U\leftrightarrow V\) commutes with the family and the retained projection. The unnormalized sum/difference basis of exchanged pairs gives exact rational blocks of size 63 and 48. Both are checked. Dropping the odd sector would silently change the spectral question.

#### Why seven finite checks prove the continuum of parameters

Use the following general certificate. A self-adjoint semibounded operator \(H\) with compact resolvent splits into a finite retained space and its orthogonal complement. Let \(A\) be its retained **form** matrix, \(G\) the retained Gram matrix, and \(C\) the coefficient matrix of the outgoing tail \(QHP\) with outside Gram \(G_o\) on the finite reached support. Let \(D\) denote the tail compression. Suppose \(D\ge K I\) in physical norm. For \(E<K\), a nonzero retained vector \(v\) and \(c>0\), set \(w=Gv\). Check
\[
 L=A-EG-\frac{C^*G_oC}{K-E}+cww^*\succ0,\qquad
 R(v)=v^*Av/(v^*Gv)< E-\delta. \tag{2}
\]
Then \(E_0\le R(v)\) by the variational principle and \(E_1>E\). Indeed for retained coefficients \(u\) and any tail \(y\), the form of \(H-E+c|v\rangle\langle v|\) is bounded below by
\[
 u^*Lu+(K-E)\left\|y+\frac{Cu}{K-E}\right\|^2.
\]
Here \(Cu\) denotes the actual outside vector in the chosen basis. This is strictly positive on nonzero pairs. Two eigenvectors with energy at most \(E\) would admit a nonzero linear combination perpendicular to \(v\), contradicting positivity. Hence the gap is strictly larger than \(\delta\). The rank-one penalty is a proof device; it does not perturb the operator whose gap is claimed. Equivalently the omitted return is bounded by \(C^*G_oC/(K-E)\), from \(0<(D-E)^{-1}\le I/(K-E)\). The original response derivative has the additional positive metric contribution bounded by \(C^*G_oC/(K-E)^2\).

When \(H\) is affine in a parameter on a convex polytope, use a **common** \(v\) and \(c\) at its vertices, and interpolate \(E\) with the same convex coefficients. The full penalized forms before minimization and the trial energy are affine. Their strict inequalities persist at every interior point. It would be incorrect to interpolate eigenvalue gaps on their own: the pencil \(\operatorname{diag}(s,-s)\) has gap 2 at \(s=\pm1\) and zero at 0, with incompatible penalized directions.

For the present model every term of the potential is nonnegative when \(g\ge0\), so \(K=70\) holds including vectors arbitrarily far out the tail. The code uses \(c=10^{-9}\) and unnormalized integer coefficient lists TRIALS, reflected across the diagonal. Real floating eigensolvers supplied proposals only. The verifier recomputes each trial Rayleigh quotient as a fraction and sets \(E=\delta+(\lfloor100R\rfloor+1)/100\). The resulting endpoint data are:

| Coupling cell | Endpoint energies \(E\) | Strict floor \(\delta\) |
|---|---|---:|
| [0,4] | 27.42, 30.38 | 11 |
| [4,10] | 30.42, 33.96 | 11 |
| [10,20] | 34.02, 38.71 | 11 |
| {10} | 34.87 | 12 |

In the point test the trial energy is \(57160346859381/2499999822617\), so the certified gap in fact exceeds \(12+1464908386979/249999982261700\). The checker verifies symmetry in the physical Gram metric and exchange invariance, clears positive denominators, and computes all leading principal minors by symmetric Bareiss updates, rejecting a nonexact division or any nonpositive pivot. Sylvester's criterion on both congruence blocks proves (2). A digest of the integer minors and the exact trial values is stored; the actual certificate consists of the formulas and integer vectors, not the digests. The infinite-tail comparison and interpolation are written proofs, not Lean declarations.

#### What has to survive gluing

This changes the required comparison in a volume sequence. For Hamiltonians \(H_j\) with compact resolvent, one sufficient target is a family of linear functionals \(b_j\), real cut levels \(E_j\), unit trial states \(v_j\), and a fixed \(\eta>0\), with
\[
 H_j-E_j+c_j b_j^* b_j\succ0,\qquad
 \langle v_j,H_jv_j\rangle\le E_j-\eta .
\]
The same codimension-one argument gives gaps above \(\eta\), even if the extensive \(E_j\) diverge. Conversely with a simple vacuum and gap greater than \(\eta\), taking the exact vacuum for both ports and an intermediate threshold gives these inequalities; that converse is not an acquisition method. In lattice units use \(\eta=a_j m\) at spacing \(a_j\). For a ground-subtracted limit identified on a dense family of vacuum-orthogonal vectors, if norms and Euclidean-time pairings converge at every positive time, the estimates \(\langle f,e^{-tH}f\rangle\le e^{-mt}\|f\|^2\) pass to the limit. Continuity extends them to the closed excited space; the spectral theorem excludes spectral mass below \(m\) there. Both state identification and dense coverage are hypotheses.

Two failed extrapolations locate the cost. On a tensor product of independent gapped sites, a cutoff on **total** kinetic energy independent of volume can sit below the extensive ground energy. The denominator \(K-E\) then is not admissible even for this easy product. Also replacing an entangled penalty by independent local ground penalties can leave many low directions untested. For a product an exact repair is \(H_j-\sum_i e_i\ge\eta\sum_i(I-P_i)\ge\eta(I-\bigotimes_iP_i)\), since commuting local vacuum projectors have a common product state. Coupling forfeits this common state in general. A transport of local ground constraints must control the defect in the **difference of extensive energies** and the dimension of their joint near-kernel. This is the same shared-witness question as the discrete problem, now with a norm and an energy scale. No comparison from this two-loop result to the four-dimensional Wilson family is assumed.

## SI.11 — Stochastic Collatz: strict records, sharp gate and shallow hazards

### Stochastic Collatz: eliminating all ties at a record, and the sharp cost of a frozen ray

**Scope.** This concerns [Althöfer's fair stochastic Prize 0](https://althofer.de/collatz-prizes.html), not deterministic Collatz or alternating adversarial play. The sponsor's page, dated 26 November 2026, states the conjecture. The argument below starts from the actual integer branches. It continues the saved *Stochastic Collatz: exact representations and the remaining proof boundary*, version 9, especially §§11, 44–45, 50, 54–57 and Appendix BP. It proves a reduction and a sharp local estimate, not the universal divergence still required.

**What changes.** Replace physical time by *strict records*. At record \(n\), every possible return to \(n\) and every excursion below \(n\) can be eliminated by a finite rational computation. The resulting chain only moves up or dies. There is no infinite-interior resolvent assumption. Each absorption hazard factors into a universal probability of getting past an initial arithmetic gate and a lower-box response retaining the actual integer. The gate has a sharp, exponentially small cost times a power of depth. This lets us delete a whole unbounded class of record continuations while preserving precisely the all-source question. A second family shows why the remaining response cannot be discarded.

#### 1. Exact finite elimination at a moving boundary

For an odd integer \(n>1\), let \(\epsilon(n)=\pm1\) represent it modulo four, and write

\[
 u(n)=(3n-\epsilon(n))/2,\qquad h(n)=\operatorname{odd}(3n+\epsilon(n)).
\]

The fair signs select each with probability \(1/2\). Here \(h(n)<n<u(n)\), and \(u\) is strictly increasing:
\(u(4v+1)=6v+1,\ u(4v+3)=6v+5\).
Thus every strict ascent from the box of odds up to \(n\) has a unique possible last predecessor: the exit is a ternary unit and
\(u^{-1}(6v+1)=4v+1,\ u^{-1}(6v+5)=4v+3\).
This does not make the entire word unique.

Let \(F_b(x,\cdot)\) be the first-hit distribution on \(\{1\}\cup\{m>b\}\) from \(x\le b\); \(F_b(1)=\delta_1\). Write \(D_b(x)\) for its expected duration. This is a finite computation: successive high choices strictly decrease the integer until 1, so every block of \(b\) steps has conditional probability at least \(2^{-b}\) to terminate if still inside. In particular the finite killed matrix is transient and the exit and time equations have unique solutions.

At record \(n\) put \(H_n=F_n(n,\cdot)\), \(q(n)=H_n(1)\), \(G=F_{n-2}(h(n),\cdot)\), \(r=G(n)\). The backward response of the lower box gives

\[
\boxed{H_n(y)=\frac{\mathbf 1_{y=u(n)}+G(y)}{2-r}
\quad(y=1\ \text{or}\ y>n),\qquad
D_n(n)=\frac{2+D_{n-2}(h(n))}{2-r}.}
\tag{1}
\]

Indeed the up choice exits immediately; the down choice executes \(G\); an exact tie at \(n\) restarts the same row. The loop weight is \(r/2\), not \(r\), so the pivot \(2-r\ge1\) never becomes small. The elapsed time includes that first choice even when the high child is already 1. For \(x<n\), remove port \(n\) of \(F_{n-2}(x)\) and replace it by its mass times \(H_n\); add that mass times \(D_n(n)\) to the old expected duration. This is the Schur elimination of a single port, including arbitrary tie multiplicities. In a generating function the loop denominator is \(2-sG_s(n)\), with \(G_s\) weighting the lower-box duration by \(s^\tau\); differentiating the full response at 1 gives the time formula. Probability alone need not preserve time.

Since the lower box cannot exit to \(u(n)\),
\[
 H_n(u(n))=1/(2-r)\ge1/2,\qquad 0<q(n)\le1/2.
\]
For example at 17 the high child is 13. Its lower-box exits are \(1,17,19\) with masses \(5/12,1/12,1/2\). The tie gives
\(H_{17}=(5\delta_1+6\delta_{19}+12\delta_{25})/23\), \(D_{17}(17)=50/23\). The \(5/23\) is absorption before exceeding 17, not eventual absorption. At 31 the exact row is
\((7\delta_1+13\delta_{35}+4\delta_{37}+2\delta_{43}+26\delta_{47})/52\).

**Acquisition cost.** Up through an odd cap \(B\) the dense sequential update takes \(O(B^3)\) rational operations and \(O(B^2)\) rational storage. This is not polynomial in the bit length of \(B\). The finite linear systems after multiplication by two have integral rows of bounded norm, hence \(O(B+\log B)\)-bit numerator/denominator bounds for individual reduced solutions by Cramer's rule and Hadamard (the time right-hand side costs at most another \(O(\log B)\) bits).

#### 2. Exact infinite receiver and a summable error rule

Normalize the nondeath exits of (1):
\[
 K(n,m)=H_n(m)/(1-q(n)),\qquad m>n.
\]
Let \(R_j\) follow \(K\), \(R_0=n\). This law is conditional on a successful *single* ascent, not conditional on infinite escape. The original escape probability \(e(n)\) obeys
\[
 e(n)=E_n^K\prod_{j\ge0}(1-q(R_j)).
\tag{2}
\]
For a finite number of records this is the chain rule and the strong Markov property. An infinite path cannot stay forever below a fixed cap without hitting 1, by the finite-box bound. Taking the decreasing limit proves (2). Since \(q\le1/2\), the infinite product is positive exactly when \(\sum_j q(R_j)<\infty\). Thus Prize 0 is equivalent to almost-sure divergence under \(K\) from every source. Divergence in expectation alone would not suffice.

**Uniform occupation bound.** In a dyadic shell \(2^j\le R<2^{j+1}\) the expected number of record visits is at most **six**, uniformly in how the shell was entered. At each visit the maximal exit occurs with probability at least \(1/2\), and \(u(n)\ge(4/3)n\) for \(n\ge3\). Three such successes, even with other increasing jumps between them, leave the shell since \((4/3)^3>2\). The expected number of successes in the shell is at least half its expected occupation by conditional expectation, and at most three pathwise. This proof works for \(K\) and for the killed record chain \(H\); no independence of successive jumps is needed.

Consequently any collection of nonnegative row charges \(b(n)\) with shell suprema \(b_j\) has
\[
 E_n^K\sum_i b(R_i)\le 6\sum_{j\ge\lfloor\log_2 n\rfloor}b_j.
\tag{3}
\]
More generally the same bound applies to the probability of a discrepancy when each actual killed record row is modified by at most \(b(n)\) in total variation: couple until the first mismatch and sum its conditional probabilities over the original killed occupation. This is a stability bound without a uniform one-step contraction.

#### 3. A universal gate with retained physical endpoints

Write \(n=\epsilon+2^k v\), \(k=\kappa(n)\ge2\), \(v>0\) odd, and \(L=k-2\). Until the remaining old-center depth drops to 2 or 1, the two centered multipliers are \(3/2\) and \(3/4\) with fair independent labels. Given nominal exponent increments \(J_i\in\{1,2\}\), let \(A_t=\sum_{i\le t}J_i\) and
\[
 \tau_L=\inf\{t:A_t\ge L\},\quad X_t=t\log_2 3-A_t,\quad
 T=\inf\{t\ge1:X_t>0\}.
\]
At \(L=0\) take \(\tau_0=0\). Through the step at \(\tau_L\) inclusive,
\[
 N_t=\epsilon+3^t 2^{k-A_t}v,\quad
 N_t>n\ \Longleftrightarrow\ 3^t>2^{A_t}.
\tag{4}
\]
Before each such step the old depth is at least three, so the two exact valuations are 1 and 2. The last exponent sum is \(L\) or \(L+1\), leaving depth 2 or 1; the latter may change center. No step after the cut is governed by (4) without reacquiring its canonical data. None of these endpoints is 1. Positive-time equality in (4) is impossible by coprimality; later ties are covered by (1).

Put \(d_k=\Pr(T>\tau_L)\), including \(d_2=1\). Let \(U_n\) be the actual distribution at \(T\) on \(T\le\tau_L\), and \(V_n\) the actual distribution at \(\tau_L\) on \(T>\tau_L\). They have masses \(1-d_k,d_k\). Counting paths at each live pair \((t,A_t)\) and pushing the multiplicity along both arrows computes the gate in \(O(k^2)\) integer updates. First test strict ascent, **then** test depletion, including both overshoots. Each endpoint retains the actual \(v,\epsilon,t,A_t\); there is no resampling modulo three.

\[
\boxed{
 H_n=U_n+\sum_{x\le n}V_n(x) F_n(x,\cdot),\qquad
 q(n)=d_k\,a(n),\quad
 a(n)=\sum_x\frac{V_n(x)}{d_k}\,F_n(x,1).
}
\tag{5}
\]
These follow by stopping at the first of the two events. At \(k=2\), (5) is the identity, not a new recursion. At 31, \(U_{31}=\delta_{47}/2+\delta_{35}/4\) and \(V_{31}=\delta_{17}/4\). The response is \(F_{31}(17,1)=7/13\), giving \(q(31)=7/52\). The lower-box response depends on the old record **31**, not just on the new state 17: replacing it by \(q(17)=5/23\) would undercount.

#### 4. Sharp local gate theorem

Let
\[
 d=\log_2 3,\quad \beta=d-1,\quad
 I=\beta\log(2\beta)+(1-\beta)\log(2(1-\beta)),\quad \lambda=I/d.
\]
Unsubscripted logs are natural. Then \(I>0\), \(\lambda\simeq0.00915324\), and as \(k\to\infty\)
\[
 \boxed{d_k\asymp k^{-3/2}\exp[-\lambda(k-2)].}
 \tag{6}
\]
The constants are absolute. The matching lower bound concerns the full gate mass, **not** its absorption part.

**Centering.** Give the high label \(J=2\) probability \(\beta\), independently, only for this calculation. If \(h\) is the number of high labels then \(X_t=\beta t-h\) is centered and has variance \(t\beta(1-\beta)\). The fair-to-centered likelihood on this exact word is
\[
 \exp[-It+\alpha X_t]
 =\exp[-\lambda A_t+(\alpha-\lambda)X_t],
 \qquad \alpha=\log(\beta/(1-\beta)).
\]
Here \(\alpha-\lambda>0\): \(I=\beta\alpha+\log(2(1-\beta))<\beta\alpha\). The two laws count the same paths.

**Elementary upper ballot estimate.** Under the centered law, for an attainable endpoint \(X_t=-a\), \(a\ge0\),
\[
 \Pr_\beta(\max_{i\le t} X_i\le0,\ X_t=-a)
 \le C(1+a)t^{-3/2}.
\tag{7}
\]
Here are the details. For a centered walk \(S\) with increments bounded by 1 and fixed positive variance \(\sigma^2\), the probability of staying at or below \(a\ge0\) through \(m\) steps is at most \(C(a+1)/\sqrt m\). Stop at the first \(S>a\) or \(S<-u\), capped at \(m\), with \(u=\sqrt m\). The stopped value lies in \([-u-1,a+1]\) and has mean zero, so the lower-exit probability is at most \((a+1)/(u+a+1)\). The nonnegative product \((a+1-S)(S+u+1)\) bounds the stopped second moment by \((a+1)(u+1)\); the martingale \(S_i^2-i\sigma^2\) bounds the probability of no exit through \(m\) by \((a+1)(u+1)/(m\sigma^2)\). Summing proves the estimate, also for negated increments.

Split the \(t\) increments into three independent blocks of lengths within one of \(t/3\). The first block stays at or below 0. The last block read backwards with signs reversed has partial sums \(X_{t-i}-X_t\le a\). These cost at most \(C/\sqrt t\) and \(C(1+a)/\sqrt t\). Conditional on both blocks, the middle block must realize one specified sum, with binomial mass at most \(C/\sqrt t\) by Stirling's formula at its mode. Small \(t\) are absorbed into the constant. This proves (7).

For each \(A\in\{L,L+1\}\), only \(A/2\le t\le A/d\) can contribute. We may drop the first-depletion restriction for this upper bound. Write \(a=A-dt\ge0\). The likelihood and (7) give a sum bounded by
\[
 C L^{-3/2} e^{-\lambda L}
 \sum_{A=L,L+1}\sum_{t\le A/d}(1+A-dt)e^{-(\alpha-\lambda)(A-dt)}.
\]
The inner sums are uniformly bounded geometric tails with spacing \(d\). This proves the upper bound.

**Matching lower bound.** For \(t=\lfloor L/d\rfloor\) and \(h=L-t\) the endpoint has \(A_t=L\), \(X_t\in(-d,0]\), and \(h=\beta t+O(1)\). For all sufficiently large \(L\), \(0\le h\le t\). Since \(A_i\) strictly increases, first depletion is exactly at \(t\). The centered binomial probability of this \(h\) is at least \(c/\sqrt t\) by Stirling. Conditional on \(h\), the labels are exchangeable. Every such word admits a cyclic shift whose partial sums are all nonpositive: start just after a maximum of the cumulative path over indices \(0,\ldots,t-1\); the wrapped segment also works because the total is nonpositive. A uniform cyclic rotation therefore succeeds with probability at least \(1/t\), even for periodic words. The likelihood on this event is at least \(c'e^{-\lambda L}\). This proves (6).

#### 5. Which records can be discarded?

Set \(j(n)=\lfloor\log_2 n\rfloor\). For \(j\ge3\), call a record **deep** if
\[
 k\ge k_*(j)=\max(3,\lceil\lambda^{-1}\log j\rceil),
 \qquad \lambda^{-1}\simeq109.2509 .
\]
Treat the first shells as shallow. For a purely integer implementation one can instead use \(k\ge 3+76\lceil\log_2 j\rceil\), since \((\log 2)/\lambda<76\). Both cutoffs work. From (6),
\[
 \sup_{j(n)=j,\ n\ \mathrm{deep}}d_{\kappa(n)}
 \le C/[j(\log j)^{3/2}].
\tag{8}
\]
Equations (3) and (8) imply almost surely finite deep gate expenditure under \(K\), hence finite total deep absorption hazard. Combining (2) and (5) proves the exact criterion
\[
\boxed{\quad
\mathrm{Prize\ 0}\quad\Longleftrightarrow\quad
\forall n>1\ \mathrm{odd},\quad
 \sum_{i:R_i\ \mathrm{shallow}} d_{\kappa(R_i)} a(R_i)
 =\infty\quad K_n\text{-almost surely}.
\quad}
\tag{9}
\]

**A change of dynamics that preserves the all-source answer.** On a deep record use \(U_n\) alone and send all omitted mass \(d_k\) to death. On a shallow record retain the full exact row (1). Call the new escape probability \(e^-(n)\). No approximation is fed back into the computation of an exact shallow row. Coupling, or monotonicity of the finite products and (3), gives
\[
 0\le e(n)-e^-(n)\le
 6\sum_{j\ge j(n)}\sup_{j(x)=j,\ x\ \mathrm{deep}}d_{\kappa(x)}
 =O((\log j(n))^{-1/2}).
\tag{10}
\]
If the original has positive escape at one source then \(\sup_{n\ge B}e(n)=1\) for every \(B\): otherwise conditioning at the \(r\)-th record above \(B\) gives \(e(n)\le c\,\Pr_n(\text{reach that record})\) for some \(c<1\), and letting \(r\) tend to infinity yields a contradiction. Thus (10) preserves universal extinction in both directions. It does not claim equality of individual escape probabilities. The pruned chain has the same maximal-port lower bound and its deep hazard is now exactly \(d_k\), still summable. Hence (9) may equivalently use the normalized law of the pruned rows **for the all-source statement**.

**Sharpness of this particular shell estimate.** Replace the real cutoff by
\(\lambda^{-1}(\log j-b\log\log j)\), rounded up and clamped at 3. The envelope is then of order \(1/[j(\log j)^{3/2-b}]\), summable precisely for \(b<1/2\). The matching lower order is attained in every sufficiently large shell: for the threshold integer \(k\ll j\) take \(n=2^j+c2^k+1\), \(c=1\) or 3, choosing a ternary unit (at least one works). Its depth is exactly \(k\). This is a sharp cutoff for the *worst-row omitted gate budget*. It is not a lower bound on actual escape, actual absorption hazards or the frequency with which the normalized chain chooses extremal rows.

#### 6. The moving ceiling matters even at a shallow source

For each integer \(r\ge1\) put
\[
 m=2^{6r}+1,\qquad n=(8m-1)/3.
\]
Then \(n\equiv2\bmod3,\ n\equiv5\bmod8,\ \kappa(n)=2\), and \(3n+1=8m\). The high branch enters \(m\) with depth \(6r\), whereas the low branch immediately exceeds \(n\). Hence \(q(n)=F_n(m,1)/2\). For \(s=3r-1\) all centered paths from \(m\) follow (4) through \(s\), since \(2s\le6r-2\). To be absorbed before exceeding \(n\), the path must be at or below \(n\) at time \(s\). The fair reciprocal half moment gives
\[
 \rho=\tfrac12\big(\sqrt{2/3}+\sqrt{4/3}\big)<1,\qquad
 q(n)\le\tfrac12\sqrt{(n-1)/(m-1)}\,\rho^{3r-1}
 \le \tfrac{\sqrt3}{2}\rho^{3r-1}.
\tag{11}
\]
Thus even among unbounded ternary units at **fixed depth two, fixed high exponent three**, no uniform positive hazard, or even inverse-polylogarithmic lower bound, is possible. Here \(d_2=1\) and the exponentially small factor is the *attained continuation* \(a(n)\). The example is a counterexample to a proof strategy, not to Prize 0.

**A further safe interior elimination.** Entering the old record box at any \(1<x\le n\), put \(\epsilon=\epsilon(x)\), \(k=\kappa(x)\). For \(1\le s\le\lfloor(k-1)/2\rfloor\), every path follows (4) from \(x\) through \(s\): before the last step the cumulative exponent is at most \(2(s-1)\le k-3\). A failure to exceed the old ceiling by \(s\) has probability at most
\[
 \sqrt{\frac{n-\epsilon}{x-\epsilon}}\,\rho^s,\qquad
 \rho^2=\frac12+\frac{\sqrt2}{3}<\frac{35}{36}.
\tag{12}
\]
This uses the unrestricted \(s\)-step frozen moment, dominating the event of no earlier crossing. At the **first** interior state satisfying
\[
 j(n)^4(n-\epsilon)35^s\ \le\ (x-\epsilon)36^s
\]
one may therefore use the exact frozen first crossing above the old ceiling for \(s\) steps, sending whatever remains to death. The row discrepancy is at most \(j(n)^{-2}\), because the entrance prefixes are disjoint. Use this rule once per shallow-record computation, with the original ceiling held fixed, not once per visit in a substituted chain. Equations (3), (9)–(10) continue to give all-source equivalence with an additional error at most \(6\sum_{j\ge j(n)} j^{-2}\). The family (11) eventually passes this second test even though it never passes the first. The rule is exact about the retained integer ports; a crossing is tested against \(n\), not against \(x\). The reduced shallow hazards in the modified chain are the true shallow hazards plus at most \(j^{-2}\), so the additional hazard is summable under its own normalized law as well.

**Large exact instance.** Take \(r=512\) in (11). The old record has 3,074 bits and depth two. Its high child has depth 3,072. The integer rule accepts \(s=1,535\). Counting all fair prefixes by their attained \((t,A_t)\), the high branch produces 897 different exit integers and the first low branch contributes one more. The exact omitted fair mass, including the probability \(1/2\) of taking the high branch, is strictly below \(1/3{,}668{,}346{,}092{,}914\) (about \(2.7261\times10^{-13}\)); the full fraction is in the check output. Thus the **entire first-record response**, with all individual exit labels, is certified to that total-variation error without solving a box with roughly \(2^{3073}\) states. In particular the absorption probability before this first record ascent is at most that small. It gives no comparable upper bound on eventual absorption.

#### 7. What remains open, and how to reproduce the finite witnesses

The unpaid quantity is now a series of **finite rational** lower-box responses evaluated along a strictly increasing chain. To settle the positive direction one must prove almost-sure divergence in (9), or an equivalent estimate for the pruned chain. A refutation requires positive probability of finite expenditure, not just a supported infinite word. The shell argument pays the specified deep portion without proving that enough hazards remain. No polynomial-bit acquisition theorem for general shallow rows has been obtained.

This is the moving-boundary analogue of the repository's [interface contracts](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/math/INTERFACES.md) and [contextual observations](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/formal/SpectralCertificates/ContextualObservation.lean). The actual receiver is the whole exit distribution at the current ceiling. Discarding the exit label or resetting the ceiling breaks composition, as (5) demonstrates at 31. Relative to the earlier fixed-set Markov return calculation, every eliminated interior is now finite; the only possible infinite loss is escape through infinitely many strictly increasing records. The checked finite-threshold criterion in the saved checkpoint asks for a source-dependent time cutoff. Here the alternative computation sums all times inside a source-dependent finite box first.

From applications/sufficient_interfaces:

    python3 record_gate.py
    lean formal/RecordGate.lean

The Python program checks every original-sign Bellman row and expected-duration equation in every odd box through 127 (2,016 source/box pairs), all 63 gate dominations there, 90 direct sign-word comparisons, and 80 members of (11). Exact outputs are in **record_gate_checks.json**. The two asymptotic inequalities and the probability-limit arguments are written proofs. The separate Lean 4.19 module checks ten elementary integer lemmas and has an axiom audit (**evidence/lean_receipt.json**): branch factorizations, the centered path product and ascent test, the return pivot and normalization, and the entire unbounded shallow/deep family. The inductive centered-path representation requires its step relation; the analytic results are not claimed as Lean theorems. The compiled dependency audit uses only the standard axioms.

## SI.12 — Santa price obstructions and a two-gate quantum classification

### Priced receivers: when a lower bound has no shared realization

#### Two completed results

**Arithmetic programs.** Preserve the register capacity and project only the historical target credits. Acquire the earliest joint hit times for small target subsets and impose them on one shared order of first appearances. This gives a consistent lower bound \(H_k\). If no path of zero residual cost can finish the puzzle, the integer lower bound increases by one. On the repository's scored_0883 fixture, the one-target calculation gives five instructions, the two-target calculation gives six, and a closed set of eight states rules out six. A legal seven-step program attains the stronger bound.

**Quantum compilation.** In a precise affine/Clifford sign grammar with controlled products, fixed-record measurement cleanup, and clean ancillary wires, a quartic Boolean sign phase is achievable in two paid gates exactly when it has the form

\[
\boxed{P=ABCD+AB\,L+CD\,M+Q_2}
\]

with independent linear forms \(A,B,C,D\), linear forms \(L,M\), and a polynomial \(Q_2\) of degree at most two. A four-dimensional exterior test decides membership and returns a physical synthesis witness when it succeeds. On the pinned public 44-qubit inverse-square-root KMX, the standard degree lower bound is sharp on 47 of 48 admitted clean-entry local blocks. The last block has degree four, but a relation between its cubic and quartic coefficients rules out every two-paid-gate realization in this grammar. Its actual three-gate implementation is optimal for that interface. The preceding 47 are also optimal individually.

The two mechanisms meet at a common mathematical question: **does one realizable action history attain all of the inequalities that would have to be equalities at the proposed price?** A target cost table may admit a schedule without admitting a register trace. A leading phase tensor may have the right rank while the lower phase tensor cannot be made by the same paid factors. These are constructive obstructions: they either force extra cost or provide a concrete lower-cost representation.

#### Source contract

The competition source is pinned to commit [25f1e77](https://github.com/AcidicSwords/structural-mathematics/tree/25f1e77b3a1ba2b40e1db8184029dc70ef9dcba4), the inspected competition/quantum head. The executable reads Git objects at this commit, without changing the repository. The earlier SI.05–06 continuation on research/sufficient-interface-connective supplies the comparison with quartic Gaussian defects, arithmetic slack, and shared witnesses.

- Santa: competitions/santa-2026/README.md, CUT_INTERFACES.md, certificates/register_bfs.py, certificates/receiver_cuts.py, certificates/exact_santa.json, and certificates/replay_portfolios.py. The current branch already has a register-set BFS, target-closed cuts, shared-recipe acquisition and protected-write scheduling. The new result here is the target-subset price hierarchy and its tight-reachability certificate, not a priority claim for resident-set search.
- Quantum: competitions/google-verifiable-quantum-circuit-compilation, in particular dqi_research/MAJORITY_CHART.md, inverse_research/ROOT_CLOSURE.md, contextual_compilation/invsqrt/macro_certificates.py, contextual_compilation/math_bridge/CORE_AUDIT.md, and the raw KMX and certificate paths recorded in the companion receipt. The current branch already proves a degree bound for its DQI sign fragment and has affine cubic synthesis. Here that argument is used on a different source, extended to free Clifford quarter-turns in the exact-sign setting, and strengthened by a complete quartic/two-product criterion.
- Price binding: the Santa replay wrapper loads and hashes the organizer notebook and puzzle CSV; the quantum workflow stages candidates separately from full native pricing. Neither set of external organizer inputs was present for these tests. Historical local portfolio receipts concern their own bound bytes. The calculations below are local mathematical certificates and independent reference replays, not an official performance improvement or a replay of a new portfolio.

#### 1. The common residual theorem

Let a directed system have admissible edges \(s\xrightarrow{c}t\) of cost \(c\in\mathbb N\), and let \(h\) be a nonnegative integer lower potential with \(h(g)=0\) at goals. Assume the local consistency inequality \(h(s)\le c+h(t)\). Define the residual

\[
\rho(s,t;c)=c+h(t)-h(s)\ge 0.
\]

For every finite execution \(\gamma:s\leadsto g\),

\[
\boxed{\operatorname{cost}(\gamma)=h(s)+\sum_{e\in\gamma}\rho(e).}
\tag{R1}
\]

The identity follows by cancellation of successive potentials. It is an exact change of edge prices. In particular, equality at the lower bound is equivalent to every traversed edge being tight. If \(C\) contains the start, contains no goal, and is closed under every tight outgoing edge from its members, then the price is at least \(h(s)+1\). The proof is induction along a hypothetical all-tight path. For a larger integer correction, keep a remaining residual budget in the state and subtract \(\rho\) at each step; the same closed-set proof excludes that budget.

There is a complementary lifting theorem. Suppose \(a\mathrel R s\) relates physical and abstract states and every abstract step from a related pair lifts to some same-price physical step ending at a related pair. Choosing successive concrete steps inductively lifts every finite abstract path at its exact price. If related endpoints transfer success, an abstract witness becomes an actual one. Lower bounds transferring in the opposite direction require that concrete paths be represented or dominated as well.

These statements are the path version of SI.06's positive-slack certificate. They are classical potential and simulation algebra. The contribution here is the source-dependent construction of the potentials and shared attainability tests. The accompanying Std-only Lean file proves six generic declarations: cost_lower, path_residual, equality_forces_tight, closed_transfer, no_tight_increment, and acquisition_lift. The checker printed only propext and Quot.sound as dependencies where axioms were used. The arithmetic parser, the new hierarchy, and the quantum normal form below are written proofs with executable checks, not additional claims of Lean verification.

#### 2. Santa: use the state that can actually pay for a future

##### 2.1 Physical semantics and the availability simulation

For capacity \(R\), positive integer limit \(L\), and target set \(T\), a physical state is a partially defined \(R\)-register tuple \(r\) together with historical credit \(C\subseteq T\). Initially all targets among the starting values are credited. Read both source registers before overwriting the destination, permit equal indices, and require a positive result at most \(L\). Subtraction must be positive and division exact. A write of \(z\) replaces the destination and updates \(C\leftarrow C\cup(T\cap\{z\})\). Each instruction costs one, even if it has no useful effect. The default checked interface uses 48 registers and also enforces the documented instruction and compact JSON byte limits.

The abstract state is \((V,C)\), with \(V\) the available distinct values. After choosing operands in \(V\) and producing \(z\), retain \(V\cup\{z\}\) when it fits. Otherwise evict one old member of \(V\). Self-loops may be removed in a shortest-path computation.

**Exact price statement.** The shortest attainable program length agrees in the abstract and physical systems. This is a dominance argument; projecting a particular register-index word is not a literal bisimulation.

**Proof.** Given a physical execution, maintain an abstract set containing every actually resident value and the same historical credit. Each physical arithmetic result is available abstractly. If the abstract union overflows by one, the new physical resident set has size at most \(R\) and contains the written result. Some other old member is absent from the new physical set and may be evicted. Thus all concrete steps project to abstract steps of the same price, with optional deletion of self-loops.

Conversely, maintain every retained abstract value in at least one physical register. To lift a write of \(z\) to new retained set \(V'\), reserve one register per member of \(V'\setminus\{z\}\). At most \(R-1\) are reserved. Select any unreserved destination and physical representatives of the two operands. Even a source can be overwritten because both reads happen first. All of \(V'\) and the same credit are now represented. This completes the opposite induction and gives an explicit program. Duplicate initial values and currently undefined slots require no special relaxation. ∎

Example of the limitation: \((2,3)\) and \((3,2)\) give the same available values but the fixed instruction subtracting register 1 from register 0 fails on the first and succeeds on the second. The lift is allowed to choose the actual register indices. A frozen suffix observing a particular register needs its own live-in contract.

##### 2.2 Joint release times and the price hierarchy

At state \(s=(V,C)\) write \(U=T\setminus C\) for the targets still unseen, \(m=|U|\). For \(A\subseteq U\), let \(d_s(A)\) be the least number of steps to hit every member of \(A\) from this state, ignoring other target credits but retaining **all** legal arithmetic and the register limit. Let \(d_s(\varnothing)=0\), and use infinity for impossibility.

This is a lawful projection: a forgotten target may still be used as an operand after it is computed, and production of another target still costs one. Only the success criterion and historical bookkeeping are reduced. For fixed \(k\ge1\), define

\[
b_{s,k}(A)=\max_{\substack{B\subseteq A\\ |B|\le k}} d_s(B).
\]

If an order \(\pi\) of first hits has prefixes \(A_j=\{\pi_1,\ldots,\pi_j\}\), the \(j\)-th first hit cannot occur before \(b_{s,k}(A_j)\). The remaining \(m-j\) new credits require separate writes. Consequently

\[
\boxed{H_k(s)=\min_\pi\max_{0\le j\le m}
     \bigl(b_{s,k}(A_j)+m-j\bigr)}
\tag{R2}
\]

is a lower bound. It includes the elementary unseen-target bound at \(j=0\). It is monotone in \(k\); at \(k=m\) it is exact because the last term includes the actual full distance. It never assumes that cheapest plans for different subsets can be glued.

There is no need to enumerate all orders. With \(D(\varnothing)=0\), compute

\[
D(A)=\max\left\{b_{s,k}(A),\
 1+\min_{t\in A}D(A\setminus\{t\})\right\}.
\tag{R3}
\]

The last credited target determines the predecessor; the remaining one-step spacing and the release of \(A\) are the two necessary inequalities. Their maximum is attained in the relaxed timestamp system by waiting if necessary. Induction gives \(D(U)=H_k(s)\). This takes \(O(m2^m)\) table operations after acquiring the subset distances and performing subset-maximum propagation. Acquiring up to \(\sum_{j=1}^k\binom mj\) projected distances can dominate this cost.

For \(k=1\), let \(d_1\le\cdots\le d_m\) be the sorted individual hitting distances. The optimal relaxed order is nondecreasing in release: each prefix of size \(j\) has largest release at least \(d_j\), and the sorted order attains all these minima at once. Thus \(H_1=\max_j(d_j+m-j)\) for nonempty \(U\). An even cheaper version replaces \(d_j\) by parallel arithmetic depth, obtained by repeatedly adjoining all possible one-round outputs without storage loss. This is a relaxation because each physical write fits in a parallel round. It can still be expensive at very large value limits.

##### 2.3 Why the hierarchy is consistent

**Theorem.** For every legal unit write \(s\to t\), \(H_k(s)\le 1+H_k(t)\), in the extended order allowing impossibility.

**Proof.** If no new target is credited, prefixing that write to any projected plan gives \(d_s(B)\le1+d_t(B)\). Use the minimizing order at \(t\) also at \(s\) in (R2). If target \(u\) is newly credited, prefix \(u\) to the minimizing order at \(t\). For each old prefix \(A_j\), every \(B\subseteq A_j\cup\{u\}\) of size at most \(k\) satisfies \(d_s(B)\le1+d_t(B\setminus\{u\})\). The new prefix size and number of outstanding targets increase by one together, so the spacing term does not change. The empty-prefix bound is \(m\le1+H_k(t)\). Taking maxima and then the infimum proves the claim. ∎

Equation (R1) now supplies a second, adaptive test. It is enough to visit states reached by tight edges if the question is whether the candidate price itself is attainable. The reference routine also evaluates each boundary successor's potential; excluding unvisited edges without pricing or proving their positive slack would be unsound.

##### 2.4 Source-derived results

The two scored puzzles below are explicitly listed in the branch's CUT_INTERFACES.md. The checker reads that source at the pinned commit, independently replays the archived programs from exact_santa.json and generates fresh register programs from its own search. The other rows are constructed counterexamples.

| Instance | \(H_1,H_2,\ldots,H_m\) | Actual minimum | What the prices resolve |
|---|---|---:|---|
| scored_0676: start 11, targets 3,4,6,7, limit 14 | 6, 6, 6, 6 | 6 | Individual earliest-hit times already force six writes. |
| scored_0883: start 10, targets 6,9,11,13, limit 13 | 5, 6, 6, 7 | 7 | Pair acquisition followed by a tight-path obstruction suffices without using the all-target distance as the lower bound. |
| Start 2, targets 5,6,7, limit 9 | 4, 5, 5 | 5 | The pair prices add a full unit beyond independent release times. |
| Start 1, targets 6,7,11, limit 12, two registers | 5, 5, 7 | 7 | Every local pair price is compatible with five timestamps; two registers cannot realize one common five-step execution. |
| Same inputs, 48 registers | 5, 5, 5 | 5 | The earlier gap is a storage cost. |

For scored_0883 the individual distances for targets \(6,9,11,13\) are \(4,2,2,4\). The six pair distances in lexicographic order are \(5,5,5,3,5,4\). Equation (R3) yields six. The complete zero-slack exploration reaches eight states and examines 34 outgoing transitions, nine of them tight. No reached state is a goal. The integrality increment gives seven. One concrete program is

\[
1=10/10,\quad 2=1+1,\quad 3=1+2,\quad
11=1+10,\quad 6=2\cdot3,\quad 13=2+11,\quad9=3^2.
\]

This is a different certificate of the previously known optimum. The small visible frontier is not an automatic speedup: the pair calculation priced 30 states and its projected probes admitted 4,616 states in total, whereas the direct availability BFS admitted 809. The current gain is the localization of the obstruction and the ability to price a family of partial receivers. Reusing acquired prices across common subproblems is the next computational question.

The shared-order example also gives an inexpensive hand proof. From 2 with targets \(5,6,7\) and limit 9, no target is an immediate hit; after one auxiliary write the only possible new stored values are 1 and 4, one at a time. To hit two targets by the third write requires choosing 4, then 6; the available values 2,4,6 cannot then produce 5 or 7. At least four writes are needed for any two first hits, and one more for the third. The witness \(4,1,5,6,7\) attains five.

#### 3. Quantum: determining the exact price of a quartic sign phase

##### 3.1 The grammar and the quantifiers

Consider an active local block on independent input bits \(x\in\mathbb F_2^n\) and explicitly initialized clean ancillary wires. The required quantum output restores the input and the prescribed ancillary values, with sign \((-1)^{P(x)}\) on every internal measurement tape. Classical products are allowed only on the supplied fixed guard and input-independent measurement bits; no extra oracle exposing functions of \(x\) is admitted. Private classical outputs may be forgotten only when the surrounding contract permits it. All-record sign and restoration imply the same coherent action on the input span by linearity of the corresponding measurement branches. The claim does not require silently relaxing the verifier to equality of classical truth tables.

Free operations are affine reversible wire changes, NEG, Z, CZ, and optional diagonal Clifford quarter-turns \(\mathrm{diag}(1,i^j)\). HMR is a free X-basis demolition with its exact sign kickback, fresh record and reset; R can be regarded on a fixed dilation tape as the corresponding reset with an unobserved outcome. A pure reset of a known clean wire is included. The paid operations CCX, CSWAP and CCZ cost one each when executed. The lower bound allows arbitrary extra clean affine workspace. It does not include arbitrary free fine-angle rotations, nonclassical basis mixing, relative input error, extra correlated input wires or error tolerated under sampling. The grammar specializes to the sign fragment used in the pinned source blocks.

Fix the external guard active and fix every measurement outcome. Any conditional skip is now determined independently of \(x\). For conditional HMR, inactive tapes can be padded with an unused outcome; the inactive classical destination and wire retain their prior values. On an active tape with outcome \(r\), the old qubit value \(v\) contributes \(rv\) to the sign exponent and is then reset. Neither operation adds a data product. The price theorem is branchwise under the exact sign contract, so it also lower-bounds a mean over those branches. A branchwise constant global sign can be absorbed into the free constant if the receiving contract allows it.

Introduce one symbol for every executed paid **value** product. CCX updates its target by adding the product of two earlier affine forms. Controlled swap adds the single product of its control and the XOR of its targets to both targets. Thus all wires are affine in the original inputs and earlier symbols. A free sign has degree at most two in these symbols, while a paid CCZ sign is the product of three such affine forms.

Free Clifford quarter-turns do not evade this statement for a final sign. If the accumulated exponent in powers of \(i\) is \(\sum_j a_j u_j+2Q\) with Boolean wires \(u_j\), integer \(a_j\), and quadratic sign \(Q\), its odd-coefficient bits have even total parity on the admitted domain. For an even count \(w\), \(w/2\equiv\binom w2\pmod2\). The exponent divided by two modulo two is therefore

\[
Q+\sum_j\lfloor a_j/2\rfloor u_j+
\sum_{\substack{i<j\\a_i,a_j\ {\rm odd}}}u_i u_j.
\]

Paid CCZ signs are tracked separately. All other contributions have degree at most two in the extended affine variables.

##### 3.2 The inherited degree lower bound

In the Boolean ring \(x_i^2=x_i\), substitute paid data symbols in reverse creation order. Each symbol occurs at most once in a squarefree monomial, and replacing it by the product of two earlier affine forms raises degree by at most one. A free sign therefore has final degree at most \(t+2\) after \(t\) paid actions. A CCZ contribution starts at degree three but can have at most \(t-1\) preceding paid data products. The same bound holds after XOR of the contributions:

\[
t\ge\deg(P)-2.
\tag{R4}
\]

This is the degree argument already used on the branch's DQI majority chart. It explains 47 tight local prices, but gives only two for the last quartic.

##### 3.3 Exact two-gate normal form

**Theorem.** Let \(P\) be an exact quartic sign on a full affine input cube. With clean workspace available in the preceding grammar, its minimum price is two if and only if

\[
P=ABCD+AB\,L+CD\,M+Q_2,
\tag{R5}
\]

where \(A,B,C,D\) are independent linear forms, \(L,M\) are linear forms, and \(\deg Q_2\le2\). If (R5) holds, one clean helper qubit suffices. A failure of (R5) forces at least three executed paid gates on every admitted tape.

**Necessity.** Fix a tape. If there is no paid value product, the phase degree is at most three. A paid CCZ before the only value product cannot give degree four either. The first paid value gate must give a product \(p=AB\). Constants in its affine factors contribute only affine terms that can be absorbed into the surrounding free affine frame.

If the second paid gate is CCZ, its three controls are affine in \(x,p\). At least one has coefficient one on \(p\). Choose that factor \(p+E\). Any other factor \(p+F\) can be replaced inside the product by \(1+E+F\), since \((p+E)(p+F)=(p+E)(1+E+F)\) in the Boolean ring. The paid sign is therefore \((p+E)CD\) for affine \(C,D,E\). The rest is \(Q_2+pL\), since \(p^2=p\). Expansion gives (R5).

If the second paid gate is a value product \(q\), all free signs together reduce to

\[
Q_2+pL+q(E+\gamma p),\qquad \gamma\in\mathbb F_2.
\]

When \(q=CD\) does not use \(p\), quartic degree forces \(\gamma=1\), giving (R5). Otherwise the same Boolean identity makes \(q=(p+C)D\). Then \(qp=q(1+C)\), so absorb the coefficient \(\gamma p\) into a new affine \(E'=E+\gamma(1+C)\). Expanding \(qE'\) gives \(ABDE'+CDE'\), again (R5) after relabeling. Constants in any of the four principal factors produce cubic terms containing a complementary pair, or lower terms. Absorb those into \(L,M,Q_2\). A nonzero quartic requires the four linear parts to be independent: the leading multilinear coefficient is their exterior product over \(\mathbb F_2\). ∎

**Sufficiency and clean return.** Complete \(A,B,C,D\) to an invertible binary frame, available by CNOTs and swaps. Compute \(p=AB\) into a clean helper by one CCX. Apply the free quadratic phase \(pL+Q_2\) using the preexisting frame and the helper. XOR \(M\) into the helper, apply one CCZ to \(p+M,C,D\), then undo that XOR. The sign is now exactly (R5). HMR the helper; on outcome \(r\) it contributes \(rp\). A CZ on \(A,B\) controlled by \(r\) supplies another \(rp\), canceling it. The helper is clean and the inverse affine frame restores all data. The lower bound (R4) proves minimality. ∎

##### 3.4 A finite decision procedure that preserves the shared pair

Let \(E\) be the space of input linear forms. The associated graded algebra of the Boolean degree filtration is the exterior algebra in characteristic two: repeated variables drop degree, so their top product is zero. Let \(T\in\Lambda^4 E\) be the quartic component. Form its carrier \(U\) by contracting \(T\) with every triple of dual coordinate vectors and taking the span of the resulting linear forms. For a nonzero decomposable quartic the carrier has dimension four; conversely if that dimension is four then \(T\in\Lambda^4 U\) is its unique nonzero volume. To see the containment, extend an adapted basis of \(U\); any term using an outside coordinate would be detected by contracting its other three coordinates. This also explains why the check is independent of linear frame.

Choose coordinates \(y_0,\ldots,y_{n-1}\) whose first four span \(U\), and recompute the full Boolean ANF in that frame. The quartic is \(y_0y_1y_2y_3\). In a representation (R5), every cubic contains at least two coordinates from \(U\). Reject any cubic with two or more transverse coordinates. For each \(j\ge4\) collect the one-transverse terms as

\[
y_j B_j(y_0,y_1,y_2,y_3),\qquad
B_j\in\Lambda^2 U.
\]

Let \(W=\operatorname{span}\{B_j:j\ge4\}\). Then **(R5) is equivalent to the previous checks and**

\[
\boxed{W\subseteq\operatorname{span}\{a,b\},
\quad a,b\ \text{simple bivectors},\quad a\wedge b\ne0.}
\tag{R6}
\]

Necessity follows from \(a=A\wedge B,\ b=C\wedge D\). Conversely choose the two complementary simple pairs as the first four coordinates of a new frame. All one-transverse cubic terms now use either the first or second pair. Every cubic internal to four coordinates also contains a whole pair. These terms give \(L,M\); all degree at most two terms give \(Q_2\). Changes among the first four coordinates can introduce lower-degree terms from the quartic only inside that four-dimensional space. Recomputing the entire ANF absorbs those terms exactly. The code returns the coordinate masks, the two coefficient masks and the lower-degree correction when successful.

There are only 35 simple nonzero bivectors in dimension four over \(\mathbb F_2\): the \(15\cdot14\) ordered independent pairs of linear forms are counted six times per plane. A fixed two-plane has 16 complements, obtained as graphs of the 16 linear maps from one chosen complement into it. This gives \(35\cdot16/2=280\) unordered complementary pairs. The span of two such bivectors contains just those two simple nonzero forms; their sum has nonzero Pfaffian. Among all \(63\cdot62/6=651\) two-dimensional spaces of bivectors, exactly 280 pass and 371 fail. Thus rank two alone is not the right criterion.

Here SI.05 reappears literally as a four-coordinate Pfaffian relation:

\[
\operatorname{Pf}(b)=b_{01}b_{23}+b_{02}b_{13}+b_{03}b_{12}.
\]

A nonzero bivector is simple precisely when this vanishes, since its alternating matrix then has rank two rather than four. The polar form of the Pfaffian is the top wedge pairing of distinct bivectors. SI.06's shared-witness obstruction is equally operative: two separately simple cubic slices may fail to fit the **same complementary pair** supplying the quartic.

##### 3.5 Actual exceptional source block

The pinned raw public_frontier_invsqrt.kmx has SHA-256
6cd93f36060d67d7b333135480584a497e5386cb302b05d096537ab8febde6a4.
The exceptional interval is the inclusive zero-based range 12287–12333, with guard b362 active and q42 initially zero. Its independent input order is q17, q18, q21, q28, q32, q36, q41. The packed replayer enumerates both outcomes of the internal HMR and all 128 data assignments and checks the exact sign and return.

An independent inspection gives a direct polynomial derivation. Write the seven data bits as \(a,b,c,d,e,h,i\) in that order and \(p=(a+i)(b+e)\). The scratch on q42 is \(p\), and the two CCZ gates together with the q42-dependent CZs give, modulo quadratic terms,

\[
P\equiv p(b+d)+(b+d)(h+d)(e+d)
+(b+d)(h+b+e+i+p)(c+e+i).
\]

The HMR sign on q42 is corrected by the four conditioned CZs, whose total is the measurement bit times \(p\). An independent suffix inspection found no use of b185 before its unconditional overwrite at zero-based index 14693. This block lies beyond the 26 archived prefix-domain tables; its price concerns the entire stated clean-entry local cube, not a claim that the active source reaches every point of that cube. The KMX text digest above is distinct from the archived binary source digest beginning d0227f3c.

In the input order just given, use the seven little-endian parity masks

\[
(24,84,10,7,1,2,32).
\]

They are an invertible frame. The quartic is \(y_0y_1y_2y_3\). The internal cubics are \(y_0y_1y_2+y_0y_2y_3\). The three transverse coefficient bivectors are

\[
B_4=y_1\wedge y_2,\quad
B_5=y_0\wedge y_2,\quad
B_6=B_4+B_5.
\]

These span a plane, but **every member shares the factor \(y_2\)**. Therefore the wedge of any two is zero. A two-dimensional subspace of the two-dimensional space in (R6) would have to equal it, yet this plane has no complementary pair. Two paid gates are impossible. The source has one CCX and two CCZ, so three are necessary and sufficient. Degree alone could not see the shared factor.

| Minimum paid operations on the active local contract | Number of admitted blocks |
|---:|---:|
| 1 | 4 |
| 2 | 8 |
| 3 | 18 |
| 4 | 18 |

The checker independently reconstructs all 48 full-cube ANFs from the raw source on 970,496 input/tape combinations. For the first 26, it also compares the archived prefix-domain lists with the full clean-entry cubes and verifies their source-prefix and block digests. It does not independently re-prove that the complete source visits every such assignment with that guard active. The other local hypotheses are conditional; 19 refused intervals remain refused. These are local prices in the stated grammar, not additive lower bounds for a whole program.

##### 3.6 A representation where individually necessary gates disappear

Let the first admitted cubic block, at zero-based indices 7942–7959, have phase \(P(x)\). In the constructed composition of that block with its translation conjugate, flip q15 before the second copy and undo the flip afterward. Both local phases separately have degree three, requiring one paid operation each. The joint phase is the Boolean derivative

\[
\Delta_a P(x)=P(x)+P(x+a),
\]

of degree at most two. For this source and the q15 direction, the replacement is the following exact zero-paid phase list, using its active local frame:

~~~text
NEG
Z q16
Z q17
CZ q16 q17
Z q40
CZ q17 q40
Z q43
CZ q16 q43
CZ q40 q43
~~~

The construction assumes the two active copies with dead private outcomes and clean q19, not that this pair occurs consecutively in the scored circuit. Repeated Boolean derivatives lower degree again: a sum over all translates in an \(r\)-dimensional subspace has degree at most \(d-r\) for a phase of degree \(d\), with zero polynomial if \(r>d\). This follows by taking successive differences along a basis. Thus an optimizer should acquire **the pulled-back combined phase**, including actual translations and guards, before adding isolated lower bounds. Where guards or live-out records differ, the derivative identity alone is not a legal substitution.

#### 4. What the checks establish

From a directory containing the scripts, run the following with a bare repository or an ordinary Git checkout containing the pinned commit. The optional output path must be fresh.

~~~sh
python3 check_priced_receivers.py /path/to/structural-mathematics --output new_receipt.json
lean formal/PricedReceiver.lean
~~~

The code uses Python's standard library and Git. The saved receipt includes every active local ANF, the original interval digest, the exceptional frame and rejection, the Santa first-hit prices and lifted programs. The checks include 224 comparisons to a separately enumerated labelled-register graph, 472 potential-consistency edges, all 651 two-dimensional transverse spaces classified independently by the four-dimensional Pfaffian, 317 literal generated quartic branches with two paid gates, and 100 invertible re-encodings of the exceptional obstruction. The Lean transcript is retained separately.

Acquisition costs are distinct from the final small certificate. The Boolean checker reads whole local truth tables, which are exponential in local arity; a sparse or symbolic source would require a different acquisition theorem. The Santa subset solver can spend more on projected probes than a whole small-instance search. A paid-gate optimum in a small exact grammar does not price a complete submitted circuit. An improved whole-source claim would require an actually lowered and cleaned candidate, serialized artifacts, and a fresh scorer comparison on those exact inputs.

#### Sources and prior scope

1. [Santa source contracts and retained programs](https://github.com/AcidicSwords/structural-mathematics/tree/25f1e77b3a1ba2b40e1db8184029dc70ef9dcba4/competitions/santa-2026), including the pinned independent solver, CUT_INTERFACES.md and exact_santa.json. The historical public-update scorer receipt records 125,222 instructions for a particular portfolio, distinct from the earlier 125,224 run.
2. [Quantum source, specification routes and scoring distinctions](https://github.com/AcidicSwords/structural-mathematics/tree/25f1e77b3a1ba2b40e1db8184029dc70ef9dcba4/competitions/google-verifiable-quantum-circuit-compilation). The local data source is the tracked Nasir26 public 44-qubit KMX, not the later retained 36-qubit portfolio member.
3. Google Quantum AI, [Kickmix format](https://github.com/quantumlib/Qualtran/blob/main/docs/kickmix/kickmix_format.md) and [native simulator](https://github.com/quantumlib/Qualtran/blob/main/kickmix/src/kickmix/sim/sim.h), for guard, measurement, reset and sign conventions.
4. C. Gidney, [Halving the cost of quantum addition](https://quantum-journal.org/papers/q-2018-06-18-74/), for the established measurement-assisted temporary-AND technique. The phase readout and clean-return witness here use this established mechanism.
5. M. Katz and C. Domshlak, [Optimal admissible composition of abstraction heuristics](https://www.sciencedirect.com/science/article/pii/S0004370210000652), for the classical problem of combining projected costs without charging the same operation twice. The target-release hierarchy here combines prefix deadlines rather than adding independently optimized subplans.

The claims of this chapter are the explicit deductions, constructions and source checks above. It makes no claim of independent historical priority or of resolving unrestricted circuit or arithmetic-program minimization.
