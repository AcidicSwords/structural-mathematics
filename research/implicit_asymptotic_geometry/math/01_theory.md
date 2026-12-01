# Implicit asymptotic geometry of positive arithmetic circuits

## 0. Scope, notation, and claims

This is an independent continuation of the preceding positive singular-limit investigation. It does not change the earlier CRC or renderer source. The mathematical substrate is a finite acyclic arithmetic circuit with strictly positive rational monomial leaves, binary sum and product nodes, and a specified output. Distinct operand slots count separately even if they point to the same shared node. Zero is not an admitted positive leaf; structurally zero residuals are tracked separately. The dimension is `d >= 1`; all ordinary polynomial exponents are in `N^d` (N includes zero). The proofs also use real flows and weights. Positive rational expressions with division are reduced to pairs of positive polynomial circuits in IG.07. Signed polynomials are handled separately in IG.08–09. All limits toward the origin are within the positive orthant; `x -> 0` means every coordinate tends to zero, equivalently `rho(x)=max_i x_i -> 0`. All logarithms below are base 2 unless explicitly written `ln`.

A positive polynomial is `Q(x)=sum_{beta in V} b_beta x^beta`, with all `b_beta>0` and finite nonempty support V. Define `N(Q)=conv V`, `m_Q(w)=min_beta beta.w`, and `c_Q(w,a)=sum_{beta.w=m_Q(w)} b_beta a^beta` for a positive amplitude a. Then `Q(a*t^w) ~ c_Q(w,a) t^{m_Q(w)}` for fixed real w and t→0+; the approach goes to the origin precisely when every w_i>0. A statement about order does not necessarily establish coefficient or finite-scale accuracy. The relative limit of a quotient uses the difference of orders and the quotient of leading coefficients. The exact arithmetic reference accepts rational weights and amplitudes for directional evaluation; no arbitrary-real oracle is implemented.

Claims below are numbered IG.01–10. The supporting linear programming, tropical evaluation, convex geometry, log-sum-exp/entropy duality, Descartes' rule and Kronecker substitution are established mathematics. The derivations here compose them into a scoped set of decision procedures and certificates. Publication novelty has not been established; no universal algorithmic breakthrough or GPU speedup is asserted. The formal status of each claim is in `registry.json` and `formal/README.md`.

## IG.01 — Occurrence-flow representation of implicit Newton polytopes

Let G be the topologically ordered DAG of Q, with root r. Each gate g has mass m_g>=0. Each binary gate has two nonnegative edge-slot masses e_g1,e_g2. If the slot points to g, it contributes to the incoming sum at g. The defining laws are

    m_g = 1[g=r] + sum_{slots pointing to g} e_slot;
    e_g1+e_g2=m_g                 for sum gates;
    e_g1=e_g2=m_g                 for product gates.

Leaves have no outgoing slots. Let F(Q) be the feasible polytope of these flows, and `v(f)=sum_{leaf l} m_l beta_l` the projected exponent. Then

    N(Q) = {v(f): f in F(Q)}.                                      (1)

Proof. A complete occurrence tree unfolds shared gates as separate occurrences. At a sum choose one child, at a product retain both. Each such tree produces one monomial term of the expanded circuit; positivity ensures no term is cancelled. Its occurrence and edge counts satisfy the flow equations, and its monomial exponent is the projected count. Thus every support exponent is in the projection; the projection is convex.

Conversely, fix a feasible flow. At each occurrence of a sum gate with m_g>0, choose its first child with probability e_g1/m_g and the second with e_g2/m_g. At m_g=0 choose an arbitrary distribution; such a gate has zero expected visits. Product occurrences always instantiate both child slots. The root starts with one occurrence. By downward induction in topological order the expected counts equal the flow: the expected outgoing count at a sum is expected incoming count times the fixed selection probability, and at a product equals the incoming count on each slot. Incoming expectations add, including duplicate slots. Each occurrence tree has finite depth and at most exponentially many nodes, so expectations are finite. The projected exponent is the expectation of a finite distribution of actual monomial exponents, hence in N(Q). This proves (1). No random sampling is required by an implementation; this is an existence proof.

F(Q) is nonempty, closed and bounded: along the DAG each occurrence count is bounded by the number of paths in the complete binary unfolding, at most 2^s for s gates (or use downward induction with an explicit finite bound). Thus it is compact. It has O(s) variables and constraints besides the output projection of dimension d; the projection coefficient encoding has size at most the original leaf exponent encoding. This is an extended formulation, not an enumeration of the vertices or a guarantee that all faces are few.

Equivalent directional oracle. For a weight vector w, set h_l=beta_l.w at leaves, h_g=min(h_a,h_b) at sums, h_g=h_a+h_b at products. Induction using positivity gives h_r=m_Q(w), in linear many gate operations plus leaf dot products. The same circuit's hypograph is given by `h_l<=beta_l.w`, `h_g<=h_a,h_b` for sum, `h_g<=h_a+h_b` for product. Induction gives each h_g<= its actual directional order, and equality simultaneously at every gate is feasible. Thus (1) also agrees with linear optimization of the hypograph. Flow and hypograph are dual representations of the same support oracle.

Local verification identity. Multiply each local hypograph inequality by its incoming mass, distribute using the corresponding gate law, and sum. Intermediate gate contributions cancel by conservation; the root remains once. It follows that `h_r<=v(f).w` for every feasible f, every w, and every admissible h. These local inequalities are checked symbolically in `formal/sum_gate_inequality.smt2` and `product_gate_inequality.smt2`; the general DAG induction is proved above, not yet proof-assistant checked.

Breaker: treating shared gate mass as Boolean or failing to count duplicate slots makes (1) false for Q=(x+y)^2. A half/half flow must project to (1,1), not (1/2,1/2). With signed coefficients, support can cancel: x-x is zero, although the unsigned occurrence set is nonempty. Hence no use of (1) for an arbitrary signed circuit.

## IG.02 — Sharp uniform rate by compact linear programming

Fix a monomial numerator x^alpha, alpha in N^d, and positive Q as above. Let

    R_alpha = { f in F(Q): v(f) <= alpha componentwise }.
    Delta(alpha,Q) = max_{f in R_alpha} sum_i (alpha_i-v_i(f)),

with the second expression defined only when R_alpha is nonempty. Let rho=max x_i, x in (0,1]^d. Then:

1. If R_alpha is empty, x^alpha/Q(x) is unbounded along a positive monomial approach to the origin.
2. Otherwise Delta>=0 is finite, attained and equals

       min_{w_i>=1} [alpha.w - m_Q(w)].                             (2)

   The minimum is attained by a rational w when the input exponents are integral. The quotient is uniformly bounded; it vanishes uniformly iff Delta>0.
3. Delta is exactly the largest delta>=0 for which there is a finite C>0 with `x^alpha/Q(x) <= C rho^delta` on the entire box (0,1]^d.

Proof. R_alpha is nonempty exactly when alpha belongs to N(Q)+R_+^d. That sum is closed convex (compact plus closed cone). If not, strict separation gives w>=0, alpha.w<m_Q(w). The separating normal must be nonnegative because the set is upper closed. A sufficiently small positive perturbation of w preserves the strict inequality, by continuity of the finite minimum. Scaling gives w_i>=1 (and a negative gap of magnitude at least one if desired). The monomial ray t^w then gives divergence. Rational w can be chosen because strict inequalities survive small perturbations.

If feasible, maximize sum of a nonnegative slack vector s=alpha-v(f) subject to the flow and projection laws. This is a feasible bounded rational linear program. Its dual can be obtained by pricing the equation v(f)+s=alpha with w: the Lagrangian is

    sum s + w.(alpha-v(f)-s)
      = alpha.w - v(f).w + sum_i (1-w_i)s_i.

Taking the supremum over s>=0 is finite exactly when w_i>=1. Taking the supremum over f gives alpha.w-m_Q(w) by (1). Finite-dimensional LP strong duality yields (2) and attainment. A rational optimal primal flow and rational dual direction exist; standard rational LP bit bounds apply. This also gives a polynomial-time algorithm in the bit model for the monomial query (solve the compact rational LP). The Python producer uses a numerical LP to propose rational certificates and may refuse; it is not the complete exact polynomial-time LP algorithm.

For a feasible f let v=v(f) and s=alpha-v. If L is any lower bound on log2 of every nonzero Q coefficient, then for x>0, Q(x)>=2^L x^v. Indeed choose a convex representation of v over support points and use Q>=each b_beta x^beta, then their weighted geometric mean. Therefore

    x^alpha/Q(x) <= 2^(-L) x^s <= 2^(-L) rho^(sum s).             (3)

Apply an optimal f for Delta. If Delta=0, (2) has a direction w>=1 giving exponent zero and a nonzero positive leading coefficient, so no uniform vanishing. If Delta>0 the minimum in (2) has min_i w_i=1: otherwise scaling down w by its minimum would strictly reduce the positive gap. If a larger decay rate held uniformly, this ray with rho=t would contradict it. For Delta=0, any witness direction gives a nonzero finite ray limit, excluding a positive rate. This proves sharpness.

Certificate and verification. A positive certificate is a feasible rational flow, its derived slack, and w>=1 with alpha.w-m_Q(w)=sum s. The checker derives the projection and all terms from the actual circuit; no LP optimizer claim is trusted. Weak duality proves optimality. An outside certificate is simply w>=1 with strict negative gap. A feasible flow without a dual direction certifies its particular (possibly suboptimal) rate. Infeasible or unverified numerical output is UNRESOLVED, not proof of noncontainment. Exact rational checking requires a number of arithmetic operations linear in the circuit plus encoded leaf vectors, modulo integer arithmetic bit costs. A source can be rebound only by rechecking its flow and order on that source; `evidence/certificates.json` contains full source/query pairs.

Corollary (positive numerator). For positive P with explicit support U, classify each alpha in U. Any outside exponent implies unboundedness, by positivity. Otherwise the sharp uniform exponent of P/Q is min_alpha Delta(alpha,Q); upper constants add and a minimal-rate term gives a lower bound. Hence polynomial time in the explicit numerator length and implicit denominator length. No efficient general algorithm follows for implicit P: IG.06 gives a coNP-completeness barrier.

Corollary (all positive rays). P/Q bounded iff m_P(w)>=m_Q(w) for all w>0. P/Q vanishes uniformly iff m_P(w)>m_Q(w) for all w>0. Strictness at every strictly positive w suffices here, not because that domain is compact, but because (2) is an attained LP optimum for each of finitely many support exponents. This is the exact justification of the previous positive uniform-limit criterion.

Example: Q=x^3+y^2 and alpha=(2,1). A half/half flow projects to (3/2,1), slack (1/2,0). w=(1,3/2) has gap 1/2, proving sharp rate 1/2. In fact IG.03–04 give the optimal coefficient 1/2, so x²y/(x³+y²)<=rho^(1/2)/2.

## IG.03 — Entropy retains the finite-scale magnitude discarded by tropicalization

Define binary entropy H_2(p)=-p log2 p-(1-p)log2(1-p), extending continuously by 0 at p=0,1. For a feasible flow f define its log-mass functional

    K(f) = sum_{leaf l} m_l log2 b_l
           + sum_{sum gate g, m_g>0} m_g H_2(e_g1/m_g).            (4)

Equivalently the summand at a sum is sum_{slots e>0} e log2(m_g/e). It is continuous and concave on F(Q): the leaf term is affine, and each entropy term is the perspective of concave binary entropy, extended by zero at m=0. Then for every x>0,

    log2 Q(x) = max_{f in F(Q)} [K(f)+v(f).log2 x].                (5)

Proof. For positive a,b and p in [0,1], weighted AM–GM (or nonnegativity of Bernoulli relative entropy) gives

    log2(a+b) >= p log2 a+(1-p)log2 b+H_2(p),

with equality at p=a/(a+b); endpoints follow by continuity. Multiply by the gate mass. At products log(ab)=log a+log b exactly, with both slot masses equal to the gate mass. Sum the local identities/inequalities over the DAG. All internal child log contributions telescope against incoming masses, leaving the root log value and leaf contributions, exactly (5)'s inequality. Equality holds by constructing the flow top-down with the equality split for each sum, using actual child values of Q(x). This produces a feasible flow even with shared subexpressions. Thus the bound is exact as a maximization. ∎

No explicit support or independent probability for each expanded monomial is needed. This is a DAG version of established log-sum-exp/entropy duality and geometric programming. It is a mathematical optimization identity, not a claim that the exact value of every large positive circuit can be printed cheaply.

Consequences: for positive monomial ray x_i=a_i 2^(-tau w_i),

    log2 Q(a*2^(-tau w)) = max_f [K(f)+v(f).log2 a-tau v(f).w].

Let M_w={f:v(f).w=m_Q(w)}. Then

    log2 c_Q(w,a) = max_{f in M_w} [K(f)+v(f).log2 a].             (6)

Proof. The left minus (-tau m_Q) converges by the positive finite polynomial leading term. For the right, maximizing over M_w gives a lower bound for every tau; a sequence of maximizing flows has accumulation points by compactness. Since K+v.log a is bounded, any accumulation point as tau→infinity must minimize v.w, otherwise the linear penalty diverges. Continuity bounds the limsup by the maximum on M_w. Hence equality. Thus the same feasible flow space yields directional order, leading coefficient, and exact finite-scale log value. The limit is a face selection, not a new arithmetic carrier.

Simple exact entropy lower certificate. Concavity and H_2(0)=H_2(1)=0, H_2(1/2)=1 imply H_2(p)>=2 min(p,1-p). For rational b>0 determine floor(log2 b) by integer bit lengths and exact comparisons to powers of two. Therefore

    K(f) >= sum_l m_l floor(log2 b_l)+2 sum_{sum g} min(e_g1,e_g2).

All terms are rational, and huge powers of two need not be materialized. At dyadic coefficients and half/either-way splits this lower certificate is exact. The simpler global bound L in (3) is obtained by taking the minimum leaf coefficient log at sums and adding at products. Upper log mass of Q(1) uses ceil at leaves, max+1 at sums, addition at products. Coefficients may grow exponentially in output bit length (e.g. repeated squaring of 2), so order and compressed logarithmic information must be separated from exact coefficient output.

## IG.04 — Optimal finite-scale constant for a prescribed uniform rate

Fix alpha and any real delta>=0. Define the optimal constant on the complete positive unit box

    C_delta = sup_{0<x_i<=1} [ x^alpha / (Q(x) rho(x)^delta) ].

If the set F_delta={f in F(Q): v(f)<=alpha, sum_i(alpha_i-v_i(f))>=delta} is empty, C_delta=+infinity by IG.02. Otherwise the sharp constant satisfies

    -log2 C_delta = K_delta := max_{f in F_delta} K(f).             (7)

In particular this is a finite-dimensional concave maximization over a rational polytope of compact circuit size, rather than over exponentially many expanded monomials. It establishes both the exact largest admissible rate (IG.02) and the exact best multiplicative constant at any admissible rate. A numerical convex optimizer is not required to establish a particular checked feasible bound.

Proof. Write x=2^(-u), u>=0; rho=2^(-min_i u_i). By (5),

    -log2 C_delta = inf_{u>=0} [log2 Q(2^(-u))+alpha.u-delta min_i u_i]
      = inf_{u>=0} max_{f in F, z>=0,sum z=delta}
            [K(f)+(alpha-v(f)-z).u].                              (8)

The auxiliary z expresses `-delta min_i u_i=max_z(-z.u)`. The domain of (f,z) is compact convex, the objective continuous, concave in (f,z), affine in u. The minimax interchange follows from the finite-dimensional convex-concave minimax theorem. For explicit control of the unbounded domain, restrict u to [0,M]^d. The interchanged value is

    max_{f,z} [K(f)-M sum_i max(0,v_i(f)+z_i-alpha_i)].

As M increases this decreases, bounded below by every feasible K(f). If feasible, pick maximizers along M→infinity; compactness yields a convergent subsequence. K is bounded and violation must tend to zero, so any such subsequential limit is feasible, and continuity shows limsup <= max feasible K. If infeasible, the continuous violation has a strictly positive minimum on the compact (f,z) domain, hence values tend to -infinity. The original box-restricted infima tend to the unrestricted infimum because the boxes exhaust the domain. Feasibility of z is exactly v<=alpha with sum slack>=delta. This proves (7). ∎

Exact primal–dual interval certificate. Any feasible flow supplies a lower bound on K_delta by (7); any actual u>=0 supplies an upper bound by (8), evaluating the positive DAG in log coordinates. Therefore if L<=K(f) and U>=log2 Q(2^(-u))+alpha.u-delta min u, then

    2^(-U) <= C_delta <= 2^(-L).                                  (9)

Both sides are meaningful. L can certify uniform sufficiency; U limits how much stronger any bound at this rate can be. If they coincide, the constant is exactly determined. If not, refine the feasible flow, dual point, or log evaluation precision; there is no claim that the implemented producer automatically finds an optimal entropy flow. Because rational feasible flows and rational u are dense in their respective domains, and the functions continuous, arbitrarily tight intervals exist for a rational feasible rate if exact optimization/acquisition is supplied. That existence does not bound numerical conditioning or acquisition cost.

The executable `entropy.py` implements outward rational log bounds. For q>0 scale by an exact power of 2 so 1<=q'<2. Set z=(q'-1)/(q'+1), 0<=z<1/3. Then

    ln(q') = 2 sum_{k>=0} z^(2k+1)/(2k+1),
    0<=tail_N<=2 z^(2N+1)/((2N+1)(1-z²)).

The series follows by integrating the geometric series for 1/(1-z²). Bound ln 2 in the same way at z=1/3, divide positive intervals, round outward to dyadic rationals. For a sum gate combine logs A,B using max(A,B)+log2(1+2^(-|A-B|)). The correction exp2 is bounded by separating its integer part and using the alternating exponential Taylor series on [0,1] for the fractional part times ln2; for very large differences bound it by a small dyadic without constructing a large power. Monotonicity permits lower endpoints together and upper endpoints together. Products add logs. Flow entropy bounds use nonnegative multiples of the rational log intervals, with zero contributions treated exactly. The code checks `lo<=hi`, uses exact Fraction arithmetic, and caps requested reference working precision (not a bit-resource sandbox). Per-node rounding errors can amplify by shared multiplicity; no global fixed bit guarantee without checking the final gap. All real-analytic interval lemmas are written proofs; independent high-precision tests supplement, not replace, those proofs.

Examples.

(a) Q=1+4x², alpha=1, delta=0. Half/half flow projects to 1, K=2. u=1 gives Q(1/2)=2, hence logQ+u=2. So C_0=1/4; equality at x=1/2.

(b) Q=1+x³, alpha=1, delta=0. The flow with branch mass 1/3 on x³ has v=1 and K=H_2(1/3)=log2 3-2/3. u=1/3 gives Q=3/2, matching K. Exact rational interval certificate at 40 working bits gives log-optimum width below 10^-12. Thus C_0=2^(2/3)/3, with equality at x=2^(-1/3). The interval checker does not represent that irrational x directly.

(c) Q_n=prod_{i=1}^n(x_i²+y_i²), alpha corresponding to z prod x_i y_i. Half/half flow at each sum gives slack one in z, K=n. All coordinates 1 gives dual upper n, and the all-ones directional weight gives rate exactly one. Therefore for every positive x_i,y_i,z<=1,

    z prod x_i y_i / Q_n <= 2^(-n) rho,                            (10)

and the coefficient and rate are sharp (take all x_i=y_i=z=t). The simple product AM–GM proof also gives (10); the general compact certificate algorithm recovers it automatically without enumerating 2^n monomials. It is not claimed to outperform the specialized formula.

(d) Q=(x+y)^N, N=2^100, alpha=(N/2,N/2+1). The 103-gate repeated-squaring circuit gives half/half flow with total mass N at the sum, slack one in y, K=N. u=0 gives logQ=N exactly without expanding Q(1), and w=(1,1) gives rate one. Thus the sharp bound is `x^(N/2)y^(N/2+1)/Q <= 2^(-N) rho`. Its constant is represented by the integer -N in log2 coordinates, not by an expanded rational with N+1 denominator bits. This is a compact exact verification result, not an exact expanded numerical output.

## IG.05 — Tractable comparison of two implicit circuits with aligned topology

Let P,Q have the same topological DAG, root, gate types and operand slots, with corresponding leaf monomials c_l x^a_l and d_l x^b_l, where a_l,b_l are exponent vectors and c_l,d_l are positive coefficients. Pair their occurrence trees via identical choices. For a tree T define

    D(T)=sum_{leaf occurrences l} (a_l-b_l),
    k(T)=sum_{leaf occurrences l} log2(c_l/d_l).

Both are additive over multiplication, and select one child at additions. For each coordinate j, compute the minimum D_j over all trees by replacing leaves with a_lj-b_lj, sums with min, products with addition. Compute similarly delta=min_T sum_j D_j(T) by using the sum of leaf coordinate differences. For an upper bound U on max_T k(T), use ceil(log2(c_l/d_l)) at leaves, max at sums and addition at products.

If all coordinate minima are nonnegative, then

    P(x)/Q(x) <= 2^U rho^delta              on (0,1]^d.            (11)

Proof. Every paired tree term has ratio `2^{k(T)} x^{D(T)}`; all exponents D(T) are componentwise nonnegative, sum at least delta, and coefficient at most 2^U. Hence termwise P_T<=2^U rho^delta Q_T; summing over the same occurrence tree index proves (11), including all multiplicities. No tree expansion is used by the min/max circuit algorithms. If there exists w>0 with min w=1 and m_P(w)-m_Q(w)=delta, the positive leading ray shows rate sharp. The coefficient need not be optimal. Complexity O(s d) arithmetic operations including leaf-coordinate processing, bit costs separate.

This route handles two exponentially supported implicit circuits in a restricted class; it is sufficient not necessary. If coordinate test fails, report UNRESOLVED, not unbounded. For P=x+y and Q=y+x with deliberately mismatched leaf order, the bound test can fail although the quotient equals one. A better pairing may solve that case. More generally a checked affine flow map from F(P) into F(Q) with projection domination and total slack>=delta is sufficient for an all-direction rate bound by IG.01–02. Such a map can be verified through LP dual certificates for its affine constraints; its existence is not established generally, and the implementation only handles identical topology with termwise projection.

Example: P=prod_i(x_i² z+y_i² z²), Q=prod_i(x_i²+y_i²). Both have 2^n monomials. The paired leaf differences have only z exponent 1 or 2, so delta=n, U=0. The all-ones direction has gap n, proving sharp rate. The implemented n=128 case has 511 nodes per circuit, without expansion.

## IG.06 — Exact hardness boundary: global implicit comparison is coNP-complete

Decision problems (binary encoded finite circuits, dimension part of input):

* BOUND: is P/Q bounded on (0,1]^d?
* VANISH: does P/Q tend to zero as every coordinate tends to zero?

Here P,Q are nonzero positive polynomial DAGs of the above type. Both problems are coNP-complete. BOUND is already hard for homogeneous multilinear circuits. VANISH is hard even with the promise 0<P/Q<1 throughout the positive orthant.

Membership in coNP. By IG.02, non-BOUND has a positive rational direction w with m_P(w)<m_Q(w), and non-VANISH one with m_P(w)<=m_Q(w). These witnesses may be chosen of polynomial bit length: fix an actual minimizing exponent alpha of P in a real witness direction. Its entries have polynomial bit length (each expanded exponent is bounded by a factor 2^s times the largest leaf exponent). For BOUND scale to w>=1 and gap<=-1, for VANISH scale to w>=1 with gap<=0. The hypograph of IG.01 for Q, with the constraint alpha.w-h_root<=-1 or <=0, is a polynomial-size rational linear system with a feasible real point. Such a system has a rational feasible point of polynomial encoding length by standard linear programming bit bounds. Its w alone is a certificate: directly evaluate both tropical DAGs and check the order inequality. Conversely either witness disproves the corresponding analytic claim by a positive monomial ray. This establishes coNP membership, not merely coNP-hardness.

Hardness. Reduce UNSAT of a Boolean CNF formula with n variables. Use two positive formal variables x_i,y_i for each Boolean variable, standing for true and false choices. Form

    P=prod_i(x_i+y_i).

Its monomials correspond one-to-one to the 2^n truth assignments. For a non-tautological clause C, define Q_C by replacing the factor x_i+y_i by the single falsifying variable for every literal of C, leaving all other factors free. Repeated equal literals are harmless; omit tautological clauses. Let Q=sum_C Q_C. Then Q's support is exactly the assignments that falsify at least one clause; their positive coefficients count the violated clauses. Both circuits have polynomial size in the input CNF (O(n times number of clauses), with optional sharing); P and Q are homogeneous multilinear of degree n. Trivial cases with no clauses, only tautological clauses, or an empty clause are decidable directly and may be mapped to fixed instances with the correct answer. Restrict the construction to a nonempty family of non-tautological, nonempty clauses, so Q is nonzero.

If the formula is unsatisfiable, each assignment appears in Q with coefficient at least one, so Q>=P pointwise and P/Q<=1. If satisfiable, choose a satisfying assignment and set exponent weight 2 on each selected truth variable and 4 on the other. The unique minimizer of P is the chosen monomial of order 2n. Every term in Q disagrees with the satisfying assignment at least once and has order at least 2n+2. Thus P/Q diverges along that positive ray. This proves BOUND coNP-hard; it also proves a stronger geometric gap since all monomials of P are distinct vertices of its product-of-segments Newton polytope. No comparison of actual exponentially many terms is made by the reduction.

For VANISH introduce a new variable z and form the positive ratio

    R = zP / (Q+zP).

It lies strictly between zero and one on the whole positive orthant. If the formula is unsatisfiable, R<=z, so it vanishes uniformly at the origin. If satisfiable, take the preceding direction and give z weight 1. The numerator has order 2n+1, strictly below Q's order, so R→1 along that ray. Hence VANISH is coNP-hard even for already bounded positive ratios. Membership completes both classifications. ∎

Consequence. A general polynomial-time global implicit Newton containment test, or complete polynomial-size uniformly checkable positive certificates for these yes instances, would imply P=NP or NP=coNP respectively. These are conditional complexity consequences, not unconditional time lower bounds. The theorem does not establish the same hardness for every special Markov-chain or renderer operator. It identifies the exact unrestricted circuit frontier, and explains why polynomial-time single-monomial queries (IG.02) and explicit alignment certificates (IG.05) do not automatically solve the global implicit case. Even the decision whether a positive rational function tends to the prescribed nonzero constant 1 is coNP-hard, by replacing R by 1+R; no upper complexity claim for that nonzero-limit problem is made here.

## IG.07 — Linear-size lifting of positive rational expressions

A positive arithmetic DAG with +, multiplication and division and strictly positive monomial leaves can be represented by a shared pair of positive polynomial DAG roots (P,Q), Q>0 for x>0. A leaf is (leaf,1); for pairs (P,Q),(R,S) use

    addition:       (PS+RQ, QS),
    multiplication: (PR, QS),
    division:       (PS, QR).

These are exact by cross multiplication, with no subtraction and no expansion. Reuse already constructed child roots, so at most four new polynomial gates per rational addition, two per multiplication or division, in addition to leaf data. Both roots have polynomial representation size in the original rational DAG. Directional orders, leading coefficients and all the applicable comparison theorems then follow on these actual roots, not on an arbitrary numerator/denominator pair. Identically zero expressions require an additional explicit zero case before division; the reference function does not admit zero leaves. If the previous subtraction-free Markov/Schur elimination is emitted as a positive rational DAG, this lift applies. Its proof assumes that elimination's positivity and invertibility conditions already hold; it does not establish them anew. IG.06 means arbitrary implicit numerator/denominator comparison is still hard, so one cannot infer a universal inexpensive classification of all singular transport systems from this lifting alone.

## IG.08 — Signed residuals: a complete multivariate limit criterion and a restricted exact cancellation algorithm

### A. Signed numerator with explicit support

Let R=sum_{alpha in U} r_alpha x^alpha be a nonzero signed real-rational polynomial with its actual nonzero coefficients (identical monomials combined exactly), and let Q be positive. Then the boundedness and vanishing criteria of IG.02 apply **to every nonzero residual exponent**, without assuming positive coefficients in R, provided arbitrary positive amplitudes are allowed. Precisely, |R|/Q is uniformly bounded iff all alpha in U admit feasible flows; |R|/Q→0 iff every alpha has positive Delta. In the latter case the sharp uniform rate is min Delta. The zero polynomial is handled separately and vanishes identically.

Proof. Sufficiency is the triangle inequality applied to (3). For necessity, if an alpha is outside the upper Newton polyhedron, choose w>0 with alpha.w<m_Q(w); if feasible but Delta=0 choose w>=1 with alpha.w=m_Q(w). Put m_R=min_{beta in U} beta.w. The initial form R_w(a)=sum_{beta.w=m_R} r_beta a^beta is a nonzero polynomial. Some positive amplitude a has R_w(a) !=0, since a nonzero polynomial cannot vanish on a nonempty open box. Then along x=a*t^w,

    R(x)/Q(x) ~ [R_w(a)/c_Q(w,a)] t^(m_R-m_Q).

The coefficient is nonzero and denominator positive. This shows divergence in absolute value when m_R<m_Q, or a nonzero limit when equal; thus the claimed uniform property fails. If all Delta>0, take an alpha attaining the minimum and its optimal w normalized by min w=1. Every other residual exponent has gap at least that minimum, by (2), so m_R-m_Q equals the minimum. Choose amplitude as above; rho is asymptotically a positive constant times t. This proves sharpness. ∎

Effective explicit amplitude witness. For a nonzero polynomial with k distinct monomials, there is a positive integer amplitude a_i in {1,...,k} at which it is nonzero. Choose coordinates successively, retaining a nonzero residual polynomial after substitution. In one selected coordinate at least one nonzero univariate coefficient polynomial has at most k terms and hence at most k−1 distinct positive roots by Descartes' rule of signs; among k positive integers one leaves that coefficient nonzero. Substituting and combining terms never increases support cardinality. This gives a constructive exact procedure with at most d*k trials of sparse substitutions (bit complexity of powers and coefficients remains relevant). The reference `signed_uniform_vanish` checks the supplied explicit signed residual and produces a direction/amplitude breaker or a set of rate certificates, or UNRESOLVED if numerical certificate discovery fails. It does not assert that a supplied residual is the difference of two separate implicit expressions.

Corollary: for positive P,Q, a finite limit L of P/Q exists iff the actual signed polynomial R=P-LQ is zero or satisfies the vanishing criterion. The only possible candidate L is the diagonal ray's limit: compute directional orders at w=ones and leading coefficient ratio if equal; if numerator order is higher candidate 0; if lower no finite limit. With rational coefficients the finite candidate is rational. The theorem tests all actual nonzero residual exponents, not the union of unsigned supports. It is an exact structural characterization but obtaining that signed support from a general circuit is a different hard problem (IG.09).

Counterexample to unit-amplitude testing. Let

    P=x³+x²y+y³,   Q=x³+xy²+y³.

For every strictly positive w=(a,b), the unit-amplitude monomial ray has ratio limit one: when a!=b the extreme cubic with smaller order dominates both; when a=b both leading coefficients are three. Nevertheless along x=2t,y=t the ratio is 13/11. Thus all pure power rates with unit amplitudes are insufficient for determining a nonzero multivariate limit. The actual signed residual x²y-xy² vanishes on the unit diagonal; an amplitude witness exposes its leading cancellation failure. In contrast, for deciding positive P/Q→0 or boundedness, amplitudes are unnecessary because no positive face cancels.

### B. Common-structure cancellation can be lifted before it occurs

Let an old positive DAG F be edited by replacing each actual leaf b_l(x) with b_l(x)+r_l(x), where each r_l is zero or a specified positive polynomial (reference uses one positive monomial per edited leaf, and changes every occurrence of a shared leaf). Denote old and new gate values B_g,N_g and their difference R_g=N_g-B_g. Without subtracting any expanded values, define

    R_{a+b}=R_a+R_b,
    R_{ab}=R_a B_b+N_a R_b.                                    (12)

At leaves use the given increment. The product identity follows by expanding `(N_a-B_a)B_b+N_a(N_b-B_b)=N_aN_b-B_aB_b`. Inductively each constructed residual is exactly the difference and has nonnegative coefficients. Structural zero residuals are carried separately. All old, new and residual roots share a single DAG; construction introduces at most five gates per old product and three per old sum, plus leaf changes. This is a general exact divided-difference/telescoping identity specialized to same-sign edits. Leading order and coefficient are obtained from positive evaluation without sequentially discovering cancelled coefficients. It is not necessary to materialize even one of the cancelled leading terms.

Example: F=1, followed by 50 repeated squarings. Change the initial leaf to 1+t^M with M=10^30. The old/new difference is `(1+t^M)^(2^50)-1`; its order is exactly M and coefficient 2^50. The shared residual lift contains 253 gates compared with the original 51. No loop scans M coefficient positions. The specialized binomial identity also gives the answer; the point is that (12) works for arbitrary aligned monotone DAGs. Coefficient output bit lengths and exact arithmetic still matter. Opposite-sign edits are not admitted; they may cancel arbitrarily deeply. For positive rational ratios with aligned monotone numerator/denominator edits, a signed difference can be cross-multiplied and the same-sign residuals propagated when the edits reinforce the same direction (e.g. increasing numerator and decreasing denominator); mixed opposing contributions require new certificates. This last application is an observation from (12) and IG.07, not a native generalized rational edit implementation.

## IG.09 — Signed cancellation barrier: general valuation is at least as hard as identity testing

Let F be a multivariate arithmetic circuit over Q using +,−,× and rational constants, with ordinary variables or monomial leaves whose exponents are encoded in binary. Represent every gate by a pair (P,N) of positive polynomial DAG roots or structural zeros with F=P−N. Sum adds like signs; subtraction swaps the second pair; product is

    (P,N)*(R,S) = (PR+NS, PS+NR).

The identity holds by expansion and costs only O(1) new gates per original gate with DAG sharing. A common positive constant can be added to both final parts so neither is zero. Thus arbitrary signed circuit cancellation can be presented as a difference of two positive circuits; positivity of each operand is not a tractability guarantee.

Kronecker reduction. Obtain a syntactic total-degree upper bound D by propagating degree max at sums/differences and addition at products. With s gates and largest leaf degree B0, D<=2^s max(1,B0); D has polynomial bit length in input. Put B=max(2,D+1) and substitute x_i=t^(B^(i-1)) for i=1,...,d. The map alpha→sum_i alpha_i B^(i-1) is injective on exponents with each coordinate in [0,D] by uniqueness of base-B expansion. The resulting univariate circuit F_K has polynomial representation size and is zero iff F is identically zero. Its monomial exponents are strictly below M=B^d; M has polynomial bit length. If valuation requires nonzero input, set

    H(t)=t^M+F_K(t).

H is never identically zero, and ord_0 H=M iff F=0, otherwise ord_0 H<M. By the preceding positive-pair lift H can be given as a difference of nonzero positive circuits of polynomial size. Consequently a deterministic polynomial-time exact valuation algorithm for arbitrary such univariate signed circuit differences, even promised nonzero, would give a deterministic polynomial-time solution to general polynomial identity testing (PIT) over Q. This is a reduction, not a claim of NP-hardness or an unconditional exponential lower bound. Derandomizing PIT in general remains a central open problem in algebraic complexity; the referenced 2026 restricted-formula results do not settle it. This establishes a precise frontier for the ambition to jump directly through all cancellations. ∎

The sufficient route IG.08B does not solve this general case; it uses actual shared structure and same-sign perturbations to remove subtraction before evaluating. To cross the general barrier, it would suffice to give a deterministic polynomial-size hitting-set/identity-decision construction **plus** an efficient way to isolate the minimum nonzero exponent (PIT alone is not shown sufficient for full valuation). Conversely a valuation algorithm would solve identity testing by the explicit nonzero reduction above. This distinguishes directions of implication and avoids claiming an equivalence not proved.

## IG.10 — Exact coupling characterization for two fully implicit positive circuits

This is a written structural theorem extending IG.04 and IG.05; general coupling acquisition is not implemented. Let P,Q be arbitrary nonzero positive circuits, rho=max x_i on the positive unit box, delta>=0, U a real logarithmic upper constant. Distinguish their flow spaces F(P),F(Q), projections v_P,v_Q, and entropy functionals K_P,K_Q. Then the following are equivalent:

    P(x)/Q(x) <= 2^U rho(x)^delta for every 0<x_i<=1;             (13)

    for every f in F(P) there exists g in F(Q) with
       v_Q(g) <= v_P(f) componentwise,
       sum_i(v_P(f)_i-v_Q(g)_i) >= delta,
       K_Q(g) >= K_P(f)-U.                                       (14)

The quantifier over f is essential; one common denominator flow is not required, and replacing this by one arbitrary pair of flows is unsound.

Proof of necessity. Fix f. IG.03 gives `P(x)>=2^{K_P(f)} x^{v_P(f)}`. Combine this with (13) to obtain `x^{v_P(f)}/Q(x)<=2^{U-K_P(f)} rho^delta` everywhere. IG.04 holds for any real numerator exponent vector, not only integral ones: the compact feasible set, geometric mean and minimax proofs use only real linear pairings; integrality/rationality were needed for rational bit complexity and executable certificates, not the analytic identity. Thus the feasible set in IG.04 with alpha=v_P(f) is nonempty, and its attained entropy maximum is at least K_P(f)-U. A maximizing g gives (14).

Proof of sufficiency. Fix x and choose a maximizing f in IG.03 for P(x). Choose g as in (14). IG.03 for Q bounds log2 Q(x) from below by K_Q(g)+v_Q(g).log2 x. Therefore

    log2(P(x)/Q(x))
      <= K_P(f)-K_Q(g) + (v_P(f)-v_Q(g)).log2 x
      <= U+delta log2 rho(x).

The last inequality uses nonnegative slack and log2 x_i<=log2 rho<=0. Exponentiation proves (13). ∎

Consequences. Dropping the entropy constraint in (14) is exactly equivalent to existence of some finite C at rate delta: necessity follows from the theorem; sufficiency follows by compactness and boundedness of K_P,K_Q, so one common U=max_F(P) K_P-min_F(Q) K_Q is valid. The optimal finite logarithmic constant, when the geometric condition holds, is exactly

    U_* = max/sup_{f in F(P)} [ K_P(f) - max_{g in G_delta(f)} K_Q(g) ],
    G_delta(f) = {g in F(Q): v_Q(g)<=v_P(f), sum(v_P(f)-v_Q(g))>=delta}.

Use supremum over f (attainment of this outer expression is not assumed here). This follows directly because (14) holds exactly when U dominates every bracket; each inner maximum exists by compactness. U_* is finite by boundedness of K, and is the log2 of the least admissible constant. The quantifiers expose the correct problem: the geometry governs feasible matching, entropy governs the tight finite-scale cost. This is not an algorithm for globally solving that nonconvex quantified problem.

For geometry-only coupling at rational delta, whenever the condition holds there exists a rational continuous piecewise-affine selection g=g(f) over F(P). Indeed choose a rational feasible g at each (rational) vertex of F(P); triangulate that polytope using its vertices in its affine hull (zero-dimensional case trivial). Interpolate the chosen g's affinely on each simplex. Convex linear feasibility of the joint graph in (f,g) preserves all flow, projection and slack constraints, and choices agree on common simplex faces. This proves existence, not polynomial-size construction: the number of vertices or simplices may be exponential. It also proves that a finite affine or piecewise-affine coupling is a well-typed positive certificate, rather than an analogy. A single affine map can be checked by exact LP dual certificates for its linear constraints. The entropy condition is not generally preserved by interpolation, because K_P-K_Q need not be convex or concave; it needs a separate proof. In the identical-topology case F(P)=F(Q), the identity map pairs occurrence counts and the branch entropy cancels in K_P(f)-K_Q(f), leaving only the linear leaf log coefficient difference. IG.05 is a directly checkable sufficient instance of this coupling theorem. The coNP-completeness in IG.06 precludes assuming uniformly efficient general acquisition or polynomial-sized positive certificates unless complexity classes collapse.

Scope: the code implements the special identical-topology pairing and the monomial constant check, not a general affine/piecewise coupling producer, optimal entropy coupling solver or proof-assistant checked global theorem. No complexity claim is made about arbitrary entropy-constrained coupling beyond the earlier analytic decision barrier.

## 11. Dependency and implementation notes

IG.01 feeds IG.02 and IG.03 independently; IG.02+03 feed IG.04, and IG.01+02 feed IG.05–06. IG.07 bridges positive rational expressions to this substrate. IG.02 plus explicit signed support and amplitude separation establish IG.08A. IG.08B and IG.09 are contrasting signed arithmetic results; the former is sufficient under aligned perturbations, the latter gives a barrier without those premises. IG.10 uses IG.01–04 to characterize exactly the missing cross-circuit coupling and contains the tractable route IG.05 as a specialization; IG.06 bounds general acquisition. IG.09 does not invalidate positive-circuit support computation, nor does the coNP-completeness of comparing two circuits invalidate individual linear optimization over one Newton polytope.

Source-backed prior context: monotone circuit/Newton polytope relationships and tropical evaluation; classical polytope containment complexity; geometric programming/log-sum-exp conjugacy; polynomial identity testing and Kronecker substitution. See `references.md`. These are context and proof ingredients, not claims that each composed theorem is new. A full literature novelty audit remains a separate obligation.
