# Finite observations and limits

Continuation of [SI.07–12](JOINT_EXPERIMENTS.md). [Reproduction and proof scopes](../applications/sufficient_interfaces/README.md). The central counting argument is SI.17. SI.13 gives the general decision framework. SI.18 and SI.19 treat two distinct infinite limits.

## SI.13 — Finite decision and infinite ambiguity

### What finite observations can prove

Fix the possible sources, admissible questions, legal continuations, and required result. Equality for this experiment is a relation. It need not imply equality as mathematical objects. The central object of this chapter is the set of **unresolved pairs that can survive every finite interrogation**, including limits of pairs if a source may drift with precision. It has a fixed-point description. In a second setting the relevant fixed point is an actual ground-state space. The two uses of a fixed point have distinct types.

#### The zero test on the completion

Let $X$ be a source set, $q:X\to\{0,1\}$, and $c_j:X\to F_j$ observations in finite discrete alphabets. Write $P=(c_j)_{j\ge1}$, $P_n$ for the first $n$ coordinates, $K=\overline{P(X)}$ in the product, and
$$K_i=\overline{P(q^{-1}(i))}.$$
A word is feasible if some source realizes it. A point of $K$ is exactly a compatible sequence of feasible prefixes. This tracks joint feasibility. Separate membership in the coordinate ranges does not suffice.

**Theorem 1.** The following conditions are equivalent.

1. Some finite $P_n$ determines $q$ on every source.
2. $K_0\cap K_1$ is empty.
3. There is a continuous $Q:K\to\{0,1\}$ with $QP=q$.
4. There is no infinite word all of whose prefixes have realizations with both results.

**Proof.** A finite decision partitions the product into clopen cylinders, so the closures are disjoint. Conversely, if no finite stage decides, at each level there is a cylinder meeting both images. Their unions within a level give nonempty nested closed subsets of the compact product. A point of the intersection lies in both closures. This also proves the fourth equivalence. Disjoint closures partition $K$ into two clopen sets, giving the extension, necessarily unique by density. A continuous extension puts each closure inside its corresponding closed fiber. □

A common point may have no physical realization. For $X=\mathbb N$ observe the predicates $x\le j$ and request parity. Every input has finite stopping time. The all-false word is a shared limit of even and odd sources. It destroys any uniform finite bound. In contrast, if the two outcome sets are compact and observations continuous, their images are compact. A shared limit then gives an actual observational collision. This is exactly the distinction between competing witnesses at each depth and a single witness at all depths.

For a continuous residual $R:K\to[0,\infty)$, the Boolean zero test on **all of $K$** is determined by a finite prefix iff $R^{-1}(0)$ is clopen iff some $\eta>0$ satisfies
$$R(K)\subseteq\{0\}\cup[\eta,\infty).$$
Indeed the complement of a clopen zero set is compact. The converse follows by taking the preimage of $[0,\eta/2)$. An approximation with certified absolute error $<\eta/2$ then works by thresholding at $\eta/2$. For an incomplete source domain test the closures of the actual labels. Simply adding limit points and relabeling them can change the task.

Here and below a **finite observation bound**, **finite proof**, **effective algorithm**, and **polynomial cost** are separate conclusions. The compactness argument supplies no algorithm for the bound. A finite proof of a recurrence invariant can decide a statement about every precision even when unconstrained sampling admits no such bound.

#### The same discrete stream, two different continua of possibilities

The infinite binary stream $b$ has two useful readings,
$$d_2(b)=\sum_{j\ge0}b_j2^j\in\mathbb Z_2,\qquad
d_\infty(b)=\sum_{j\ge0}b_j2^{-j-1}\in[0,1].$$
The first is an isomorphism of topological spaces with the inverse limit of integer residues mod $2^n$. Truncation is a congruence. The second is a continuous quotient. If streams first differ at $j$, equality of real values requires the largest possible opposite tail to cancel that leading bit. Thus the only nontrivial fibers identify a common prefix followed by $0\,111\ldots$ and $1\,000\ldots$. A continuous function of the digits with values in a Hausdorff space descends continuously iff it agrees across exactly these identifications. The quotient assertion follows from the compact-to-Hausdorff surjection. For a Boolean function determined by $n$ bits these identifications force consecutive binary cells to carry the same label, hence force constancy. Equivalently, a connected interval has no nonconstant continuous discrete observation.

This proves a constructive distinction. A finite observation knows a **cell**. The identification of cells at their boundaries determines whether the decoded system behaves as disconnected or connected. The zero stream represents zero in both readings. A single 1 arbitrarily far out defeats every fixed zero-prefix test. Extra information can change that. A nonzero integer $u$ of known bound $|u|\le B$ cannot be zero modulo $M>B$. A rational $a/b$ in lowest terms with $0<b\le B$ is either zero or has absolute value at least $1/B$. In both cases the separation is acquired from the description. Passing to the real or $p$-adic completion alone does not supply it. Background on inverse limits appears in [Stacks, §5.22](https://stacks.math.columbia.edu/tag/08ZW).

#### Adaptive questions and the exact surviving relation

A state $s$ can describe a family of compatible sources after an interrogation. Let $D(s)$ mean that all remaining sources give the same answer, with empty states also terminal. Legal experiments $a$ have two replies $b$, leading to $N(s,a,b)$. Illegal questions can be made self-loops. No decidability of $D$ or computability of the transition is implicit.

Define
$$W_0=D,\quad W_{m+1}=D\cup\{s:\exists a\ \forall b,\ N(s,a,b)\in W_m\},$$
$$\Phi(T)=\{s:\neg D(s),\ \forall a\ \exists b,\ N(s,a,b)\in T\}.$$

**Theorem 2.** $W_m$ consists exactly of the states with a decision tree of worst-case depth at most $m$. The set $L=S\setminus\bigcup_m W_m$ is the greatest fixed point of $\Phi$. Thus a state lacks a finite decision tree iff it belongs to some $T\subseteq\Phi(T)$. A natural-valued rank decreasing under both replies to a chosen question, on an invariant domain until termination, bounds the required depth. A map preserving terminal status in both directions and commuting with transitions preserves *every* depth test.

**Proof.** The tree claim is induction. The $W_m$ increase. At a live state, if both replies to one experiment admit finite bounds, take their maximum plus one, a contradiction. Thus $L\subseteq\Phi(L)$. Conversely every postfixed set avoids $W_m$ by induction, proving maximality and the reverse inclusion by monotonicity. Rank and transport follow by induction on the budget. □

Seven declarations in FiniteDecision.lean check the monotonicity, fixed point, postfixed-set characterization, rank certificate and transport. The proof permits infinitely many possible questions. Finiteness of the reply set is used in taking the maximum. With infinitely many replies an adversary could reveal a finite countdown of arbitrary length. Every play would terminate without a uniform finite bound.

For an acquired table of $r$ states and $a$ actions, initialize all terminal ranks to zero. When both children of an action have ranks, its parent is available at one plus their maximum. Process in increasing rank order. Mark each parent only the first time, storing the selected action. The unmarked remainder has, for every question, a child still in the remainder. This gives the winner or a checkable obstruction in $O(r+ra)$ table operations using reverse lists, two counters per action and a queue. The maximum finite rank is at most $r$. Precomputation of the state set, terminal test and legal responses is charged separately. The replay tests a winning adaptive strategy, a persistent ambiguity, and transport through duplicated states.

A residual can be represented by its relation of conflicting pairs
$$B_s=\{(x,y)\in X_s^2:q(x)\ne q(y)\}.$$
For deterministic static tests, a reply intersects **both** coordinates with the same response fiber. Once $B_s$ is empty no conflict can return by restriction. If transitions change the subsequent observations, include all lawful continuations as in SI.01. Intersecting independent summaries without the shared witness breaks this argument. SI.12 has the same issue for priced choices. If two blocks both demand an interface bit $z$ and pay $z$ and $1-z$ respectively, each separate optimum is zero and the joint optimum is one. The exact operation is minimization *after* addition at the same $z$. For quantum compilation the interface must also transmit the allowed action on borrowed states, the phase convention and the possibility of cross-boundary cancellation.

#### Quantitative approximation and the role of infinity

A continuous real observation $f$ on $K$ always has finite-prefix approximants. Write $\omega_n=\max_{P_n u=P_n v}|f(u)-f(v)|$, using $P_n$ now for coordinate restriction on $K$. The maxima decrease to zero by compactness and separation of points by the entire profile. In the uniform norm the best achievable error at depth $n$ is **exactly $\omega_n/2$**. The extreme pair in a cell forces this error and the midpoint of the range attains it. This is the quantitative replacement for the binary conflicting pair. Arbitrarily accurate finite translations exist even when no finite exact representation exists.

A different route exploits a relation that propagates beyond all measured orders. If two scalar sequences share a monic recurrence of order $r$, agreement on the first $r$ terms propagates forever. For two given recurrences of orders $r,s$ their polynomial product annihilates the difference, so $r+s$ terms suffice. Over an unknown composite modulus the unit leading coefficient is critical. The precision chapter computes the extra precision lost while *acquiring* a recurrence. Without a recurrence or another tail condition, even an arbitrarily long zero string permits a delayed impulse. The distinction recurs for $e^{-1/x^2}$ extended by zero at zero. Every derivative there agrees with the zero function, while an interval observation separates them. Analyticity on a connected domain would give uniqueness from the entire germ, still without a general finite jet bound.

These results concern specified information. For a fixed input formula the terminal predicate “every compatible formula has the same satisfiability” can itself be as expensive as solving the formula. A complete description trivially determines the answer. The algorithmic problem is to derive it using affordable operations. The next constructions expose exactly where that bill is paid.

## SI.14 — Precision thresholds for integer laws and modular returns

### Recovering an integer law from finite precision

A finite observation can settle an infinite question in two different ways. A recurrence tells us when more time samples cease to help. The Smith factors of the observation matrix tell us when more arithmetic precision ceases to help. These thresholds can be very different.

For a concrete example, the integer streams generated by the recurrences with coefficient vectors $(-6,5)$ and $(-8,6)$ below agree at **every time modulo $77^3$**. Four observations modulo $77^4$ recover the first recurrence modulo 77. In a second example the same distinction between time and precision factors $195196843$. Every exponent gives identical return decisions at its two hidden primes. One extra base-$N$ digit separates them.

This extends SI.08 in [Joint experiments](https://github.com/AcidicSwords/structural-mathematics/blob/6b9886a9e907716144a4a87777bacae9d5151fda/math/JOINT_EXPERIMENTS.md), SI.02 in [Operator-closed interfaces](https://github.com/AcidicSwords/structural-mathematics/blob/6b9886a9e907716144a4a87777bacae9d5151fda/math/OPERATOR_CLOSED_INTERFACES.md), and the receiver precision calculation in [FI.02](https://github.com/AcidicSwords/structural-mathematics/blob/17d3d8753538c9be629c99a7ff9aba8a6516d7c2/math/FI02_DIRECT_RETURN_ACQUISITION.md). The hypotheses here explicitly allow a nonunit observation pairing. The input must support fresh measurements at the requested precision, all coming from the same integer source. Padding an old residue with zeros cannot implement this operation.

#### 1. Exactly which modular relations survive higher precision?

Fix an integer matrix $A$ with $n$ columns and a base $N\ge2$. Write $K_L=\ker(A\bmod N^L)$. For $L\ge b\ge1$ let $\pi_b K_L$ mean the reductions of these relations modulo $N^b$. Write $K_{\mathbb Z}=\ker(A:\mathbb Z^n\to\mathbb Z^m)$. Let $d_1\mid\cdots\mid d_s$ be the nonzero integer Smith factors. Define

$$
\tau_N(A)=\max_{p\mid N,\ 1\le i\le s}
   \left\lceil\frac{v_p(d_i)}{v_p(N)}\right\rceil ,
$$

with maximum zero for the zero matrix. Only the last nonzero Smith factor is needed once it is known. The statement concerns the Smith factors of the **integer source**, which can differ from the apparent rank at any single precision.

**Theorem 1.** For every $b\ge1$ and $g\ge0$,

$$
\boxed{\pi_b K_{b+g}=\pi_b K_{\mathbb Z}
       \quad\Longleftrightarrow\quad g\ge\tau_N(A).}
$$

Thus the intersection over every higher precision is reached at an explicit finite depth. The smallest sufficient extra depth does not depend on the desired output precision $b$.

**Proof.** Integer unimodular changes of basis commute with every reduction. Work in Smith coordinates, where the free columns are unconstrained at all levels and give precisely the reductions of the integer kernel. At $p^e\parallel N$, a constrained coordinate $x_i$ passes the higher test iff

$$
v_p(x_i)\ \ge\ \max(0,e(b+g)-v_p(d_i)).
$$

Every passing coordinate vanishes modulo $p^{eb}$ exactly when $eg\ge v_p(d_i)$. If this inequality fails, take the coordinate $p^{eb-1}$ at this prime and zero at all other prime components. The Chinese remainder theorem joins these choices into a passing vector that cannot reduce from an integer kernel vector. This proves both directions. ∎

The same calculation gives the amount of temporary freedom still present. Its exact cardinality is

$$
\left|\pi_b K_{b+g}/\pi_b K_{\mathbb Z}\right|
=\prod_{p^e\parallel N}p^{\sum_{i=1}^s
  \min(eb,\max(0,v_p(d_i)-eg))}.
$$

This counts false modular relations after projecting to the required precision. It is dual to counting the distinguishable outputs of a finite observation map. In a consistent system $Ax=y$ any two solutions differ by such a relation. For a square matrix of full rational rank, the unknown vector modulo $N^b$ is forced at precisely this threshold.

**Scope of the limit.** Every finite reduction surviving all further tests equals the reduction of some integer relation. A whole compatible tower can represent a noninteger element of the completion. For the zero map and base 3, the residues of $1/2$ exist coherently at every level, and no single integer has all of those residues. If an unknown integer coordinate is known to satisfy $|z|\le H$, a modulus greater than $2H$ identifies it uniquely by centered reconstruction. That height information supplies the last step from compatible residues to the integer itself.

#### 2. The exact price of learning an unknown recurrence

Suppose a scalar integer source has a monic integral recurrence of known true order $r\ge1$. Use ascending coefficients

$$
h_{k+r}=\sum_{j=0}^{r-1}c_jh_{k+j},\qquad
H_{ij}=h_{i+j},\quad y_i=h_{i+r}\quad(0\le i,j<r).
$$

Require $\det H\ne0$ over $\mathbb Q$. It may vanish modulo $N$. The coefficients, initial values and future terms are otherwise unrestricted integers.

**Theorem 2.** The first $2r$ samples modulo $N^{b+\tau_N(H)}$ uniquely determine $c\bmod N^b$. At any smaller precision $L\ge b$, even the entire infinite observed stream can agree with another integer source of true order $r$ whose coefficients differ modulo $N^b$.

**Proof.** The first window gives $Hc=y$. Theorem 1 supplies sufficiency. For necessity, choose an integer lift $z$ with $Hz=0\bmod N^L$ and $z\ne0\bmod N^b$. The sequence $u_k=\sum_j z_jh_{k+j}$ follows the original recurrence. Its first $r$ values vanish modulo $N^L$, so all of them vanish. The original stream modulo $N^L$ therefore satisfies every modified rule

$$
c'=c+(1+tN^L)z,\qquad t\in\mathbb Z.
$$

Start these rules with the original initial values. Induction gives agreement at every time modulo $N^L$. All differ from $c$ modulo $N^b$. To preserve true order as well, the new leading Hankel determinant is a polynomial in $t$ since finitely many recurrence updates produce its entries. At the rational parameter $t=-N^{-L}$ this determinant is the original nonzero one. Only finitely many integer choices can make it vanish. ∎

The theorem needs a true source order or a certificate supplying it. A finite prefix by itself does not certify this premise. Conversely, if a stronger source promise restricts coefficients or initial data, the lower bound should be re-evaluated for that smaller class.

**Example.** Put $N=77$ and $h_k=N^2 2^k+N^3 3^k$. Its Hankel matrix has the factorization

$$
H=\begin{pmatrix}1&1\\2&3\end{pmatrix}
\begin{pmatrix}N^2&0\\0&N^3\end{pmatrix}
\begin{pmatrix}1&2\\1&3\end{pmatrix}.
$$

The outer matrices are unimodular. The optimal extra depth is 3, whereas dividing an unstructured adjugate formula by its determinant would suggest budgeting 5 digits. At precision $N^3$, $z=(-2,1)$ is invisible because $h_{k+1}-2h_k=N^3 3^k$. Hence the coefficients $(-6,5)$ and $(-8,6)$ give the same entire observed stream with initial values $462462,1381457$. Both have true order two. At precision $N^4$ the first four values $462462,1381457,4132513,12373823$ return the unique coefficient vector $(71,5)\bmod77$.

The same argument applies to the hidden impulse in SI.08. For a fixed known source recurrence $\mu$, an unknown filter has remainder vector $c_f$ and observable window $e=Hc_f$. The theorem recovers $c_f\bmod N^b$ with the same additional precision. This recovers the filter's observable residue class. Distinct polynomials differing by a multiple of $\mu$ still agree at every time and precision.

#### 3. Acquisition without the factorization of the base

The local exponents in Theorem 1 explain the threshold. The following elimination obtains the answer using only ordinary arithmetic modulo $Q=N^L$.

1. Begin at level $j=0$. On the remaining block all entries are divisible by $N^j$. Seek an entry $a$ that is nonzero modulo $N^{j+1}$. If none exists, increase $j$.
2. Compute $d=\gcd(a/N^j,N)$. If $d>1$, it is proper. Keep the actual left and right elimination vectors $u,v$ so the witness is $a=u^TAv\bmod Q$. The integer division uses the representative already known to be divisible by $N^j$.
3. Otherwise $a/N^j$ is a unit modulo $Q$. Swap the entry to the pivot, normalize it to $N^j$ by the inverse of that unit, and clear its column and row by integral multiples. Each remaining entry is still divisible by $N^j$. Repeat until the block is empty or $j=L$.

A successful diagonalization certifies $UAV=\operatorname{diag}(N^{j_1},\ldots,N^{j_t},0,\ldots)\bmod Q$ with $U,V$ invertible. Over each $p^e\parallel N$, the nonzero diagonal valuations must be $ej_1,\ldots,ej_t$ with the same list at every prime. This follows from uniqueness of the local Smith profile, or directly by counting images at each lower prime power and taking successive differences of their logarithms. Consequently unequal local lists after division by $e$, or any surviving valuation not divisible by $e$, force the algorithm to expose a factor. A pivot can also expose a factor when no structural discrepancy is present.

To recover $x$ from a consistent square system, solve the diagonal equations on $Uy$ and transform back by $V$. If a pivot exponent $j$ exceeds $L-b$, the corresponding column of $V$ multiplied by $N^{L-j}$ is an explicit kernel ambiguity. Set $j=L$ for a zero pivot. A base that splits can be treated further in prime components if needed. A returned divisor need not be coprime to its cofactor.

For a square $r$-window, dense elimination with the recorded transformations uses $O(r^3+Lr^2)$ elementary modular operations, scans and divisibility tests on $O(L\log N)$-bit integers, plus at most $r$ modular inversions and a possible failing gcd. If the needed precision is unknown, double $L$ until a factor or unique recovery appears. Full rational rank guarantees eventual termination for a source that supplies requested digits. With $|A_{ij}|\le B$, a nonzero determinant has size at most $r^{r/2} B^r$, so $\tau_N(A)\le\lfloor\log_2(r^{r/2}B^r)\rfloor$ for square full rank. This bound can be expensive for sources described by enormous powers.

For unknown rank there is an additional useful stopping rule. If the available upper bound for **every** nonzero minor of an integer matrix is $H_*$ and $N^L>H_*$, a successful diagonalization reveals the rational rank. Indeed all minors larger than the number of nonzero pivots vanish modulo $N^L$, hence as integers. For the reverse inequality the integer Smith diagonal reduced modulo $N^L$ cannot acquire more nonzero local entries than its rational rank. This proof avoids assuming that a product of individually nonzero modular pivots is itself nonzero.

#### 4. A factor hidden from every return exponent

Take $C=(\mathbb Z/N^L)[x]/(x^2-Px+1)$ and $z=x\bmod\mu$. Since $z(P-z)=1$, its powers form an invertible recurrence. Compute $z^M-1$ in the basis $1,z$ by binary powering. If the entire residual vanishes modulo $N$, retain the first higher nonzero digit by recomputing modulo $N^L$ and dividing the two coefficients by their common power of $N$.

For $P=38$ and $N=195196843$, the first-level test has $z^{19}=1$. Direct modular checks give $\gcd(N,\text{coefficients of }z^j-1)=1$ for $1\le j<19$. Every local order is therefore exactly 19. The order is odd, so no negative identity return occurs. In each prime field the two roots of $\mu$ are distinct reciprocal elements of the same order, since $\gcd(P^2-4,N)=1$. Thus every signed-return multiplication matrix has either full rank everywhere or zero rank everywhere. The code also checks that the individual signed residual coefficients do not give a proper gcd in any of the 19 residue classes. This rules out the whole exponent search for those particular first-level tests.

At the second precision the answer changes. The normalized digit is

$$
(z^{19}-1)/N\equiv119745922+178620908z\pmod N,
\quad \gcd(N,119745922,178620908)=191.
$$

Hence $195196843=191\cdot1021973$. A scan given only $N,P$ and the budget $B\le19$, using $M=\operatorname{lcm}(1,\ldots,B)$, also succeeds at its first saturation, with exponent $232792560$. With the earlier Pell trace $P=6$ and $N=1079$, the scan saturates at $B=7$, and the second digit $(780,819)$ gives 13.

**Why the next digit can fail forever for the same observable.** For an odd prime $p$, write $w=z^d=1+p^a u$, where $a\ge1$ and at least one coefficient of $u$ is a unit at $p$. Then

$$
\min v_p(\text{coefficients of }w^k-1)=a+v_p(k).
$$

For $k$ prime to $p$, the first binomial term has value $a$ and all later terms have higher value. For $k=p$, the first term has value $a+1$ and all others have value at least $a+2$, including the last since $p\ge3$. Iteration proves the formula in the free quadratic algebra. No field assumption on its reduction is needed.

For $P=6,N=8119=23\cdot353$ both orders equal 11, and both valuations are exactly one at that return. The normalized second digit is $(7134,5741)$, with gcd 1 against $N$. For every multiple $11k$ with $\gcd(k,N)=1$, the valuations remain equal and the whole residual gcd at all larger precisions supplies no split. A multiplier sharing a proper divisor with $N$ already exposes it directly. Other probes remain possible. The successful examples were selected to illustrate unequal lifting depths, so they supply no estimate of prevalence or general factoring complexity.

#### 5. Verification

The proof uses classical Smith normal form, for which the rectangular statement and the minor formula are recorded in [Proposition 1 of this source](https://arxiv.org/pdf/2002.00087). The new work here is the composition of the exact precision threshold with whole-stream recurrence ambiguity, source-aware elimination and a concrete higher-precision separation. No priority claim is made.

Run `python check_precision.py` with `precision.py` in the same directory. The receipt `evidence/precision_checks.json` records 2,200 comparisons against independently enumerated Smith minors, including 926 forced splits, 162 additional pivot splits and 1,112 diagonal outcomes. There were 1,375 exhaustive checks of projected solution uniqueness. The example recurrence comparison also tested 120 time steps. Its all-time conclusion follows from the proof.

The Std-only Lean 4.19 files `Precision.lean` and `check_Precision_axioms.lean` check the exact local and simultaneous valuation inequalities, equality of entire streams under equal updates along the source orbit, and impossibility of distinct decoded labels from identical observations. The Smith reduction, determinant perturbation and factoring examples remain written proofs with executable checks. From formal/ run `lean -o Precision.olean Precision.lean` followed by `LEAN_PATH=. lean check_Precision_axioms.lean`.

## SI.15 — SAT, zero energy and local barriers

### SAT, zero energy and a misleading continuous minimum

The preceding and following constructions address different steps of a proposed polynomial route. A finite gap may allow a clean decision from a number. It does not give a cheap way to acquire that number. A local minimum may make an optimization difficult. It does not imply the answer is globally hard to recover. Here both claims can be proved on Boolean formulas.

#### One scalar at finite time

For a formula with $n$ variables and $m$ clauses let $H$ be the diagonal operator whose entry at assignment $x$ is the number of violated clauses $E(x)$. The ground-space multiplicity at zero is $\#\mathrm{SAT}$. Put $B=2^{n+1}$. Then
$$Z=\operatorname{Tr} B^{-H}=\sum_x B^{-E(x)},\qquad \lfloor Z\rfloor=\#\mathrm{SAT}.$$
Positive energies contribute at most $2^n/B=1/2$. In particular $Z\le1/2$ in the unsatisfiable case and $Z\ge1$ in the satisfiable case. Absolute error strictly below $1/4$ suffices to decide at threshold $3/4$. Each coefficient of the base-$B$ expansion counts a level set, with no carries. $B^m Z$ is an integer of at most $(n+1)m+n+1$ bits. Thus one rational observation with a short encoding suffices. Evaluating it exactly is as hard as exact model counting under this reduction. Additive error for the *normalized* trace has to be rescaled by $2^{-n}$. This is the difference between compressing a solution and computing one.

#### An exact continuous representation

Take a nonempty exact-$k$-CNF with distinct variables in each clause, $k\ge1$, all variables occurring, no tautologies. For magnetizations $x_i\in[-1,1]$ the independent probability that bit $i$ equals $+1$ is $(1+x_i)/2$. A literal wants sign $s_{ci}\in\{-1,1\}$. Its clause failure probability is $2^{-k}\prod_{i\in c}(1-s_{ci}x_i)$. Normalize by the center value and minimize the largest failure,
$$F(x)=\max_c\prod_{i\in c}(1-s_{ci}x_i).$$

**Theorem.** The global minimum is zero for SAT and one for UNSAT. Any point with $F<1$ yields a witness by taking signs, breaking zero ties arbitrarily. Indeed a clause violated by the rounding would have every factor at least one. Conversely a satisfying vertex makes all products vanish and the origin gives one. Moreover the zero set consists exactly of the closed cube faces on which each clause has a permanently satisfied literal. The decision has a constant additive separation independent of $n$ and $k$ in this normalization.

Let $A$ have rows the literal signs padded by zeros. For $d\ne0$ call a clause touched if some $d_i\ne0$ on its support. A straight ray $td$ strictly improves every touched clause for all sufficiently small $t>0$ iff $Ad\ge0$. Necessity is the derivative at zero. For sufficiency the arithmetic mean of the factors is at most one, and a product equal to one would force every factor equal to one. A touched row with nonnegative signed sum contains a sign satisfied by $\operatorname{sign}d$. Thus assign only these nonzero coordinates, delete all touched rows and leave every other row intact. A witness for the residual lifts. Restriction of any original witness also satisfies the residual. This preserves existence, in general changing multiplicity. The underlying linear autarky is classical, see [the nonlinear SAT survey, §2.3](https://pure.tue.nl/ws/portalfiles/portal/1326026/526346.pdf). The ray calculation gives its precise meaning for this objective.

Test feasibility of $Ad\ge0$, $-1\le d_i\le1$ with one coordinate fixed to either $+1$ or $-1$. At most $2n$ rational linear programs detect whether any such direction exists. Iterate at most $n$ times, dropping unused variables. If the cone is zero, even *curved* local escapes fail. Indeed a sequence approaching zero with $F(x)\le1$, after normalization by $\|x\|_\infty$ and subsequence extraction, would yield a nonzero $d$ with $Ad\ge0$ by the first-order expansion. In this last argument take nonzero points throughout. This proves strict local minimality when the cone is zero.

#### A strict local minimum for every SAT instance after a finite translation

Replace each Boolean bit by the XOR of three fresh bits. Expand each original clause into one clause for each forbidden pattern on its $K=3k$ bits. There are $4^k$ such patterns per clause, hence polynomial cost for fixed $k$. Each original assignment has exactly $4^n$ lifts.

Within a group of forbidden patterns, the uniform sign row $s$ has $\mathbf E s=0$ and $\mathbf E ss^\top=I_K$. This follows because within each triple any two coordinates are fair and independent under a fixed parity, and the triples are independent. On a scope containing a largest-magnitude coordinate put $r=\|x\|_\infty>0$. The variable $Y=s\cdot x$ on that scope has mean zero, variance at least $r^2$ and maximum at most $Kr$. If $-a$ is its minimum, taking expectations in $(Y+a)(Kr-Y)\ge0$ gives $a\ge r/K$. For the corresponding row and $r\le1/2$, using $\log(1-u)\ge-u-u^2$ for $|u|\le1/2$ gives
$$\log F(x)\ \ge\ r/K-Kr^2>0\qquad(0<r<1/K^2).$$

Hence both answers admit the same strict central minimum and a quantitative surrounding barrier. A solver guaranteed to stay in the center's sublevel component cannot be complete even on translated trivial satisfiable sources. Conversely, the barrier by itself cannot establish a complexity lower bound. It was introduced by a cheap encoding.

#### Recovering the lost variables from relations among the exclusions

No hidden partition is needed on the following recognizable subclass. Require distinct original clause scopes and distinct nonempty occurrence profiles for the original variables. Group the expanded clauses by their displayed supports. For each group, convert rows back to forbidden assignments. Form the orthogonal complement over $\mathbb F_2$ of the span of all differences from one forbidden assignment. Check that the group is exactly the associated affine coset by cardinality and containment. For a translated clause this orthogonal complement is spanned by the disjoint triple parity checks. Its weight-three vectors are precisely those triples. Enumerating triples of columns costs polynomial time. Read their forbidden parity values on any representative.

Check the recovered triples form a common partition, every group is covered by its triples, and the parity equations reproduce the entire forbidden coset. These checks suffice for the inverse translation. In fact distinct occurrence profiles are unnecessary since the weight-three test works inside each group separately. Distinct scopes suffice for the stated construction. Every lifted count is divided by $4^n$ on return. If a test fails the algorithm makes no inference of unsatisfiability. This procedure generalizes to disjoint parity blocks of fixed size at least three by using minimum support in the recovered row space.

A stronger version permits arbitrary collisions of the original scopes when the triples can be recognized by *equal occurrence profiles* among displayed variables, each of size exactly three. On each scope project the forbidden set onto tuple parities and verify that it is the full inverse image, using cardinality $4^k$ per projected tuple. Distinct original occurrence profiles guarantee this condition. Thus the two recognizers need different separation promises. Neither uses the original truth values. After recovery one still has to solve the quotient formula. On the explicit signed complete multipartite two-clause family of the next chapter the adaptive counting theorem finishes this task. The replay translates that family, permutes displayed coordinates, removes the barrier algebraically and checks the exact count independently on a small instance.

#### Relation to the complexity target

The existence of a polynomial-time construction, for every 3-CNF, of polynomially many polynomial-size **verified** affine leaves giving a disjoint cover of the solutions would imply polynomial-time counting, a stronger target than decision. This specific representation already fails for the family $\bigwedge_i (x_i\lor y_i)$ on $m$ independent pairs. Every affine subspace of solutions projects on each pair to an affine subset of three points, hence has at most two projected values there. It contains at most $2^m$ assignments, while the solution set has size $3^m$. Even covers allowing overlap need at least $(3/2)^m$ leaves. Adding auxiliary bits and projecting *affine* leaves back cannot help because affine images remain affine. The family is easy by independent multiplication. In the same representation, recognizing that product is decisive.

Accordingly a stronger grammar uses **disjoint sums, independent products and shared affine changes**. A disjoint split adds counts, an independent product multiplies them and an injective coordinate map preserves them. The example above now has linear description. Equality of child counts does not authorize sharing unless the required continuations see the same relation. Two projected sets with a common latent variable may fail independence. Sound acquisition of these gates at uniformly polynomial total cost remains open. An algorithm for the decision question need preserve only nonemptiness and a method to recover a witness. Exponential size of a counting representation cannot rule out this weaker possibility.

[The preprint analyzing the proposed ETH refutation](https://arxiv.org/abs/2611.00517) studies the cost of particular interpolation constructions. Subexponential and polynomial time are different bounds. None of the results here assumes a complexity conjecture or the correctness of that proposal.

## SI.16 — Recovering hidden equations and multipliers

### Recovering an adaptive verifier from a high-index cubic phase

The cubic chapter measures the cost of choosing one common family of parallel fibers on which a phase becomes quadratic. Here a different consequence survives. The zero set of a list of equations can have a short **disjoint partition into affine spaces**, acquired from the equations even when all visible coordinates and equation labels have been mixed. The directions of the spaces can differ. The distinction matters for counting, witness recovery and the scope of any lower bound from the cubic tensor.

#### The theorem

Work over $\mathbb F_2$. We receive a list of squarefree quadratic or lower equations $q_i(x)=0$ on $X=\mathbb F_2^n$ and let $W$ be their linear span as Boolean functions. The following promise is recognizable by the algorithm below.

There exists a basis $u_1,\ldots,u_n$ of $X^*$ partitioned into $s\ge2$ blocks of sizes $t_a\ge2$. For every unordered pair $ij$ from different blocks there is one equation
$$
 (u_i(x)+a_{ij})(u_j(x)+b_{ij})=0,\qquad a_{ij},b_{ij}\in\mathbb F_2.
 \tag{1}
$$
Their span is $W$. The signs can vary on every edge. The input may hide the basis by any invertible affine change, since shifts are absorbed in the signs. Any full-span recombination of the equations, including redundancy, is permitted. Write $e=\sum_{a<b}t_at_b$.

**Claim.** Deterministic binary linear algebra and direct checks recover a presentation (1) in polynomial time, or reject this promise. From the recovered presentation a binary decision tree has at most $e+1$ terminal leaves, including contradictions. Surviving leaves give mutually disjoint affine spaces of solutions in the original coordinates. Thus counting, decision and lifting a witness are polynomial. If the input also supplies separately identified side equations, they may be restricted to these spaces. Affine side equations keep the polynomial bound. No separated side list is needed for (1).

On exactly this family, the verifier phase $P(x,y)=\sum_i y_i q_i(x)$ has fixed cubic index
$$
 \kappa=n-\max_a t_a.
$$
Three equal blocks of size $t$ already separate $2^{2t}$ parallel fibers from at most $3t^2+1$ adaptive leaves. The first number measures the size of a full partition by a common isotropic direction. It is no lower bound on arbitrary counting algorithms or on the number of nonzero summands.

#### Step 1. Recover the blocks with no coordinate search

For a row $q$ let $B_q(x,x')=q(x+x')+q(x)+q(x')+q(0)$. Let $U=B(W)\le\bigwedge^2 X^*$. Require that $W\to U$ is injective. Under (1) the distinct cross wedges are independent, so this requirement holds. Injectivity gives a unique inverse lift $F:U\to W$ by row reduction.

Use the natural pairing of alternating forms with bivectors and put $K=U^\perp\le\bigwedge^2 X$. In the unknown primal basis $X=\bigoplus_a X_a$ dual to the hidden blocks, $K=\bigoplus_a\bigwedge^2 X_a$. Compute the linear space
$$
 D=\{A\in\operatorname{End}(X):\delta_A K\subseteq K\},\qquad
 \delta_A(v\wedge w)=Av\wedge w+v\wedge Aw.
$$
This is a system of linear constraints on $n^2$ bits. For each basis element of $K$ its image must pair to zero with every basis element of $U$.

**Lemma.** Under the promise, $D=\bigoplus_a\operatorname{End}(X_a)$.

Block-diagonal maps preserve $K$ in the displayed sense. Conversely, take independent $v,w\in X_a$ and $b\ne a$. The component of $\delta_A(v\wedge w)$ in $X_b\otimes X_a$ is
$$
 (Av)_b\otimes w+(Aw)_b\otimes v=0.
$$
Independence forces both coefficients to vanish. Each nonzero $v$ admits such a partner precisely because $t_a\ge2$. Thus each $X_a$ is invariant.

Compute $Z=\{H\in D:HA=AH\text{ for all } A\in D\}$ by another linear solve. Commutation with matrix units forces a scalar on each block. Hence $Z$ consists of independently chosen binary scalars per block. Split $X$ by the kernels of $H$ and $H+I$ successively for basis elements of $Z$, intersecting with the current spaces. Only nonzero subspaces need be kept. Every split must preserve total dimension. Individual block projections lie in $Z$, so the final joint eigenspaces are exactly the hidden blocks. This finds the blocks without enumerating $2^s$ projections.

Dualize the concatenated primal bases to get the corresponding dual blocks $L_a\subseteq X^*$. Check the block sizes, $\dim U=e$, and membership of each cross wedge in $U$. The polar has now revealed the partition but permits arbitrary coordinate mixing inside it.

#### Step 2. Recover the signs and the remaining coordinates

For $u\in L_a$, $v\in L_b$ and $a\ne b$, compute
$$
 R(u,v)=F(u\wedge v)+uv.
$$
This is an affine function of the input, bilinear as a map of the two covectors. The product $uv$ is an actual Boolean product. Its diagonal terms reduce according to $x_i^2=x_i$. Project the linear part of $R(u,v)$ onto $L_a$ in the dual decomposition and call the resulting endomorphism of $u$ by $M_{a,v}$.

For hidden coordinate vectors $u_i\in L_a$, $u_j\in L_b$, oriented with $i$ first, equation (1) gives
$$
 R(u_i,u_j)=b_{ij}u_i+a_{ij}u_j+a_{ij}b_{ij}.
$$
Thus every $M_{a,v}$ is diagonal in the hidden coordinate basis by linearity in $v$. For each block jointly split by the two binary eigenvalues as in Step 1, testing a basis of every other block. These joint eigenspaces can still have dimension greater than one.

**Why an arbitrary basis in a repeated eigenspace works.** Fix a joint class $I$ in one block and $J$ in another. For fixed $j\in J$, the coefficient $b_{ij}$ is independent of $i\in I$ by the first block's eigenvalue condition. Similarly $a_{ij}$ is independent of $j\in J$. Write them as $b_j,a_i$, respectively, for this class pair. For $u=\sum_{i\in I}c_i u_i,\ v=\sum_{j\in J}d_j u_j$, bilinearity gives
$$
 F(u\wedge v)=\sum_{i,j}c_i d_j (u_i+a_i)(u_j+b_j)
            =\left(u+\sum_i c_i a_i\right)
             \left(v+\sum_j d_j b_j\right).
$$
Consequently an arbitrary basis in each joint class again gives (1). The constant term has to agree as well. It is independently checked.

Finally check the reconstructed basis is invertible and the recovered product rows span exactly $W$. These tests guarantee soundness even outside the promise. The preceding necessity arguments give completeness for the stated class. No claim about solvability follows from rejection. There are polynomially many linear systems in polynomial dimensions, with binary operations throughout. The largest unknown matrix in Steps 1 and 2 has $n^2$ entries. A naive solver suffices for the complexity assertion.

#### Step 3. Charge adaptive branches to equations that disappear

Each product forbids one bit pair $(1+a_{ij},1+b_{ij})$. Choose a pivot with an active edge. Split on its two values, propagate the forced opposite-end values whenever a forbidden bit is hit, and reject a branch on contradiction. A satisfied row disappears. Between remaining free vertices all original cross edges are still present.

For every vertex outside the pivot block the pivot has an incident constraint forcing that vertex in at least one child. Therefore a vertex outside the pivot block remains free in at most one child. Every edge has such an endpoint. An edge can consequently survive in at most one child, and pivot edges survive in neither. With contradictions charged zero residual edges,
$$
 e_{\rm left}+e_{\rm right}\le e_{\rm parent}-\deg(\text{pivot})<e_{\rm parent}.
$$
Induction bounds the number of leaves by $e+1$. With no edges, the free bits are unconstrained. A leaf with $f$ free bits contributes $2^f$, and fixing them arbitrarily gives a witness through the inverse basis. Different leaves have opposite assignments at their first diverging pivot. The answer adds with no overlap correction. As an independent local check, evaluating each original quadratic at a leaf's origin, its translated basis vectors and their translated pair sums certifies that it vanishes identically there.

For separated side constraints $r(x)=0$, restrict $r$ to each resulting affine map $x=b_\lambda+A_\lambda z$. The exact count is the sum of the residual counts over leaves. The prior quadratic-fiber method can therefore be applied only to these smaller systems. If each acquired residual index is at most $k$, exploitation costs at most $(e+1)2^k\operatorname{poly}(n+\text{input length})$, plus the cost of acquiring the residual certificates. This composition is useful even when the signed carrier describes only part of the source.

#### Why the old index stays large

Let $B$ be any subspace of inputs and multipliers on which the third difference of $P$ vanishes. Write $S$ for its input projection and $Y_0$ for its pure multiplier subspace. Inserting a pure multiplier and two arbitrary lifts shows that $Y_0$ annihilates the polar row restrictions to $S$. Thus
$$
 \operatorname{codim} B\ge n-\dim S+\dim (U|_{S\times S}).
$$
Choose $\dim S$ coordinate forms restricting to a basis. The edges among them have independent wedges, so the right side dominates the cost of taking every omitted vertex and one endpoint from each remaining edge. This is a vertex cover. Conversely fixing all inputs on any vertex cover kills the cubic part, yielding the matching upper bound. The largest independent set in a complete multipartite graph is a largest part. This proves the formula for $\kappa$, including arbitrary signs and row redundancy.

The consistently shifted family illustrates why simpler eliminations may fail. If every occurrence of a bit uses the same sign, translate those signs to zero. Solutions have support in at most one part. They contain zero and all unit vectors, so even the full vanishing ideal has no nonzero affine consequence. The common radical of all polar rows is also zero because every vertex has a neighbor. Yet direct counting gives
$$
 1+\sum_a(2^{t_a}-1).
$$
The repeated all-zero point is counted once. Replacing just one cross product by itself plus 1 preserves every polar and the index. It forces both endpoints to one, which forces every remaining bit to zero. This gives exactly one solution. Step 2's endomorphisms also remain unchanged, but the constant check fails on at least one recovered pair since the nonzero bilinear constant defect cannot vanish on all basis pairs. A polar alone cannot determine the answer.

#### A second verifier change through logical consequences

The same distinction applies before branching. For an equation span $W_0$ of degree at most two form
$$
 W_{j+1}=\left(W_j+\sum_i x_iW_j\right)\cap R_{\le2}
$$
in the Boolean algebra, where $R_{\le2}$ denotes degree at most two. Each new equation follows pointwise from the last span. Retaining $W_j$ makes the zero set identical. Combining before truncation allows cubic terms to cancel. The construction commutes with invertible affine input changes, since the multiplier space is the span of $1,x_1,\ldots,x_n$. It stabilizes after at most $1+n+\binom n2$ strict dimension increases. To discard rows, it suffices to prove they occur in this closure of the retained rows. This is an implication certificate, with no completeness claim.

For $x\to p\to y$, let the violation bit be $f(x,y)=x(1+y)$. The identity
$$
 f(x,y)=(1+y)f(x,p)+x f(p,y)
$$
proves the consequence in one round. Directed implication cycles then force equality of every pair by adding opposite implications, despite the independent initial edge polars for cycles of length at least three. An $n$-cycle has index $\lceil n/2\rceil$ by the same cover argument. Its solution space is one affine line.

For a hidden hub $p$ with all $x_i\to p$, $p\to y_j$ and $x_i\to y_j$ on two sides of size $t\ge2$, solve the linear conditions $H=\{h:h\wedge X^*\subseteq U\}$. Wedging against another vertex of either side forces every coefficient there to vanish, so $H$ is precisely the hub's covector line. Retain the rows whose polars vanish on $\ker H$. Independence of the edge wedges leaves exactly the star span, even after coordinate and row mixing. The transitive identity certifies the discarded cross rows. The index drops from $t+1$ to one and branching on the hub counts $2^t+2^t$ witnesses. This case uses a singleton block, deliberately outside the block-splitting theorem.

#### Reproduction and limits

Run `python -B check_verifier.py` with Python 3, or `lean formal/Verifier.lean` with Lean 4.19 and Std. The checker takes only equations and dimension into acquisition. The generator retains hidden information solely to compare answers. The receipts include all 256 signings on two blocks of two, 49 additional signed and 49 consistently shifted systems and 49 one-constant breakers. Small tests compare the complete lifted solution set with direct evaluation. The three larger tests check exact row spans, tree charges, disjointness and original equations on the affine cubes. The 24-bit example with three blocks of eight yields 766 solutions in 17 terminal leaves, against a fixed-index full partition of 65,536 fibers. The larger direct count for consistent shifts uses the displayed formula.

Verifier.lean proves the endpoint and edge exclusions, disjoint pivot count, abstract tree bound and transitive identity. The reconstruction, complexity arguments and large-instance checks have written proofs and executable tests. The auxiliary hub and cycle applications are paper derivations. This result covers a recognizable structured class. A general circuit-to-quadratic encoding need not have the required cross wedges, signed lifts or decreasing branch charge. The following extension also handles coordinate mixing that hides the distinction between inputs and Fourier multipliers.

#### Recovering the multiplier space from a scrambled cubic alone

There is a stronger input model for which the interface can still be found. Suppose only the polynomial $P:V\to\mathbb F_2$ of degree at most three is given, in arbitrary invertible affine coordinates mixing inputs and multipliers. In the hidden coordinates it is $y\cdot q(x)$. For this step we need only that the polar row space is the span of the coordinate wedges of a simple graph of minimum degree two. In particular all the multipartite systems above qualify. Dependent or affine rows are allowed in this step.

Write $T=\Delta^3 P$ for the alternating third difference and $M(v)=T(v,-,-)$. Form the row span $J$ of the Boolean polynomials in $v$
$$
 M_{ij}(v)M_{kl}(v)+M_{ik}(v)M_{jl}(v)+M_{il}(v)M_{jk}(v),
 \qquad i<j<k<l.
$$
These are order-four Pfaffians, reduced by $v_i^2=v_i$. Keep all **linear combinations** of degree at most one, computed by eliminating the quadratic columns first. Each polynomial has zero constant.

**Multiplier recovery lemma.** The common kernel of those linear rows is exactly the hidden multiplier direction space $Y$.

For fixed $v$, the four-vector Pfaffian expression is alternating multilinear in its four argument slots. For instance, setting two arguments equal kills one product and makes the other two cancel. Expanding by multilinearity therefore shows that the span is basis independent, including in characteristic two. This argument avoids dividing an exterior square by two. A translation of the phase leaves $T$ unchanged.

The space $Y$ is spanned by lifts of elementary edge polar rows and the kernel of the polar map on multipliers. On each such vector, $M(v)$ has rank two or zero, so all the Pfaffians vanish. Every **linear** consequence in $J$ thus annihilates all of $Y$. It is unnecessary and generally false that every quadratic Pfaffian vanishes on the full span of those vectors.

Conversely, for input $k$ choose distinct neighbors $i,j$, and pure multipliers $y_{ik},y_{jk}$ realizing the corresponding elementary polar rows. Insert the two input basis directions $e_i,e_j$ and these two multipliers into the four slots. The double-multiplier entry vanishes, the crossed entries vanish, and the two remaining entries are both $x_k(v)$. The Pfaffian is $x_k(v)^2=x_k(v)$. Thus every hidden input coordinate form occurs in the computed linear space, proving the reverse inclusion. The algorithm never has to guess the four special vectors used in this proof.

Choose any complement to $Y$ and a basis $y_j$ of $Y$. Verify the double multiplier differences vanish identically. They are affine and can be checked at zero and basis vectors. Then on the complement,
$$
 P(z+\sum_j c_jy_j)=P(z)+\sum_j c_j q'_j(z),\qquad
 q'_j(z)=\Delta_{y_j}P(z).
$$
The quotient input coordinates differ from the original ones by an invertible affine change, and the rows differ by an invertible linear change. Recover the signed system from these rows as above. Summing the multiplier bits gives
$$
 Z(P)=2^{\dim Y}\sum_{\lambda}\sum_{z\in A_\lambda}(-1)^{P(z)}
$$
on the disjoint satisfying leaves $A_\lambda$. In the promised presentation $P(z)=0$ wherever the rows vanish. Check this directly by evaluating at each leaf origin and translates by sums of one, two or three free basis vectors. These determine its cubic restriction. A failed sign check prevents interpreting the unsigned count as this phase sum. This distinction is essential because arbitrary changes of the phase below degree three can preserve $T$.

There are $\binom{\dim V}{4}$ rows of degree at most two. The procedure remains polynomial even with an evaluation oracle under a degree-three promise. In the absence of a degree bound, these sparse evaluations cannot certify an arbitrary function. The check in `hidden_phase.py` includes a redundant multiplier, translation and simultaneous mixing of all axes. At ambient dimensions 9, 12 and 19 it recovers multiplier dimensions 5, 7 and 13 and counts 4, 11 and 10 witnesses. Direct phase summation checks the first two cases. All three are checked against the original unmasked equations and the original multiplier subspace.

## SI.17 — Polynomial counting with arbitrary affine terms and missing relations

### A polynomial algorithm after individual factorization fails

Here the shared relation between the two children of a split pays for the entire search. The signed products of the preceding chapter can be destroyed by independent changes to any linear coefficients and constants. The counting algorithm still exists. This is the main strengthening over the fixed-index and signed-graph methods in this edition.

#### Exact claim

Let $X=\mathbb F_2^n$. Receive explicitly presented Boolean equations of degree at most two with span $W$ and alternating polar span $U$. Suppose in some unknown direct sum $X=\bigoplus_{a=1}^s X_a$,
$$U=\bigoplus_{a<b} X_a^*\wedge X_b^*.$$
The summands in the dual are understood via the direct sum. Equivalently the quadratic parts span every cross product and no independent within-part products in that frame. All affine terms are arbitrary. Additional affine equations, redundant rows, affine input scrambling and linear recombinations preserving the equation span are permitted. Singleton blocks are permitted. The zero polar case is affine.

**Theorem.** Recognition of this promise, exact counting, and witness extraction take deterministic polynomial time. There is an acquired disjoint union of affine solution spaces with at most
$$1+d^2\left(d-\max_a\dim(S\cap X_a)\right)\le1+n^3$$
terminal leaves including contradictions, where $S$ is the direction space after the initial affine equations and $d=\dim S$. For an inconsistent initial system the answer is obtained immediately. The bound counts leaves, not bit operations. Every node also requires polynomially many bit operations. No assumption on the signs or on individual factorability remains.

#### Acquisition including singleton blocks

Form $K=U^\perp$. The span $R$ of contractions of elements of $K$ with linear forms is the sum of all blocks of dimension at least two. Indeed a block of dimension one contributes no internal bivector, while every vector in a larger block occurs as a contraction of an internal wedge. Use a basis of $R$ to express $K\subseteq\bigwedge^2 R$. On $R$ apply the preceding endomorphism and center calculation. If $K=\bigwedge^2 R$ with $R\ne0$, use the single block $R$. Choose any complement to $R$ and divide its basis into singleton blocks. The identity $K=\bigoplus_a\bigwedge^2 X_a$ is unchanged by this choice. Check that identity by binary linear algebra, or check every required cross wedge and the dimension. Rejecting the promise gives no inconsistency verdict.

Gaussian elimination on $W$ gives a basis of the affine kernel of the polar map and a linear section of that map onto $U$. For every cross pair choose one lifted equation
$$u_i u_j=\ell_{ij}(x)$$
where $u_i$ are coordinates of the acquired dual frame and $\ell_{ij}$ is affine on **all** variables. Any two choices differ by an affine kernel equation. The lifted equations and the affine kernel span exactly $W$. This is why the construction works when the original equation labels are lost.

#### The relation that forces termination

At a node maintain a nonempty affine slice $b+S$ by linear algebra. Retain all the original tests for the final leaf. Set
$$d=\dim S,\quad k_a=\dim(S\cap X_a),\quad
 w=d-\max_a k_a=\min_a\dim\operatorname{proj}_{X/X_a} S,\qquad
 P=d^2w.$$
When $w=0$, all variation lies in one block. Products have at least one constant argument on this slice. Restrict every equation and solve a single affine system. An affine solution of dimension $f$ contributes $2^f$ witnesses. This handles $S=0$ too.

Otherwise choose a maximizing block $b_*$ and a coordinate $u_i$ outside it which varies on the slice. Such a coordinate exists since $w>0$. Write $a$ for its block. For each $c=0,1$ impose $u_i=c$ and **all** affine equations $c\,u_j=\ell_{ij}$ for $j$ outside $a$. These follow from the source on the chosen branch, so no solution is discarded. An inconsistent child has zero potential. In a consistent child the new direction space lies in $S\cap\ker u_i$.

For two consistent children, order their dimensions $d_0\ge d_1$, let $m=d-d_0\ge1$, and $j=\dim(S_0\cap S_1)$. Changing the order of children does not change the following argument. For $v$ in their intersection, subtract the two homogeneous direction equations for each cross row:
$$0\cdot u_l(v)=\ell_{il}^{\rm lin}(v)=1\cdot u_l(v).$$
Here the index on $u_l$ ranges over all coordinates outside $a$. The entire arbitrary affine tail has disappeared. Consequently
$$S_0\cap S_1\subseteq S\cap X_a,\qquad j\le k_a\le w.$$
The last inequality holds since $X_a$ is disjoint from $X_{b_*}$. By the dimension formula $d_0+d_1-j\le d-1$, whence $d_1\le m+j$ and $w_1\le d_1-j\le m$. Both $w_i\le w$ by projection away from $X_{b_*}$. These are joint constraints on the two branches. Simply knowing that each separately got smaller gives no polynomial tree size.

Now
$$d_1^2w_1\le d_0(m+w)\min(m,w)\le2d_0mw.$$
Combining with $d_0^2w_0\le d_0^2w$ proves
$$\boxed{P_0+P_1+m^2w\le(d_0+m)^2w=P.}$$
For a single consistent child use $d_1=w_1=0$ and the same inequality. If both fail, the parent potential is at least one. Each internal node consumes at least one unit. Summing cancels every internal child potential and bounds the number of internal nodes by the root potential. Hence the claimed leaf bound. The two branch sets are disjoint and exhaustive on the source solutions, so their counts add. All leaf restrictions, counts and witness maps are explicit. □

The three theorems in Debit.lean prove the joint numerical inequality and strict descent from the dimension hypotheses. The dimension argument, acquisition and full algorithm are written proofs. The Python implementation obtains $w$ by projection ranks, certifies the potential at every branch and checks vanishing on each nonempty affine output at its origin, basis translates and pair sums. For a Boolean quadratic these determine every coefficient in the free coordinates.

#### Where it goes further

**Fixed finite fields.** For $q>2$ use ordinary degree-two polynomials over $\mathbb F_q$, with squares retained. The promise on the homogeneous span is the span of the cross products. Recover the block algebra by solving
$$dQ_x(Ax)\in U\quad(Q\in U),$$
where membership is as a polynomial in $x$. On a vector supported in block $a$ the derivative of $x_i x_j$, $i$ in $a$, $j$ outside, restricts to $x_i(Ax)_j$. Its vanishing forces every off-block coefficient of $A$ to vanish. Conversely every block map preserves the span under this derivative. The center again recovers the blocks by simultaneous eigenspaces. The argument uses polynomial membership, valid also in extension fields of characteristic two. For $\mathbb F_2$ one needs the previous Boolean polar argument.

Split into $q$ values. The intersection statement for any two consistent children follows by dividing by the difference of the two values. Let $d_0$ be the largest remaining dimension. Each other child satisfies $d_iw_i\le2mw$ with $m=d-d_0$. With $s'=2(q-1)$,
$$\sum_i d_i^{s'} w_i\le d_0^{s'}w+2(q-1)d_0^{s'-1}mw\le d^{s'}w-m^{s'}w.$$
If all children are inconsistent charge one unit directly. Thus the same counting theorem holds in polynomial time for each fixed $q$, with at most $1+(q-1)n^{2q-1}$ terminal leaves. This extension is a written derivation. The implementation covers the binary case.

**Composition.** If the input contains a certified partition and the polar span merely contains every cross wedge, branch using chosen lifts as above. Even with arbitrary additional equations the tree still reduces the entire instance to polynomially many disjoint restrictions varying inside individual blocks. The remaining restrictions need their own solver. The stronger equality promise is what makes all terminal restrictions affine. The Pfaffian recovery from a cubic in the preceding chapter applies to arbitrary tails too when its minimum-degree and phase hypotheses hold. One must still check the phase vanishes on every surviving leaf to infer an unsigned count from a signed sum.

**A testable larger class.** With an explicit decomposition and spanning cross rows, iterate on a remaining block only when there is a newly certified decomposition for the restriction. For bounded recursion depth the product of polynomial tree bounds stays polynomial. Allowing input-dependent depth without a single shared budget restores the possibility of exponential growth. In particular, arbitrary hidden quadratic equations inside one part can encode a general verifier. Forcing all other parts to zero and adjoining every cross equation preserves that hard subsystem. This is a direct reason that containment alone cannot remove the last step.

#### Executed tests

The mixed tests in adaptive.py compare direct enumeration on 336 generated systems plus all 256 choices of two affine tails on a three-bit star. They cover singleton parts, arbitrary side rows, planted and unplanted perturbations, and redundant equations. Three 24-bit systems with parts $8,8,8$ start at potential $24^2\cdot16=9216$. The generated planted perturbation has one witness in four terminal leaves. The unplanted perturbation has none in four leaves. The unperturbed case has 766 witnesses in 17 leaves. These are structural counts, not a timing comparison. The program reports particular instances. The bound follows from the inequality for every node.

The broader algorithm is allowed a worse polynomial than the signed special case. Its gain is that even completely arbitrary lower terms cannot prevent tractability when the common polar span has the specified shape. This describes which information the proof can afford to forget.

#### Perturbing the hypothesis. Missing equations and a quantitative bound

The exact-span result still leaves a question about sensitivity. Delete independent equations, or recombine and then delete them, so that a pivot can be multiplied by only a subspace of the other coordinates. The following extension has a **supplied, checked decomposition**. One can always use the visible axes as singleton blocks, possibly at higher cost.

Assume that every polar row is supported on cross terms of this decomposition. For a frame coordinate $u_i$ in block $a$ acquire
$$C_i=\{v\in\bigoplus_{b\ne a}X_b^*:\ u_i\wedge v\in U\},\qquad
c=\max_i\operatorname{codim}_{\bigoplus_{b\ne a}X_b^*} C_i.$$
This is one binary linear system per coordinate, by pairing each wedge with a basis of $U^\perp$. It finds linear combinations of neighbors even when individual products cannot be recovered. Choose affine lifts for a basis of each $C_i$. Write $h=\max(0,c-1)$.

**Theorem.** Exact counting on this supplied frame takes at most $1+n^3$ coarse terminal leaves, each needing at most $2^{2h}$ affine solves, plus polynomial work per node and for acquisition. In particular $c\le1$ has the **same** cubic tree bound as complete coverage. The theorem yields a polynomial-time algorithm for $c=O(\log n)$ with a supplied or efficiently acquired frame. It requires no promise that isolated missing equations have a recognizable name.

**Proof.** Use the same pivot and only the acquired neighbor equations. If $w\le h$ or $d\le 2h$, stop. Split the affine slice into cosets of $S\cap X_{b_*}$. There are $2^w\le 2^{2h}$, each requiring only an affine solve. Otherwise put $D=d-2h$, $W'=w-h$ and charge $D^2 W'$.

For two consistent children, the common direction $J=S_0\cap S_1$ now projects outside $X_a$ into the annihilator of $C_i$, of dimension at most $c$. Thus $j=\dim J\le w+c$ and $\dim(J\cap X_a)\ge j-c$. Crucially the two directions both lie inside $S\cap\ker u_i$ of dimension $d-1$. Therefore
$$d_1\le m-1+j\le m+w+h,\qquad
w_1\le d_1-j+c\le m+h.$$
For any child that has not stopped, use $D_i=d_i-2h$, $W'_i=w_i-h$. Charge zero to stopped or inconsistent children. Equivalently take positive parts in both factors. With $D_0=(d_0-2h)_+$ and $m'=D-D_0$, if $D_0=0$ both child charges vanish. Otherwise $m'=m$. Then
$$D_1\le m'+W',\qquad W'_1\le m',\qquad W'_i\le W',\qquad D_1\le D_0.$$
These are exactly the hypotheses of the same checked potential inequality. One consistent child is easier and both inconsistent children cost zero. This proves the bound. □

For example, a complete bipartite interaction on two blocks of $t$ coordinates with a perfect matching deleted has **$t$ missing edges and $c=1$**. With zero affine terms the survivors either use one side only, or use the two endpoints of exactly one deleted edge. There are $2^{t+1}-1+t$ solutions. The solver missing.py checks 96 mixed small systems against enumeration and verifies this count at $t=4,8,12$. It returns 8,203 at $t=12$. The theorem allows arbitrary affine perturbation on the retained equations. The formula for the numerical count uses zero tails.

There is an additional frame-independent guarantee. In the singleton frame, if $U$ has codimension $r$ in the entire alternating space, then $c\le r$ because for each $i$ the obstruction is the image of $v\mapsto[u_i\wedge v]$ in the $r$-dimensional quotient. Hence logarithmic global codimension works immediately. Conversely the matching example shows that a much larger global deficiency can have tiny conditional deficiency. The relevant parameter measures missing relations *after fixing a pivot*.

#### Comparison to prior work and proof status

This is a direct algorithmic analysis of a restricted input class. Related finite-field algorithms include [Solving Polynomial Equations Over Finite Fields](https://arxiv.org/abs/2410.20162). The [OpenAI research announcement](https://openai.com/index/building-scientific-understanding-with-academic-communities/) and the [analysis of interpolation costs](https://arxiv.org/abs/2611.00517) concern different general running-time questions. Here the polynomial result follows only under the demonstrated structure. The [Waterloo description of 41 Lean statements](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf) explicitly separates those statements from proofs. The arithmetic, search and spectral conclusions above use none of them. No claim of priority or of a resolution of P versus NP follows from this comparison.

## SI.18 — Two link orientations and the Wilson transfer gap

### A finite inequality for the four-dimensional Wilson transfer operator

This result leaves the two-loop truncation of SI.10. It uses the full Wilson weight on a four-dimensional lattice with arbitrary spatial side length. Strong-coupling decay is classical. The purpose is to obtain explicit, easily checked constants from the relation between two kinds of influence, and to solve for the best exponent allowed by this particular comparison. No novelty claim is made. No continuum scaling result is assumed.

#### Statement

Take spatial slices $(\mathbb Z/L\mathbb Z)^3$, $L\ge3$, open time, one positively oriented $SU(2)$ link per edge and normalized Haar reference measure. The density is proportional to
$$\prod_p e^{\beta\chi(U_p)},\qquad \chi(U)=\tfrac12\operatorname{Re}\operatorname{Tr}U,\qquad \beta>0.$$
Each geometrical plaquette is counted once. Let $\mathcal T$ be the symmetric one-step transfer with half the spatial weight on each slice and the temporal links integrated. Denote the top eigenvalue by $\lambda_0$ and the top eigenfunction by $\phi_0>0$.

**Theorem.** Uniformly in $L$, if $0<\beta\le1/20$, then
$$\left\|\mathcal T/\lambda_0\big|_{\phi_0^\perp}\right\|\le\frac13.$$
Thus at lattice time spacing $a$, the logarithmic transfer Hamiltonian on the support of $\mathcal T$ has gap at least $(\log3)/a$. More generally, write $h=1/\tanh\beta$. If $h>18$ the same method gives
$$a\Delta_L\ \ge\ \operatorname{arcosh}\left(\frac{h^2-18h+48}{2(h+6)}\right).$$
The bound passes as a quadratic-form inequality to each reflected infinite-volume limit obtained from the stationary cylinders on the usual dense local physical domain, as detailed below.

#### 1. A measured one-link influence

Two probability densities whose log ratio has oscillation $\le4\beta$ have total variation distance at most $\tanh\beta$. For a proof let $r$ be the likelihood ratio with $m\le r\le M$, $\mathbf E r=1$. The secant of the convex function $(r-1)_+$ bounds its mean by $(M-1)(1-m)/(M-m)$. For fixed $M/m=D$ the maximum over $m\in[1/D,1]$ occurs at $m=D^{-1/2}$ and equals $(\sqrt D-1)/(\sqrt D+1)$. The constant case is immediate. Here $D\le e^{4\beta}$.

Changing one neighbor of a resampled link changes the log weight per shared plaquette by a function with values in $[-2\beta,2\beta]$. Normalization shifts this function by a constant. Telescoping over changed neighbors therefore bounds the probability of discrepancy in a maximal coupling by $\kappa=\tanh\beta$ times the number of changed neighbor incidences. The count includes multiplicity. This calculation also works for continuous links because one couples the common part of the two densities and uses the residual densities for the rest.

#### 2. A pair of inequalities in place of an infinite strip

Compare two finite strips with arbitrary different initial spatial slices. At the far end use the same free spatial boundary, with the full spatial weight there. There are two kinds of free links. A spatial link $S(t)$ lies at time $t$, a temporal link $T(t)$ goes from $t$ to $t+1$. A spatial link meets four spatial plaquettes and two temporal ones in the interior. A temporal link meets six temporal plaquettes. The incidences are

| Updated link | Neighboring spatial links | Neighboring temporal links |
|---|---|---|
| $S(t)$ | $12S(t)+S(t-1)+S(t+1)$ | $2T(t)+2T(t-1)$ |
| $T(t)$ | $6S(t)+6S(t+1)$ | $6T(t)$ |

Missing boundary plaquettes only delete terms. Try the positive profile $S(t)=z^{-t},\ T(t)=r z^{-t}$ with $z>1,r>0$. This is a supersolution exactly when
$$12+z+z^{-1}+2(1+z)r\le h,\qquad
6+6(1+z^{-1})/r\le h.$$
For $z=3,r=15/26$ the left sides are $778/39$ and $298/15$, both strictly below 20. Since $\kappa\le\beta$ this works over the stated interval.

To justify comparison without assuming a stationary optimal coupling, start with any coupling of the two Gibbs laws. Update a uniformly random free link in both systems with the coupling above. The marginals are unchanged. For $M$ free links, let $E$ be the maximum positive excess of the current disagreement probabilities over the proposed profile. The initial boundary has no excess. At a refreshed site the new excess is at most $18\kappa E$. Averaging over the chosen site gives a new maximum excess at most
$$\left(1-\frac{1-18\kappa}{M}\right)E.$$
This tends to zero under iteration. A union bound on the support of any bounded slice observable $f$ gives, for any strip length $N\ge n$,
$$|\mathbf E_x f(U_n)-\mathbf E_{x'} f(U_n)|\le
|\operatorname{supp}_{\rm links}(f)|\operatorname{osc}(f)\,z^{-n}.$$
One can always take the support size to be $3L^3$. No regularity under a Euclidean link metric is needed.

#### 3. Why this really constrains the spectrum

Let $M_s(x)$ be the positive square root of the spatial plaquette density on one slice. On the slice Hilbert space with Haar measure write
$$K(x,y)=\prod_e\exp(\beta\chi(x_e y_e^{-1})),\qquad
\mathcal T=M_s K \Pi M_s.$$
Here multiplication by $M_s$ is understood, $K$ denotes the integral kernel and $\Pi$ averages all vertex gauge transformations of a slice. This formula follows by reading the temporal links as independent changes of frame at the vertices of the next slice. The spatial weight is invariant. $K$ commutes with $\Pi$ by simultaneous frame invariance. Each single-link kernel is positive semidefinite because $\chi(xy^{-1})$ is the real unit-quaternion dot product and the exponential series has nonnegative tensor-power coefficients. Tensor products, the commuting projection and the sandwich preserve positivity. The actual averaged kernel is continuous and strictly positive pointwise on a compact space. It is compact as an integral operator.

For completeness the Rayleigh maximum is attained by compact self-adjointness, and replacing an eigenfunction by its absolute value cannot reduce it. Strict kernel positivity forces a real top eigenfunction to have one sign. Applying the operator makes it continuous and strictly positive with positive minimum. Orthogonality now excludes any other real top eigenfunction, and complexification gives simplicity. All nonzero eigenfunctions are continuous. Uniform convergence of $\lambda_0^{-k}\mathcal T^k M_s$ to a positive multiple of $\phi_0$ follows from spectral convergence in $L^2$ followed by one smoothing step. This step needs only simplicity at fixed $L$.

For the strip the conditional expectation at time $n$ is
$$\frac{\mathcal T^n(f\,\mathcal T^{N-n}M_s)(x)}{\mathcal T^N M_s(x)}.$$
The final $M_s$ restores the other half of the free-end weight. Away from the initial boundary, letting $N\to\infty$ at fixed $L,n$ gives the Markov evolution
$$P^n f(x)=\frac{\mathcal T^n(f\phi_0)(x)}{\lambda_0^n\phi_0(x)}.$$
For a nonconstant eigenfunction ratio $f=\phi_j/\phi_0$, $P^n f=(\lambda_j/\lambda_0)^n f$. The comparison gives
$$|\lambda_j/\lambda_0|^n\operatorname{osc} f \le 3L^3 z^{-n}\operatorname{osc} f.$$
Cancel the positive oscillation, take $n$th roots and let $n\to\infty$ **first**. The volume prefactor disappears for every $L$. The compact spectrum supplies the operator norm. This is a physical transfer bound, distinct from a statement about the auxiliary resampling time.

#### 4. The optimal exponent of the two-variable comparison

Eliminate $r$ between the two inequalities. For $h>18$ the second requires $r\ge6(1+1/z)/(h-6)$. Substituting this minimum into the first shows feasibility iff
$$(h+6)(z+z^{-1})\le h^2-18h+48.$$
The right side exceeds $2(h+6)$ iff $h>18$ in this range, by the factorization $(h-18)(h-2)$. The optimal $z$ gives the stated inverse hyperbolic cosine. At $h=20$ the scalar unweighted comparison would provide $z=20/18$. Retaining the relative influence of the two orientations allows $z+1/z=44/13$, so even $z=3$ is conservative. The positive vector here is exactly an eigenvector of a two-by-two weighted neighbor matrix at equality. It measures how a perturbation can reproduce itself across types at a given exponential rate.

The use of $18$ is specific to an absolute, unsigned, per-incidence bound. For a proposed sharper reduction one should first show which incoming changes can be realized simultaneously on a gauge orbit. Merely transforming coordinates and retaining these same absolute comparisons cannot improve the optimized inequalities. Failure at $18\tanh\beta\ge1$ says nothing about absence of a physical gap.

#### 5. The discrete, continuous and infinite operations

For any centered vector the spectral theorem gives $\|P^n\|\le z^{-n}$ on the centered space in $L^2(\phi_0^2dx)$ with normalized $\phi_0$. Conversely a bound on all scalar autocorrelations with a common exponential rate on a dense subspace implies the support bound by positivity of spectral measures. Indeed positive mass on $[z^{-1}+\epsilon,1]$ forces faster growth of the ratio of the moments to $z^{-n}$ than any fixed prefactor. This argument permits observable-dependent constants.

For infinite spatial volume take local positive-time gauge observables with finitely many time slices in the stationary reflected construction. Conditional on slice zero their conditional expectations are slice vectors, by the Markov property. Reflection pairs are the $L^2$ inner products of these vectors by conditional independence of the two halves, and a one-step translation inserts $P$. Centering subtracts the vacuum component. Thus the inequalities
$$0\le\langle F,P F\rangle_{\rm centered}\le z^{-1}\langle F,F\rangle_{\rm centered}$$
are inequalities of finite collections of local correlation functions for each such $F$. Pass along any common local limit, quotient null vectors, and complete. Positivity and the upper bound give a bounded self-adjoint operator by polarization and continuity. This proves the same bound in the limiting reflected space generated by those observables. It does not identify different limit theories. On the orthogonal complement of the kernel set $H=-a^{-1}\log P$. The spectral calculus defines the continuous semigroup $P^{t/a}=e^{-tH}$ there, with centered norm at most $e^{-t\log(z)/a}$. A zero transfer eigenvalue is removed before taking the logarithm. It is **not** a zero energy.

Changing from integer to real time by this operation is exact. Taking physical lattice spacing to zero while following a running coupling is a different limit. The present interval is at strong bare coupling and admits an Abelian analogue. It does not reach the four-dimensional non-Abelian continuum problem. A useful target for that limit would be a certified decay factor $z(a)$ with $\liminf a^{-1}\log z(a)>0$ on the correct trajectory, with a dense set of renormalized fields and controlled limiting correlations. Holding $z=3$ along the whole trajectory is much stronger than needed and would typically have the wrong physical scale.

Background includes [Osterwalder and Seiler, Gauge field theories on a lattice](https://doi.org/10.1016/0003-4916(78)90039-8) and [Shen, Zhu and Zhu on stochastic lattice Yang–Mills](https://arxiv.org/abs/2204.12737). The certificate here follows directly from the displayed normalization, with the geometry checked separately by enumerating oriented links and plaquettes. The Lean proofs cover the cleared integer inequalities. The coupling, compact spectral and limiting steps are written mathematics.

## SI.19 — Compatible escape flows and the integer limit

### Escape through increasing integer ceilings

#### A quadratic criterion for the fair odd $3n\pm1$ process

I use the independent fair signs in [Althöfer’s Prize 0](https://althofer.de/collatz-prizes.html). The results below concern that stochastic problem. The key distinction is between optimizing a finite set of exits separately and making those choices consistent across all ceilings. At the actual source 3 the exact normalized exits above 37 and 55 already fail the latter test.

The main results are an exact quadratic minimum for the escape probability, a lower bound that charges mismatched successive exit distributions, and an example where this charge detects absorption even though the separate lower bounds sum to a finite number. The universal stochastic Collatz assertion remains open in this calculation.

##### 1. Finite acquisition and the harmonic receiver

Let $N_{t+1}=\operatorname{odd}(3N_t\pm1)$ start at a fixed odd $n>1$, with $\operatorname{odd}$ removing all factors of two. The state 1 absorbs. For $x>1$ one branch strictly decreases $x$, while the other increases it to $u(x)=(3x-\epsilon(x))/2$, with $\epsilon(x)=\pm1$ the representative modulo 4. The increasing map $u$ is strictly increasing in the odd input since
$u(4v+1)=6v+1,\ u(4v+3)=6v+5$.

Choose odd ceilings $B_1\ge n,\ B_{j+1}\ge u(B_j)$. Start with $E_0=\{n\}$. At stage $j$ record the first exit above $B_{j+1}$ or absorption at 1. The reachable nonabsorbed exits form $E_{j+1}$. Every stage starts below or at its next ceiling. Let $T_j(x,y)$ be its actual successful exit probability. Write $p_j(x)=\sum_y T_j(x,y)$, $q_j=1-p_j$. Both are strictly positive because all increasing and all decreasing words have positive probability. Repeated decreasing choices also prove that each individual finite box terminates almost surely, by a geometric bound on blocks of $B_{j+1}$ steps.

These probabilities are rational. For each exit label set its boundary value to 1 and the other boundary values to 0. At every interior odd $x>1$ enforce twice its value equal to the sum at its two actual successors. Almost-sure termination proves uniqueness. The computation includes all interior returns and ties. In the accompanying program a Schur update inserts the newly largest state, summing its exact returns with pivot $2-r\ge1$ where $r$ is the conditional lower-box return probability following its decreasing edge. The program checks the resulting tables against the original sign equations. Direct acquisition can take polynomial work in the ceiling and exponential work in its bit length.

Use unnormalized forward mass
$$
 a_0(n)=1,\quad a_{j+1}=a_jT_j,\quad
 c_j(x,y)=a_j(x)T_j(x,y),\quad P_j=\sum_x a_j(x).
$$
Only positive entries of $a,c$ are retained in sums with denominators. Then $P_j\downarrow e(n)$, the probability of never reaching 1. A surviving path confined to any fixed box has probability zero. If $h_j(x)$ is the eventual escape probability from a current port, $h_j=T_jh_{j+1}$. This is the greatest solution in $[0,1]$, by iterating any such solution to a finite ceiling and comparing to the terminal constant 1. In physical time the same solution is the bounded fixed point of the original killed transition. On a countable state space normalization by $e(n)>0$ fixes the value at the initial source. It makes no assertion of square summability against counting measure.

##### 2. An exact certificate in either direction

A unit flow has nonnegative edge masses $F_j(x,y)$ on the supported edges, row sums $J_j(x)$, and column sums $J_{j+1}(y)$. It starts with $J_0(n)=1$. All layers carry total mass one. Define
$$
 L_j=\sum_{xy}\frac{(F_j(x,y)-J_j(x)T_j(x,y))^2}{c_j(x,y)}
       +\sum_x q_j(x)\frac{J_j(x)^2}{a_j(x)}.
\tag{1}
$$
The second term charges a flow which avoids absorption. Define its reverse discrepancy by
$$
 R_j=\sum_{xy}\frac{(F_j(x,y)-J_{j+1}(y)c_j(x,y)/a_{j+1}(y))^2}{c_j(x,y)} .
$$
The reverse conditional comes from the original source mass. Keeping both endpoints is essential.

**Theorem.** For every unit flow through $m$ stages,
$$
 \boxed{\sum_{j<m}L_j=P_m^{-1}-1+
 \sum_y\frac{(J_m(y)-a_m(y)/P_m)^2}{a_m(y)}
 +\sum_{j<m}R_j.}
\tag{2}
$$
The minimum is $P_m^{-1}-1$. On the infinite sequence,
$$
 \boxed{\min_F\sum_{j\ge0}L_j=e(n)^{-1}-1}
 \qquad (1/0=+\infty).
\tag{3}
$$
Consequently an explicit compatible flow of cost at most $C$ proves escape probability at least $1/(1+C)$. A divergent lower bound on every unit flow proves absorption at that source.

*Proof.* Put $\Phi_j=\sum_x J_j(x)^2/a_j(x)$. Expanding (1) gives $L_j=\sum F_j^2/c_j-\Phi_j$. Expanding the reverse square gives $R_j=\sum F_j^2/c_j-\Phi_{j+1}$. Telescope and complete the terminal square around $a_m/P_m$ to obtain (2). The minimizing terminal marginal is $a_m/P_m$. Propagating it backwards by the stated reverse conditional gives a flow with zero reverse discrepancy.

Every infinite flow restricts to each finite horizon, giving the lower bound in (3). When $e(n)>0$, the actual harmonic solution yields
$$
 J_j(x)=a_j(x)h_j(x)/e(n),\quad
 F_j(x,y)=c_j(x,y)h_{j+1}(y)/e(n).
\tag{4}
$$
The harmonic equation gives its row sums and the actual source recursion gives its column sums. All reverse discrepancies vanish and
$\Phi_m=\sum a_m h_m^2/e(n)^2\le\sum a_m h_m/e(n)^2=1/e(n)$.
This proves the matching upper bound. If $e(n)=0$, the finite lower bounds diverge. The finite-energy minimizer when it exists is unique because (1) is strictly convex on differences of flows, using $q_j>0$. In particular the optimal forward law is the Doob transform by $h$. No knowledge of $h$ is needed to verify a proposed flow and a summable cost bound. ∎

Equation (2) separates a loss due to changing the terminal distribution from a loss due to changing the predecessors of a merged state. A sequence of optimizers chosen independently need not have consistent marginals. Nevertheless a common bound on the minima supplies an infinite flow, either by (3) or by diagonal compactness on the finite edge sets.

##### 3. The obstruction is attained on actual integers

Start at 3. Above 37 the successful unnormalized exits at 43 and 55 each have mass $1/74$. Thus each has normalized mass $1/2$. Above 55 the successful unnormalized mass is $345/18692$, of which $129/18692$ exits at 65. The normalized share of 65 is $43/115$.

From 43 the two actual children are 1 and 65. Every successful passage from 43 across 55 must end at 65. Thus **no coupling on the actual support** can carry the two independently normalized marginals. The missing capacity is
$$
 \tfrac12-\tfrac{43}{115}=\tfrac{29}{230}.
$$
If fraction $d$ of the first mass is allowed to die, then
$1/2\le d+(1-d)\,43/115$, forcing $d\ge29/144$. This is a finite compulsory loss. It says nothing alone about infinitely many later losses. The general support test is
$\pi_j(A)\le d+(1-d)\pi_{j+1}(N(A))$
for $\pi_j=a_j/P_j$ and any set of entrance ports $A$ with supported successful neighbors $N(A)$.

##### 4. Charging incompatibility across two layers

Define
$$
 K_j(x,y)=T_j(x,y)/p_j(x),\quad g_j(x)=a_j(x)p_j(x)/q_j(x),
 \quad G_j=\sum_xg_j(x),\quad d_j=g_j/G_j .
$$
Here $d_j$ is the unconstrained optimal *entrance* distribution for a single layer. It usually differs from the normalized forward distribution. Completing squares first in each row and then in the entrance mass gives
$$
 L_j=\frac1{G_j}+A_j+C_j,\quad
 A_j=\sum_x\frac{(J_j(x)-d_j(x))^2}{g_j(x)},\quad
 C_j=\sum_{xy}\frac{(F_j(x,y)-J_j(x)K_j(x,y))^2}{c_j(x,y)}.
\tag{5}
$$
Indeed the residual in the last sum has zero row sum. The remaining row cost is $J_j(x)^2/g_j(x)$.

For any real probe $f$ on $E_{j+1}$ let $v=K_j f$ and put
$$
 M_j(f)=d_{j+1}f-d_jv,\qquad
 D_j(f)=G_{j+1}\operatorname{Var}_{d_{j+1}}f+
 G_j\operatorname{Var}_{d_j}v+
 \sum_{xy}c_j(x,y)(f(y)-v(x))^2 .
$$
Then
$$
 \boxed{A_j+C_j+A_{j+1}\ge M_j(f)^2/D_j(f).}
\tag{6}
$$
Assign the ratio zero when the denominator vanishes. To prove it, write the mismatch as
$$
 (d_{j+1}-J_{j+1})f
 +(J_j-d_j)v+\sum_{xy}(F_j-J_jK_j)(x,y)(f(y)-v(x)).
$$
In the first two terms subtract their respective means under $d_{j+1},d_j$, since the signed coefficients sum to zero. One weighted Cauchy–Schwarz inequality gives (6), including the zero-denominator case. Centering the probes removes the large scale attached to a nearly deterministic port.

Let $S$ be a set of pairwise nonadjacent layer indices. Summing (5)–(6) uses no square twice:
$$
 \frac1{e(n)}-1 \ \ge\
 \sum_{j\ge0}\frac1{G_j}+
 \sum_{j\in S}\frac{M_j(f_j)^2}{D_j(f_j)} .
\tag{7}
$$
Each term is acquired from finite boxes. For an upper certificate, recursively send $F_j=J_jK_j$. Its entire cost is
$\sum_{j,x}J_j(x)^2/g_j(x)$. Any finite bound on this series is sufficient for positive escape. Other flows are allowed. Failing this particular test proves nothing about the minimum.

**A further finite optimization.** For a layer, computing the best probe is a positive semidefinite linear solve. In coordinates write $D=f^\top Bf,\ M=m^\top f$. Equation (6) implies $m\perp\ker B$. Solve $Bw=m$ on any complement. Weighted Cauchy–Schwarz gives the exact supremum $m^\top w$, attained by $w$ when nonzero. The coefficients are rational. The script polarizes $D$ on indicator vectors, solves the system and checks its action on all coordinate directions. For the best disjoint pairing, either omit the last pair or take its contribution plus the optimum ending two indices earlier. This recurrence is exact by disjointness.

##### 5. Strict improvement and finite measurements

Here is a comparison where the extra term changes what is provable. A root dies with probability $1/2$ and sends $1/4$ to each of two lanes. Subsequent survivors stay in their own lane. At stage $j\ge1$ the lane of parity $j\bmod 2$ dies with probability $4^{-j}$, the other with probability $1/2$. This is an auxiliary chain.

Both incoming masses are of order $2^{-j/2}$. The product of all favorable survival factors is bounded below by $1-\sum_{j\ge1}4^{-j}=2/3$. Thus the favored conductance $g_j$ has order $2^{3j/2}$ and the other has order $2^{-j/2}$. The separate sum $\sum 1/G_j$ is finite. The optimal entrance puts mass $1-O(4^{-j})$ on the favored lane, alternating every step. For the fixed indicator of one lane, $|M_j|\to1$. The last term of $D_j$ vanishes because $K_j$ preserves the lane, and each centered term is $g_{\rm good}g_{\rm bad}/G=O(2^{-j/2})$. Hence the additional terms of (7) diverge even on alternate layers. The compatibility test proves absorption where the separate bound is inconclusive.

The following numbers are rounded from rational calculations. The first run used caps $3,5,7,11,17,25,37,55,83,125$. The second included the root and 16 lane stages.

| Finite process | Separate floor | Indicator probes, alternate pairs | Optimized probes and pairing | Exact minimum | Cost of local row normalization |
|---|---:|---:|---:|---:|---:|
| Fair signs from 3 | 101.6984 | 109.7344 | 110.8289 | 115.9023 | 121.1005 |
| Alternating lanes | 2.7511 | 611.7248 | 611.7248 | 611.7675 | 620.3218 |

The first line concerns escape past 125 before absorption. For Prize 0 the outstanding task is to prove divergence on the actual integer chain for every source, or exhibit a finite-cost compatible flow from some source. The real example proves a nonzero cost of incompatible finite choices. The auxiliary example proves a strict improvement in the analytical criterion.

Run **python3 flow.py** for the exact arithmetic in the output and evidence/replay.json. Run **lean formal/PortFlow.lean** under Lean 4.19 for the seven theorems listed in evidence/lean_receipt.json. The Lean file proves the scaled telescope, a consequence for its slack, verifies four concrete finite Bellman tables and the reported ratios by kernel reduction, and proves the support contradiction and compulsory-loss inequality. Finite-box uniqueness, the variational principles and the divergence example are written proofs. There is no claim of a universal formalized absorption theorem.

#### A deterministic countertest from the same integer grammar

The previous energy proof concerns independent random signs. For the ordinary positive Collatz map, take the accelerated odd step $T(n)=\operatorname{odd}(3n+1)$. A different finite-versus-infinite issue appears. If $n+1=2^r u$ with $u$ odd and $r\ge2$, then
$$T^j(n)=3^j2^{r-j}u-1 \qquad (0\le j\le r-1).$$
Indeed as long as the exponent before the step is at least two, $3n+1$ has valuation exactly one. Each step strictly increases. The next odd state after this run is
$$T^r(n)=\operatorname{odd}(3^r u-1).$$
The output immediately before the last step is $2\cdot3^{r-1}u-1$, which proves the formula by substitution. The unrestricted $r$ poses no cost for deriving it.

**Exclusion.** No potential $V(n)=c\log(n+1)+b(n)$ with $c>0$ and uniformly bounded $b$ can be nonincreasing along every accelerated step above a fixed threshold. Its net rise over the displayed run is at least $c(r-1)\log(3/2)-2\|b\|_\infty$, eventually positive. The same argument excludes a rule that at every sufficiently large odd input can always find some nonincreasing step length between 1 and a fixed $k$. Concatenate those chosen lengths while the cumulative length is at most $r-1-k$. The resulting time exceeds $r-1-k$ and stays within the increasing run. Thus adjusting by a bounded residue table and waiting a uniformly bounded time cannot yield this proof.

**A consequence of changing the stopping event.** For any integer $s\ge1$,
$$v_2(3^r u-1)\ge s\quad\Longleftrightarrow\quad u\equiv3^{-r}\pmod{2^s}.$$
Exactly one of the $2^{s-1}$ odd residues qualifies. Therefore a long initial upward run followed by a compensating valuation puts the source simultaneously in a dyadic prefix and a translated congruence on its odd quotient. There is no independence assumption. The limiting all-ones prefix is $-1\in\mathbb Z_2$, outside the positive integers. A compactification can contain a persistent growing pattern that no positive integer realizes forever. Treating it as a divergent positive orbit would be precisely the error identified in SI.13. This exclusion leaves unbounded stopping rules and unbounded corrections available. It supplies neither ordinary Collatz convergence nor a counterexample.

#### Synthesis across the experiments

| Asked-for consequence | Relation that survives re-representation | What closes the proof | Cost or outstanding obligation |
|---|---|---|---|
| Exact zero from observations | A common prefix admitting opposing values | Separation of the two closed images | Effective separation or a certified structural rule |
| Integer law | Projected kernel across precision levels | Largest Smith valuation at each base prime | Fresh source digits, or a nonunit pivot exposing a factor |
| SAT and counts | Shared directions of children after a pivot | Their intersection is trapped in a block up to a measured defect | Acquire a frame with low conditional deficiency or find a different reduction |
| Gauge transfer | Relative amplitudes on spatial and temporal links | A positive profile dominates every incidence and transfers to spectral support | Weak-coupling estimates on a continuum trajectory |
| Random integer escape | Agreement of incoming and outgoing layer laws | A compatible flow with summable energy, or divergence of every such cost | Bound the actual infinite sequence |
| Santa and circuit minima | Same interface state in both partial witnesses | Minimize joined costs and certify a realizable lift | A local minimum need not give the global portfolio optimum |

The transferable proof pattern is to specify the pairing, derive relations on the unresolved alternatives, and give either an invariant that reproduces an ambiguity or a quantitative bound on its survival. A fixed point is one expression of self-consistency. A positive eigenvector is a linear, ordered special case. Treating them as identical without an intertwining map would erase the essential distinction between a finite decision tree, a spectral gap and a complexity bound.
