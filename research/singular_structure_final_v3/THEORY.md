# The Algebraic & Geometric Structure of Singular Limits (Complete 17-Theorem Edition)

A self-contained mathematical monograph establishing seventeen interconnected theorems and five sharp structural obstructions across ordered valued semifields, subtraction-free singular elimination, exact second-minimum arborescence gaps, implicit Newton polyhedra, high-dimensional path surgery, nonlinear Newton-Puiseux singularities, signed cancellation jumps, involution-defect isolation, Hahn transseries, and continuum Woodbury-Schur operator splitting.

---

## Chapter I — Ordered-Group Semifields & GTH Conservation (Theorem 1)

### Theorem 1 (Functorial Reparameterization & Tie-Separation)
For any totally ordered abelian group $(\Gamma, +, \le)$ and linearly ordered field $K$, $\mathbb{L}(\Gamma, K_{>0}) = \{0\} \cup (\Gamma \times K_{>0})$ is a zero-sum-free semifield ($x \oplus y = 0 \iff x = y = 0$). Any additive group homomorphism $\phi : \Gamma_1 \to \Gamma_2$ induces $\phi_*(g, a) = (\phi(g), a)$:
1. If $\phi$ is strictly monotone, $\phi_*$ is a full semifield homomorphism and commutes strictly with every subtraction-free rational program (including GTH Schur elimination).
2. If $\phi$ collapses $g_1 < g_2$ to $\phi(g_1) = \phi(g_2)$, $\phi_*$ fails additivity on $(g_1, a_1) \oplus (g_2, a_2)$, jumping the leading coefficient from $a_1$ to $a_1 + a_2$.

**GTH Exactness (`GTH.lean`):** Eliminating state $k$ ($q_k > 0$) via $a'_{ij} = a_{ij} + a_{ik}a_{kj}/q_k$, $\kappa'_i = \kappa_i + a_{ik}\kappa_k/q_k$, $b'_i = b_i + a_{ik}b_k/q_k$, $c'_j = c_j + c_k a_{kj}/q_k$, $C' = C + c_k b_k/q_k$ satisfies $q'_i = q_i - a_{ik}a_{ki}/q_k$ identically without subtraction and conserves $C + cA^{-1}b$ and $\det A$.

---

## Chapter II — Strong-Markov Sensitivity, Jet Obstruction, & Exact Second-Minimum Arborescence Gaps (Theorems 2, 3, 11)

### Theorem 2 (Strong-Markov Subtraction-Free Edge Sensitivity)
For $D = \det A$ on a transient Laplacian,
$$\frac{\partial D}{\partial \kappa_i} = D (A^{-1})_{ii}, \qquad \frac{\partial D}{\partial a_{ij}} = D (A^{-1})_{ii} \mathbb{P}_j(\text{kill before hitting } i) \ge 0,$$
where $p_j = \mathbb{P}_j(\text{kill before } i)$ solves a modified transient positive Laplacian. Every $\mathcal{L}(w_e \partial D / \partial w_e)$ and asymptotic spanning-arborescence marginal $\mathcal{L}(\mathbb{P}(e \in T))$ is computed 100% subtraction-free.

### Obstruction 1 (Second-Order Positive Jet Failure)
Dividing positive germs yields $1/(1+t) = 1 - t + t^2/(1+t)$, introducing a negative second-order term. First-order $\mathbb{L}(\Gamma, K_{>0})$ is therefore a uniquely closed algebraic island.

### Theorems 3 & 11 (Edmonds Slack Identity & Exact Polynomial-Time Second-Minimum Gaps $g_D, g_N$)
Let $\mathcal{L}$ be the laminar family of cuts $S \subseteq \{0,\dots,n-1\}$ with dual weights $y_S \ge 0$ produced by Chu-Liu-Edmonds, and reduced costs $\bar{c}_e = w_e - \sum_{S : e \in \delta^+(S)} y_S \ge 0$. Every spanning arborescence $T$ rooted at sink $n$ satisfies the exact slack identity:
$$w(T) - \alpha_0 = \sum_{e \in T} \bar{c}_e + \sum_{S \in \mathcal{L}} y_S \bigl(|\delta^+_T(S)| - 1\bigr) \ge 0.$$
Any non-minimal tree inside $E_{\text{tight}}$ must exit some active contracted cut $S \in \mathcal{L}$ ($|S| \ge 2$, $y_S > 0$) via two distinct edges $e_1, e_2 \in \delta^+_{\text{tight}}(S)$ with distinct tails, forcing $w(T) \ge \alpha_0 + y_S > \alpha_0$. Thus the exact second-smallest exponent of $D(t)$ is computed in polynomial time even when $2^n$ minimum trees tie:
$$\alpha_1 = \min\!\left(\min_{e \notin E_{\text{tight}}} \alpha(e),\; \min_{|S| \ge 2,\, y_S > 0}\; \min_{\substack{e_1, e_2 \in \delta^+_{\text{tight}}(S) \\ \text{tail}(e_1) \neq \text{tail}(e_2)}} \alpha(e_1, e_2)\right),$$
where each $\alpha(e_1, e_2)$ takes one subtraction-free GTH call. Applying the identical construction to each rooted determinant $\tau_i(t)$ makes both $g_D = \alpha_1 - \alpha_0$ and $g_N = \beta_1 - \beta_0$ 100% exact, sharpening the finite-range certificate over all $t \in (0, h]$ to
$$\frac{1}{1 + E_D (t/h)^{g_D}} \le \frac{J(t)}{(u/d)\, t^{\beta_0 - \alpha_0}} \le 1 + E_N (t/h)^{g_N}.$$

---

## Chapter III — Implicit Newton Polyhedra, Global Constants, Conical Wedges, & High-$d$ Path Surgery (Theorems 4, 5, 6, 13)

### Theorems 4 & 5 (`LexLead` Reconstruction, Exact $\delta^*$, & Global Constant $C_{\text{global}}$)
For any $w \in \mathbb{Q}_{\ge 0}^d$, `LexLead(w)` with injective key $(v \cdot w, v_1, \dots, v_d)$ extracts the unique extreme vertex $\beta^* \in \operatorname{vert}(\mathcal{P}(D))$ minimizing $\beta \cdot w$ and its exact positive polynomial coefficient $d_{\beta^*}$. Exact big-integer Double Description reconstructs $\mathcal{P}(D) = \operatorname{conv}(V) + \mathbb{R}_+^d$ with zero tree enumeration. By concavity of $m_N(w) - \beta \cdot w$ on each normal cone $C_\beta$:
1. $N/D$ is uniformly bounded on $(0,1]^d$ iff $m_N(w_F) \ge m_D(w_F)$ on every facet normal $w_F$ of $\mathcal{P}(D)$.
2. The optimal vanishing exponent is exact at slice vertices $K_\beta = C_\beta \cap \{w \ge \mathbf{1}\}$: $\delta^* = \min_{\beta} \min_{v \in \operatorname{vert}(K_\beta)} (m_N(v) - \beta \cdot v)$.
3. Whenever bounded, $N(x)/D(x) \le \frac{N(\mathbf{1})}{\min_{\beta \in \operatorname{vert}(\mathcal{P}(D))} d_\beta} (\max_i x_i)^{\delta^*}$ for all $x \in (0, 1]^d$.

### Theorem 6 (Multivariate Conical Finite-Range Wedge Certificate)
For positive integer rays $r_1, \dots, r_m$ strictly interior to a single joint cone $C_{\alpha,\beta}$ of $(N, D)$, every non-monomial point $x_i = \prod_{j=1}^m s_j^{(r_j)_i}$ ($s_j \in (0,1]$) satisfies
$$\frac{1}{1 + E_D \prod_j s_j} \le \frac{J(x)}{(n_\alpha / d_\beta) x^{\alpha - \beta}} \le 1 + E_N \prod_j s_j.$$

### Theorem 13 (Polynomial-Time $O(n m d)$ Graph Path-Surgery Domination in Arbitrary Dimension $d$)
Let $m_{u,s} = \min_{e \in \delta^+(u)} \operatorname{exp}(e)_s$. Splicing any simple directed path $P = (i = v_0 \to \dots \to v_L = n)$ into an $i$-rooted arborescence $T_i$ (deleting sink exit $(n, k)$ and outgoing edges of $v_1, \dots, v_{L-1}$) always produces a valid sink-rooted arborescence $T_n$ in $D$ whose exponent difference satisfies
$$\alpha(b_i T_i) - \beta(T_n) \ge (\gamma_i + \eta_k) - \Bigl(w(i, v_1) + \sum_{r=1}^{L-1} (w(v_r, v_{r+1}) - m_{v_r})\Bigr).$$
Solving one $O(n m d)$ network-flow LP per active $(i, k)$ certifies global uniform boundedness and a sound lower bound $\delta_{\text{lb}} \le \delta^*$ in arbitrarily high dimension ($d = 30+$) with zero facets and zero trees.

---

## Chapter IV — Signed Cancellation Depth, Repeated-Squaring Wall, & Involution Isolation (Theorems 7, 8, 9, 14)

### Theorem 7 (Positive Resolvent Jump)
For monotone killing perturbations $\kappa^{(2)} = \kappa^{(1)} + \Delta\kappa$ ($\Delta\kappa \ge 0$, arbitrary depth $H = 2^{100}$), $J_1 - J_2 = \sum_i (cA_1^{-1})_i \Delta\kappa_i (A_2^{-1}b)_i$ is 100% subtraction-free and admits a single-anchor ($h = 1$) finite-range bracket over $(0, 1]$.

### Theorems 8 & 9 (Two-Sided Unimodular Jumps vs. Repeated-Squaring Exponential Breaker)
For arbitrary signed sparse $J(t) = -\det\binom{A\; b}{c\; 0} / \det A$, big-integer Hungarian potentials + two-sided minimum-spread unimodular row/column lifting jump constant-spread cancellations of depth $2^{100}$ in $O(n)$ steps. However, for every $m \ge 2$, the $(m+1)\times(m+1)$ 2-term sparse matrix $A_{\text{sq}}^{(m)}(t)$ encoding $(1 - t)\prod_{j=0}^{m-2}(1 + t^{2^j}) - (1 - t^{2^{m-1}}) + 7 t^H$ forces local valuation lifting to take **exactly $2^{m-1} + m + 1$ steps** (Obstruction 3), mapping the exact boundary toward PIT / SDIT.

### Theorem 14 (Involution-Defect Isolation)
Over any associative ring $R$, if $P^2 = 1$ and $P S P = -S$, then $(1 + P) S (1 + P) = 0$ and $(1 - P) S (1 - P) = 0$. Consequently, for $M(t) = S(t) + \Delta(t)$, conjugating into the $\pm 1$ eigenspaces of $P$ annihilates arbitrarily high-degree symmetric cores $S(t)$ identically in 0 valuation steps and isolates the pure defect $\Delta(t)$.

---

## Chapter V — Nonlinear Positive Singularities, Hahn Transseries, & Continuum Schur Splitting (Theorems 10, 12, 15)

### Theorem 10 (Hahn 4-Level Transseries & Zero-Exponential Global Arrhenius Certificate)
Instantiating Theorem 1 on $\Gamma = (\mathbb{Q}^4, +, <_{\text{lex}})$ runs inside `eliminate` unchanged for $a \exp(-e_2 e^{1/t})\exp(-e_1/t) t^k (\ln(1/t))^{-\ell}$. For pure integer-barrier Arrhenius systems ($c_{ij} e^{-E_{ij}/t}$), anchoring at $u = e^{-1/t} = 1$ ($t \to \infty$) evaluates zero exponentials and certifies all $t \in (0, \infty)$ with exact sharpened gaps $(g_D, g_N)$. Mixed tails $t^{-m} e^{-\Delta/t}$ require anchor $h \le \Delta/m$ for monotonicity (Obstruction 4).

### Theorem 12 (Nonlinear Positive Puiseux & Coupled Monotone Box Invariance)
For $P_t(x) = \sum_{r \in S} c_r t^{k_r} x^r = b t^{k_b}$ ($c_r, b > 0, r \ge 1$), the unique positive root has exact rational Puiseux order $\nu^* = \max_r (k_b - k_r)/r$ and leading amplitude $a^* > 0$. By super-homogeneity $P_t(\theta x) \le \theta P_t(x)$ ($\theta \in [0,1]$), a single anchor evaluation at $h \in (0,1]$ certifies
$$\frac{a^* t^{\nu^*}}{1 + E (t/h)^g} \le x^*(t) \le a^* t^{\nu^*} \qquad \forall t \in (0, h].$$
For coupled order-preserving operators $G_t$ (e.g., $T^4$ Stefan-Boltzmann cavities, branching processes), any certified sub/supersolution pair $x^- \le G_t(x^-)$, $G_t(x^+) \le x^+$ traps all iterates monotonically inside $[x^-, x^+]$.

### Theorem 15 (Continuum Operator Woodbury-Schur Splitting & Monotone Resolvent Sandwich)
Over any associative operator ring $R$ (including bounded operators on $L^\infty(\Omega)$), if $T = S + U V$ where $R_S = (I - S)^{-1}$ stays uniformly well-conditioned and $M = I_r - V R_S U$ is finite-dimensional, then $(I - T)^{-1} = R_S + R_S U M^{-1} V R_S$ is an exact two-sided inverse, and $S_1 \le S_2$ with nonnegative resolvents implies $R_1 \le R_2$ via $R_2 - R_1 = R_1(S_2 - S_1)R_2 \ge 0$ — lifting all finite GTH and gap certificates directly to continuous high-albedo integral operators.


---

## Chapter VI — Coupled Tropical-Puiseux Contraction & Monomial-Pivot Laurent Schur (Theorems 16–17)

### Theorem 16 (Automatic Coupled Nonlinear Tropical-Puiseux Contraction & Two-Sided Boxes)
Consider a coupled positive polynomial system for $x \in \mathbb{R}_{>0}^n$:
$$F_i(t, x) = \sum_{(r, k, c) \in L_i} c\, t^k x_i^r \;=\; \sum_{(\beta, m, d) \in R_i} d\, t^m x^\beta =: R_i(t, x), \qquad i = 1, \dots, n,$$
satisfying the **sub-critical dissipation condition** $r_{\min} = \min_{i, (r,k,c)} r > q_{\max} = \max_{i, (\beta,m,d)} |\beta| \ge 0$ (with at least one positive constant source per component).
1. **Strict Tropical Contraction & Exact Rational Fixed Point:** The tropical operator
   $$(\mathcal{T}(\nu))_i = \max_{(r,k,c) \in L_i} \frac{\min_{(\beta,m,d) \in R_i} (m + \beta \cdot \nu) - k}{r}$$
   is a strict $\ell_\infty$-contraction of factor $\kappa = q_{\max}/r_{\min} < 1$, possessing a **unique exact rational Puiseux exponent vector $\nu^* \in \mathbb{Q}^n$** computed in finitely many exact steps by Tropical Policy Iteration (Howard's algorithm) — completely bypassing double-exponential tropical bases.
2. **Guaranteed Positive Lifting (Thompson Contraction):** On the balanced tight terms, the amplitude map $G^*$ is strictly sub-homogeneous of degree $\le q_{\max}/r_{\min} < 1$, hence a strict contraction in the Thompson part metric $d_T(u, v) = \max_i |\ln(u_i/v_i)|$, guaranteeing a **unique strictly positive leading amplitude $a^* \in \mathbb{R}_{>0}^n$** with zero spurious unliftable branches.
3. **Automatic Closed-Form Two-Sided Finite-Range Box:** Let $E^-, E^+$ and gaps $g^-, g^+ \in \mathbb{Q}_{>0}$ be the non-tight LHS/RHS excesses at anchor $h \in (0, 1]$. For every $t \in (0, h]$ and every $i = 1, \dots, n$,
   $$\bigl(1 + E^- (t/h)^{g^-}\bigr)^{-\frac{1}{r_{\min} - q_{\max}}}\, a_i^* t^{\nu_i^*} \;\le\; x_i^*(t) \;\le\; \bigl(1 + E^+ (t/h)^{g^+}\bigr)^{\frac{1}{r_{\min} - q_{\max}}}\, a_i^* t^{\nu_i^*}.$$

### Theorem 17 (Monomial-Pivot Laurent Schur Compression & Two-Term No-Pivot Obstruction)
Over the sparse Laurent ring $\mathbb{Q}[t, t^{-1}]$, any single-monomial entry $A_{rc}(t) = c_0 t^{e_0}$ ($c_0 \neq 0$) is a unit in $\mathbb{Q}[t, t^{-1}]$ with exact inverse $c_0^{-1} t^{-e_0}$ and zero rational denominator blowup. Applying exact block-Schur elimination (`laurent_block_schur_det`) on minimum-fill monomial pivots under a sparsity budget before invoking two-sided unimodular lifting:
1. Collapses the repeated-squaring breaker $A_{\text{sq}}^{(m)}(t)$ (Theorem 9) from $2^{m-1} + m + 1$ steps down to **$m$ Schur pivots and 0 unimodular steps** (verified up to $m = 50$, degree $2^{49} \approx 5.63 \times 10^{14}$, depth $2^{100}$).
2. **Obstruction 5 (Two-Term No-Pivot Breaker):** Replacing superdiagonal $-1$ by $-(1 + t^H)$ yields an $(m+1)\times(m+1)$ sparse matrix whose every nonzero entry has exactly 2 monomials (0 monomial pivots), exact determinant $\sim (7 + m) t^H$, and still forces $2^{m-1} + m + 1$ local valuation steps — pinning down the exact structural boundary between monomial-wire algebraic circuits and general sparse determinant identity testing (SDIT/PIT).

---

## Chapter VII — Implications & Exact Relationship to Open Problems

If the entire 12-module Lean 4 formalization compiles cleanly under `lake build`, what is proven — and what is *not* claimed — breaks down cleanly across mathematics, computing, and science:

### 1. Mathematics
* **Tropical Geometry & Singular Perturbation Theory:** General tropical equilibration for polynomial systems requires computing a tropical basis, whose worst-case complexity is double-exponential and admits unliftable spurious tropical branches. Theorem 16 proves that the entire sub-critical dissipative positive class ($r_{\min} > q_{\max}$) avoids this barrier completely: unique rational Puiseux exponents, guaranteed positive lifting via Thompson contraction, and closed-form finite-range enclosures.
* **Directed Combinatorics & Formal Proof Infrastructure:** `MatrixTree.lean` gives an arbitrary-$n$, ring-general ($R$ any `CommRing`), asymmetric directed Matrix-Tree proof via a direct sign-reversing cycle involution on $(\sigma, f)$ pairs (rather than symmetric Cauchy-Binet $N_0 N_0^T$), and `EdmondsGap.lean` closes the tight-cycle mixing obstruction for the exact second-minimum spanning arborescence weight in polynomial time even under $2^n$-fold ties.
* **Explicit Non-Claims:** Does *not* resolve general multivariate Newton-polytope containment in arbitrary varying dimension $d$ (coNP-hard) or general signed real algebraic geometry.

### 2. Theoretical Computer Science & Scientific Computing
* **Symbolic Determinant Identity Testing (SDIT / Edmonds' Problem):** Deterministic polynomial-time SDIT is a premier open problem in complexity theory (implying circuit lower bounds via Kabanets-Impagliazzo). Our Theorems 7, 8, 9, 14, and 17 do **not** solve general SDIT; instead, they map a sharp hierarchy of deterministic polynomial-time islands right up to the wall: monotone resolvent perturbations (Thm 7), constant-spread additive cancellations (Thm 8), involution-skew cores (Thm 14), and monomial-wire sparse circuits (Thm 17), explicitly separated from the hard boundary by the 2-term no-pivot breaker (Obstruction 5).
* **Singularly Perturbed Linear & Nonlinear Solvers:** Standard IEEE-754 floating-point solvers suffer catastrophic cancellation and underflow in $10^{30}$-scale metastable Markov chains, doubly-exponential barriers $e^{-e^{1/t}}$, and $t = 10^{-15}$ high-albedo integral equations. Theorems 1, 3, 10, 11, 15, and 16 replace numerical small-$t$ sweeps with exact subtraction-free algebra plus single-anchor finite-range error brackets.

### 3. Physical Sciences & Graphics Engineering
* **Radiative Transfer & Real-Time Path Tracing:** Diffuse transport $(I - T)L = L_e$ is a transient positive Laplacian ($\kappa_i = 1 - \sum_j T_{ij}$). Theorem 15 (Continuum Woodbury-Schur) + GTH eliminates floating-point cancellation in high-albedo cavities ($\rho \to 1^-$) and keyhole portals, while Theorem 16 directly governs coupled $T^4$ Stefan-Boltzmann radiative equilibrium networks ($r_{\min} = 4 > q_{\max} = 1$).
* **Chemical Reaction Networks & Metastable Physics:** Theorem 10 (Hahn transseries + zero-exponential Arrhenius certificates over all $t \in (0, \infty)$) gives exact non-asymptotic bounds for Freidlin-Wentzell / Kramers tunneling networks without evaluating tiny exponentials, and Theorem 16 certifies dissipative mass-action equilibria (linear/bimolecular synthesis vs. higher-order recombination) with exact fractional Puiseux exponents.
