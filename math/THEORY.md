# Robust spectral reconstruction and complete implicit geometry

Date: 2026-11-30. Status: written mathematical proofs, exact rational reference and source-bound certificate checks; no Lean kernel verification or publication novelty claim. Read NOTATION.md first. Dependencies: RR.01, RR.05, RR.09; SC.01–03, SC.07–09. Standard ingredients include rank-one product identities, Bellman–Ford, finite-dimensional lattice generation over a DVR, exact rational LP/vertex enumeration, homogenization, and the non-Archimedean spectral finiteness theorem. In particular, Ahmadi–Parrilo already reduce the JSR of entirely rank-one families to maximum cycle mean. The new direction here is to eliminate arbitrary nominal noncommuting contexts, obtain an exact finite port graph and sharp perturbation radii, and compose the earlier exact value oracle with homogeneous global geometry certification. A full literature novelty review is outstanding.

## RS.01 — Exact linear uncertainty equivalence

Fix explicit rational d×d nominal matrices T_a, target q∈Q^s and a prime p. For finitely many rank-one ports j, associate each with a parent a(j), and write E_j=p^{M_j} b_j c_j, where M_j∈Z and b_j,c_j are nonzero rational column/row. For each occurrence of action a independently permit the matrix

    U_a = T_a + sum_{j:a(j)=a} z_j E_j,   v_p(z_j)≥0.           (1)

The coefficients may be rational, or in the chosen complete valued extension with the same integrality condition; choices can vary between occurrences. Zero coefficients and unit coefficients are allowed. This is **switching uncertainty**, not a single fixed edit selected once and reused. All matrices carry the rate of their parent action. Normalize by A_a=p^{-q_a}T_a and F_j=p^{-q_a(j)} E_j=p^{ell_j} b_j c_j with ell_j=M_j−q_a(j). Work over the DVR O of a finite ramified extension of Q_p containing the needed scalar powers. Let augmented letters be the nominal A_a and each F_j.

Theorem. For every fixed parent word, the minimum valuation of all normalized actual uncertain products equals the minimum over augmented products respecting the parent word. Both minima (including +∞ for the all-zero case) are attained by choices with at most one error per occurrence in the actual family, with coefficient 1, or no error.

Proof. Expand a product of (1) by distributivity. Each coefficient multiplying an augmented product has nonnegative valuation. The ultrametric inequality makes its valuation at least the minimum augmented valuation. Conversely every error F_j is the difference between the actual variant A_a+F_j and A_a. Expand each augmented word using this difference; it becomes an integer signed sum of actual variant products of the same parent word. The same valuation inequality implies at least one actual variant has valuation no greater than the augmented word. The finite augmented set has an attained minimum. Thus equality. If all augmented products vanish every actual product vanishes. No cancellation assumption is used. The proof applies to arbitrary finite matrix error generators; rank one is needed only for RS.02. ∎

Consequently the optimal uniform intercept and the entire admissible-rate region for (1) equal those of the augmented family. A positive result for switching uncertainty also covers fixed edits; a negative result for switching does not by itself prove failure of a single fixed edit. To construct an actual variant from any nonzero augmented witness, replace one error position at a time by its two variants, using F_j=(A_a+F_j)−A_a. Choose a branch whose valuation is no greater than the current one; one exists by the ultrametric inequality. After at most the number of errors such choices, an actual variant with no smaller violation is obtained. The reference uses full rational products for this replay (`actual_variant`); it makes no claim of polynomial bit complexity in a compressed repetition count. This avoids the exponential expansion of the difference expression, although each checked product still has its own cost.

## RS.02 — Finite rank-one port graph, exact robust boundedness

Assume the normalized nominal family is bounded: v(A_w)≥−C_0 for all words. This is exactly the SC.01 membership premise and C_0=C(q) is its sharp intercept. A bounded augmented family necessarily satisfies this premise. Let h be the number of ports, and define

    m_jk = min_w v(c_j A_w b_k),
    P_j = min_w v(A_w b_j),    S_j = min_w v(c_j A_w),
    W_jk = ell_j + m_jk.                                      (2)

All minima range over nominal words, including the empty word. A zero coupling for every word gives +∞ and an absent directed edge. Prefix and suffix minima are finite because b_j,c_j are nonzero. Each finite minimum is attained by a nominal word of length at most d−1. Proof: the bounded normalized nominal matrices generate a finite invariant lattice from the row seed c_j (or the transposed family from b_j^T); the intrinsic rank is at most d. The union of the row span is contained in a scaled free DVR module, hence finitely generated; apply RR.01/SC.01 horizon and ultrametricity of a linear functional. The minimum among an actual scaled generator basis is the minimum among all words. The same argument with all unit row seeds gives the nominal sharp intercept. In the transpose route reverse the acquired word to get a prefix in the original chronological convention.

**Theorem.** The actual uncertain family (1) is bounded at q iff the nominal family is bounded at q and the graph of finite W_jk has no negative directed cycle. Equivalently there exist finite vertex potentials z_j such that

    z_k − z_j ≤ ell_j + m_jk  for every finite edge j→k.        (3)

For h=0 the graph condition is vacuous.

Proof. Any augmented word containing k≥1 errors factors exactly as

    A_u F_{j1} A_{w1} F_{j2} ... A_{w(k−1)} F_{jk} A_v
      = p^{sum ell_j} (A_u b_{j1})
        [prod_{i=1}^{k−1}(c_{ji} A_{wi} b_{j(i+1)})]
        (c_{jk} A_v).                                       (4)

The valuation of a nonzero outer product is the sum of the minimum coordinate valuations of its column and row, since the minimum is attained at an actual coordinate pair. Multiplying by the scalar factors adds their valuations. Zero factors give the zero matrix. Therefore, for any fixed path j1,...,jk of ports, the minimum over every surrounding nominal segment is exactly

    P_{j1} + sum_{i=1}^{k−1} W_{ji,j(i+1)} + ell_{jk} + S_{jk}. (5)

The minima are independent because the segments may be chosen independently; each is attained by a short word. If no negative cycle exists, remove nonnegative cycles from a path to bound its weight below by the minimum among finitely many simple paths. Endpoints unchanged; thus (5) has a finite uniform lower bound. Conversely choose a negative simple cycle j1→...→jk→j1 and actual minimizing context words. The augmented cycle product F_{j1}A_{w1}...F_{jk}A_{wk} is rank one and its trace is nonzero with valuation equal to the sum of the cycle weights. The sole nonzero eigenvalue is its trace (rank-one identity X²=tr(X)X). Repeating it yields unboundedly negative normalized valuations. RS.01 transfers this obstruction to the actual family. A negative simple cycle has ≤h edges, its augmented word length ≤hd. Finally summing (3) around cycles gives necessity, and shortest path distances from an added zero-cost source give potentials when negative cycles are absent. This proves the theorem. ∎

The graph is on error ports rather than original states; nominal contexts may be arbitrary, signed, dense and noncommuting. Their valuations are acquired exactly, including cancellation; replacing matrices by entrywise tropical weights is not justified. For rank-r errors with r>1 the scalar outer-product identity no longer applies, and merely using minimum entry valuations can lose cancellations (e.g. [[1,1],[-1,-1]] squares to zero despite all entry valuations zero). This is a precise scope limit.

## RS.03 — Sharp transient, actual witness, finite port-strength geometry

When RS.02 admits the system, let D_k be the minimum path cost ending at k, with initial cost P_j for every starting vertex j and W edge costs. A shortest path can be chosen simple, so at most h−1 edges are required. Define

    C_aug = max(C_0, max_k (−D_k−ell_k−S_k)).                   (6)

For h=0 use C_0. Equation (5), shortest path optimality and attainment show this is the **least** uniform intercept for the actual uncertainty family (1). A minimizing graph path plus short contexts gives an actual augmented word attaining C_aug of length at most (h+1)d−1; if the nominal term wins its length is ≤d−1. The generic SC.01 theorem in fact guarantees some augmented witness of length ≤d−1 on acceptance; the graph construction need not find that shortest witness. RS.01 converts the graph witness into an actual variant attaining the same sharp bound. For a negative cycle, choose enough repetitions to exceed a proposed C, then use RS.01 to obtain a violating actual uncertain word; it need not be repetitions of one fixed edited word. The source-defined compact cycle witness is still valid for the augmented family.

Fix q and the port geometry (parent labels, b,c). The numbers m_jk,P_j,S_j and C_0 do not depend on M_j. Thus the entire set of admissible port strengths has a linear extended formulation:

    exists z∈R^h: z_k−z_j ≤ M_j−q_a(j)+m_jk, every finite edge. (7)

For actual rational errors restrict M_j to integers; the formal rational extension is obtained by choosing a ramified field. The real polyhedron is the closure of its rational points. No cycle enumeration is needed. The sharp intercept can be constrained by an additional set of potentials D_j satisfying D_j≤P_j, D_k≤D_j+W_jk and D_k+ell_k+S_k≥−C, C≥C_0. Necessity chooses shortest path distances. Sufficiency sums along every path. Thus the epigraph of the exact worst transient over feasible M has a compact linear extended representation too. This enables linear optimization of continuous relaxed precision costs with exact primal/dual verification; rounding to integer M must be justified (coordinatewise rounding upward preserves feasibility, but need not optimize integer cost). Not a general mixed-integer optimization solution.

Acquisition: use the same finite scaled-orbit basis for each port seed c_j and for b_j^T, plus the unit-row seed chart. Each basis ≤d actual tagged rows, each tag length <d; d−1 closure rounds, ≤(s+1)d candidates per round after the seeds. Exact valuation-aware elimination selects actual generators; independent checker reconstructs tags, verifies row independence, seed containment and every one-step closure using exact rational coordinates with the appropriate scalar-valuation tags. These checks imply equality with the whole orbit: the generated chart is contained in the actual orbit by tag provenance and contains it by seed and invariance. This is not a claim that all basis linear combinations are attained. Pairings cost O(h²d²) arithmetic at the coarse bound. Dense row multiplication, elimination, rational bit growth and valuation costs remain explicit. Once checked, cached chart acquisition is not repeated as M changes; graph decision and sharp transient require O(h³) rational arithmetic with the simple synchronous Bellman–Ford implementation (explicit path bookkeeping may add a factor if copied naively). Port error exponent values are handled as valuation tags until optional raw replay. The exact `CheckedPortChart` recomputes graph results and checks certificate identity, independent of orbit discovery. Its fixed source must remain immutable; recreate on source/rate/port geometry changes. It is not a security sandbox for arbitrary mutation of Python objects. Raw `replay` additionally expands actual products for moderate sizes. No assumption of inexpensive independent full replay at every query.

## RS.04 — Sharp unrestricted entrywise switching threshold and critical excess

Permit every entry of the error to T_a to have valuation at least integer M_a, independently across entries and occurrences. This is (1) with d² elementary rank-one ports per action; alternatively consider all such error matrices directly. At rational q the exact necessary and sufficient condition is

    q∈P_p(T)  and  M_a ≥ q_a+C_0(q) for every a.               (8)

Moreover when admitted the augmented and nominal sharp intercepts are equal.

Proof of sufficiency. Let L be the nominal invariant lattice generated by the unit rows. SC.01 gives O^d⊆L⊆p^{-C_0}O^d in the ramified field and invariance under A_a. Every normalized error has entries with valuation ≥M_a−q_a≥C_0. It sends L into O^d⊆L. Thus all actual variants preserve L, and their product rows have valuation ≥−C_0. Since the nominal products are among the variants, equality of sharp intercepts follows. Necessity: nominal admissibility is required. Choose an actual nominal word w of length ≤d−1 attaining v(A_w)=−C_0, with entry (i,j) realizing it. If M_a−q_a<C_0, use the elementary error p^{M_a−q_a} e_j e_i^T. The rank-one product A_w times this error has trace of valuation M_a−q_a−C_0<0. Repetition is unbounded. RS.01 transfers the obstruction to switching uncertainty. The empty word is permitted and covers C_0=0. ∎

Define f_T(q) as in SC.02, with −∞ for nilpotent nominal family. The full entrywise robust critical excess is therefore exactly

    f_rob(q,M) = max( f_T(q),
      max_{a, |w|≤d−1, T_w≠0}
       [q_a + q.n(w) − M_a − v(T_w)] / (|w|+1) ).            (9)

Indeed at q−t1, nominal admissibility is equivalent to t≥f_T(q); SC.01 gives C_0 at that point as the finite maximum of q.n(w)−t|w|−v(T_w). Substitute into (8) and rearrange. All constraints are necessary and sufficient, including the boundary. The nominal nilpotent case still has a finite robust f because elementary diagonal errors are allowed. For rational q with denominator D, both terms have reduced denominator ≤Dd (SC.01 for nominal, |w|+1≤d for the second). Thus exact evaluation can use the finite-lattice membership oracle plus (8), bracketing and rational reconstruction, without enumerating short words or constructing d² error generators. The reference implements this. The formula also gives the joint polyhedron in (q,M) and explicit separating inequalities at admitted nominal q using a worst transient word; no implication that the actual spectral maximizer is necessarily a nominal word. For real q extend by continuity or the finite half-space formulas. Robustness at fixed q is not the same as robustness of the exact critical value against arbitrary changes: the latter needs both upper and lower witness conservation (SC.09).

## RS.05 — Optimal dimension-linear uniform perturbation bound for the complete rate region

This replaces the sufficient cubic bound in SC.09 with a sharp universal bound. Assume v(T_a)≥m for every a, where m is any finite lower bound. Let U_a=T_a+E_a with v(E_a)≥M and fix a real ceiling Q. Then

    M ≥ Q + (d−1) max(0,Q−m)                               (10)

implies exactly

    P_p(T)∩{q_i≤Q} = P_p(U)∩{q_i≤Q}.                        (11)

Equality in (10) is sufficient. Valuations of rational coefficients are integral, so for rational matrices the smallest admitted integer precision is the ceiling of the RHS. The claim holds for one fixed edited family as well as for all independently varying edits within the bound.

Proof. If Q≤m, condition (10) says M≥Q; both old and edited normalized matrices are entrywise integral for every q_i≤Q. Both regions contain the entire indicated orthant. If Q>m, M≥m and hence both families have entry valuation ≥m. For every rational q_i≤Q which is admitted by T, the sharp intercept satisfies C_0(q)≤(d−1)(Q−m), since v(T_w)≥|w|m and the worst transient occurs at depth ≤d−1. Thus M≥q_a+C_0(q) for all a; RS.04 proves admission of U. Reverse T and U, using their common lower bound m and the same edit order, to obtain equivalence. Rational points approaching any real admitted rate from below and closedness (SC.02) extend both inclusions to real q. ∎

**Sharpness.** For integer m and rational Q>m take a single d×d nilpotent shift N with superdiagonal entries p^m (d≥2). All rates are nominally admitted. Edit its bottom-left entry by p^M. The edited matrix W obeys W^d=p^{(d−1)m+M}I. Its critical valuation is ((d−1)m+M)/d. Hence at q=Q it fails precisely if M<dQ−(d−1)m, the RHS of (10). For d=1 or Q≤m, the zero action (which satisfies the lower-bound assumption for any m) edited to p^M I fails at q=Q whenever M<Q. This proves universal sharpness in terms of d,m,Q, with integer rounding as stated. For a particular actual source, the necessary radius can be lower; (8) gives the exact switching radius at each admitted q, and fixed edits can be better still. This distinction is essential. The code uses the actual minimum entry order of T (0 convention for all-zero family), and the actual minimum edit order. It checks all supplied entries and returns a sufficient transfer result, not a claim that every failed transfer changes the region.

Consequences. At m=0,Q=1, the old SC.09 sufficient requirement M>d³ becomes M≥d, which is optimal in the worst case. This removes the extra dimension-squared penalty introduced by bounding all characteristic coefficients separately. The finite transient, not the maximal spectral-word length, determines the true universal perturbation requirement. The theorem also applies formally over Q((t)) with integer orders, subject to available exact valuations. It does not give uniform real-magnitude bounds for all word lengths.

## RS.06 — Certificate persistence and exact acquisition boundary

For a fixed accepted nominal family and fixed port geometry/rates, RS.03 gives an exact certificate that survives every change in the strengths M without reacquiring the nominal orbit relations. The replay responsibilities are separate: source validity and exact orbit span (finite lattice); scalar minima and actual tags; graph potential or negative cycle; sharp path cost; optional raw product replay. Source binding by actual coefficients is necessary. Numerical optimization may propose a potential but not certify it. The reference computes the potential exactly. A negative result for a fixed q does not identify the optimal M unless a separate constrained optimization certificate is supplied.

This is a reuse result with actual costs. The measured tests compare against the generic exact SC/RR augmented lattice oracle. A fixed h=4 with 30 changing strengths was tested in dimensions 3,6,8. Producer and checker acquisition and query times are separately recorded; raw replay of every source is much more expensive. Small systems lose. The cached route's advantage depends on the source remaining fixed and the number of future queries. No broad claim about arbitrary dynamic matrix changes or GPU performance. The next stronger extension would generalize rank-one ports to finite-rank interfaces without discarding their internal cancellation; this likely requires an operator-valued port graph or a smaller lifted invariant lattice, rather than treating block norms as exact scalar couplings.

## OR.01 — Exact homogeneous oracle on a compact domain, including infinity

Let f(q)=max_{j∈J}(a_j·q−b_j) for a nonempty finite family of distinct rational affine pieces, a_j≥0 and sum a_ji=1. Assume common denominator of each a_j is ≤H, |b_j|≤B. The oracle returns an active piece which is essential (unique maximum somewhere). SC.03 satisfies this: after lexicographic arithmetic perturbation a unique distinct slope wins, and no originally inactive piece wins. Duplicate slopes with the same active intercept represent the same piece. The oracle is assumed exact; no algorithm for an arbitrary hard value oracle is asserted.

Define h(x,t)=max_j(a_j·x−b_j t) on D=[−1,1]^s×[0,1]. For t>0, h=t f(x/t), and the same active piece is returned. For t=0 we need the exact support at infinity without a limiting numerical approximation. Let E=lcm(1,...,H), let D_x be the common denominator of x, and choose ε=1/[4 E D_x (B+1)]. Any distinct a·x differ by at least 1/(E D_x). The possible intercept perturbation is ≤2Bε, strictly smaller. Therefore an active piece at q=x/ε also maximizes a·x. Its value yields exact h(x,0), and the piece remains globally essential. This holds for rational x and determines the real function by continuity. Every finite q is represented in D by t=1/max(1,||q||∞), x=tq. Thus exact reconstruction of h on D is equivalent to exact reconstruction of f globally, not merely on a finite chosen rate box.

For SC's matrix oracle, H=d². A uniform explicit intercept bound uses rational input bit sizes. Clear all denominators by a common positive integer D_0, write Z_a=D_0 T_a, L=max(1,max |Z_a[i,j]|). For |w|=l≤d², max entry magnitude of Z_w≤(d L)^l. A nonzero characteristic coefficient e_k(Z_w) is an integer of absolute value ≤d^k (dL)^{kl}, by the principal-minor expansion. Hence v_p(e_k(T_w))/(kl) is between −v_p(D_0) and log₂(dL)+log₂ d. Taking the minimum over k yields the same interval for b=λ(T_w)/l. A safe integral B is bit_length(D_0)+bit_length(dL)+bit_length(d)+1. No expansion of the full word family is required for this bound. A jointly nilpotent source is the separately handled f=−∞ case. For explicit matrix inputs the bit length of H, B, E and ε is polynomial in input size and rational direction encoding, although E can be numerically enormous.

## OR.02 — Output-sensitive global reconstruction for a fixed number of action types

Let U=B+2. The clipped epigraph K={(x,t,y): (x,t)∈D, −U≤y≤U, h(x,t)≤y} is a full-dimensional compact polytope: |h|≤1+B<U. Start from the box D×[−U,U]. At each round enumerate the vertices of the current outer polytope. At a vertex (x,t,y), use OR.01; if h(x,t)>y, add the actual active cut a·x−bt≤y and repeat. If all vertices pass, stop.

Proof of correctness. Every acquired cut is valid for K, so the current outer polytope contains K. If all its vertices lie in K then all of it lies in K by convexity and the representation of a bounded polytope as the convex hull of its vertices. Thus equality holds, and OR.01 determines f everywhere. A violated cut cannot already be present. Since the oracle returns only essential pieces, each nonterminal round adds a new essential piece; at most F such rounds, where F is the number of distinct globally essential affine pieces. Conversely each essential piece must occur in a globally exact finite max representation by pieces: at its strict witness point all others give a smaller value. Thus the final set is exactly the essential pieces. For simplex slopes, an essential piece gives an irredundant facet of the proper full-dimensional admissible region {q:f(q)≤0}: shift the unique-active witness q by −f(q)1 to the boundary, preserving all strict gaps because every slope sums to one; an open neighborhood on its supporting hyperplane then lies in the facet. Hence the reconstruction recovers the actual facet family of the spectral region, not a sample of local normals.

Complexity. With m≤F+2(s+2) constraints in ambient dimension s+2, every vertex is the intersection of s+2 independent active constraints. Enumerate all such subsets, solve exact rational linear equations, retain feasible vertices. At most binom(m,s+2) candidates per round; there are F+1 rounds. Thus for fixed s the number of exact arithmetic/active-oracle queries is polynomial in the output size F and the input bit bounds. Vertex-coordinate bit growth is bounded by determinant bounds on the rational coefficients of the supplied pieces. With SC's exact critical oracle this is a fixed-alphabet output-sensitive algorithm for full geometry, not a polynomial-time algorithm uniform in s. It does not assert that F is small. The explicit enumeration strategy can be expensive even for modest dimensions, and a cap must return UNRESOLVED rather than a false complete geometry. Outer approximation/vertex enumeration and support-oracle conversion are established algorithmic ideas; the exact infinity query and their composition with SC are the specific investigation. Need compare against modern output-sensitive polyhedral enumeration before claiming literature novelty.

## OR.03 — Independent full-geometry certificate without trusting the discovery oracle

For each supplied cut (a,b), retain an actual nonnilpotent spectral word w, |w|≤d², whose a=n(w)/|w|, b=λ_p(T_w)/|w|. These establish validity of every cut by SC.02's necessary direction (or simply repeated powers). Independently reconstruct every vertex V of the supplied outer polytope using exact rational arithmetic. For each vertex (x,t,y) certify h(x,t)≤y as follows.

If t>0, put q=(x−y1)/t. Then f(q)≤0 iff h(x,t)≤y. Check an invariant nominal lattice at q using actual normalized unit-row words, seed containment and one-step closure (SC.01). If t=0, take D_{x,y} common denominator of coordinates x and y and ε=1/[4 E D_{x,y}(B+1)]. Put q=(x−(y+Bε)1)/ε. Then

    h(x,0)≤y  iff  h(x,ε)≤y+Bε  iff q∈P_p.                 (12)

The forward direction uses |h(x,ε)−h(x,0)|≤Bε. If h(x,0)>y the rational gap is ≥1/(E D_{x,y})>2Bε, which gives the reverse implication by the same Lipschitz bound. Thus a finite invariant-lattice certificate at a rational q checks a vertex even on the infinity face. No query to the active-normal discovery oracle is required during replay. Cut validity supplies the outer inclusion, and all verified vertices supply the inner inclusion. The checker proves equality even if the producer supplies valid redundant cuts (irredundancy belongs to OR.02 under its essential-oracle assumption).

In code `certify_geometry` obtains actual cut words at the lexicographic perturbation of the oracle query (SC.03). The unique active piece there must be realized by the SC attaining word. Small-prime composition-factor acquisition may reach its resource cap; certificate acquisition then fails without authorizing a full source-bound closure. `replay_geometry` reconstructs the entire vertex set, verifies actual words via characteristic coefficients, and independently checks every invariant lattice in rational coordinates. It refuses missing vertices or incorrect words/cuts. The nilpotent case is discovered separately by exact length-d row-span vanishing; its own standalone JSON replay has not been added. General Lean verification of vertex completeness, the rational gap, and invariant-lattice soundness is outstanding. No numerical LP solver is trusted in these new routes.

## References and external context

- E. Breuillard, *On the joint spectral radius*, arXiv:2103.09089, https://arxiv.org/abs/2103.09089 (established non-Archimedean short-product spectral witnesses). The previous SC proof provides a written specialized route.
- A. A. Ahmadi and P. A. Parrilo, *Joint spectral radius of rank one matrices and the maximum cycle mean problem*, CDC 2012, https://collaborate.princeton.edu/en/publications/joint-spectral-radius-of-rank-one-matrices-and-the-maximum-cycle-/ . Do not claim novelty for rank-one-only cycle reduction. RS composes that idea with exact elimination of arbitrary bounded nominal contexts and sharp perturbation certificates.
- Standard Bellman–Ford difference constraints, DVR lattice theory, Nakayama, convex hull/vertex representation and rational arithmetic. OR does not claim a new general polyhedral enumeration algorithm. Compare in particular with oracle-based polytope reconstruction and Benson-style outer approximation before publication.
- See docs/PROOF_STATUS.md for November 2026 RH/GRH, AI-assisted mathematics, and statement-versus-kernel verification practice. These external advances are not premises of the present theory.
