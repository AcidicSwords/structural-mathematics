# RS.02 and RS.03. Exact rank-one port graphs

Let $d>0$ be the state dimension. Port $j$ has one parent $a(j)$, a nonzero column $b_j$, a nonzero row $c_j$, and an integer strength $M_j$. Each occurrence of a parent permits an independent integral coefficient for each of its ports. Nominal words multiply in chronological order. The field carries an additive valuation taking values in $\mathbb Q\cup\{+\infty\}$. Its valuation ring is principal. The physical specialization supplies units $\pi,p$, a positive denominator $D$ with $\pi^D=p$ and $v(\pi)=1/D$, and integer parent rate numerators $n_a$. Thus $A_a=\pi^{-n_a}T_a$, the normalized error is $t_j b_jc_j$ and $v(t_j)=\ell_j=M_j-n_{a(j)}/D$. The source coefficient ring may map into the valuation ring, covering coefficients restricted to a smaller ring. [Original RS.02 and RS.03](../../math/THEORY.md) · [Lean statements](../../formal/SpectralCertificates/RankOneGraph.lean)

## Acquisition and signs

From a uniform rational lower bound on the nominal matrix entry orders, `acquire` obtains the actual minima

\[
 P_j=\min_u v(A_u b_j),\qquad S_j=\min_w v(c_jA_w),\qquad
 m_{jk}=\min_s v(c_jA_s b_k).
\]

Vector order means minimum coordinate order; matrix order means minimum entry order. Every cost is attained by a chronological nominal word of length strictly less than $d$. The empty word and the nonzero port vectors make $P_j,S_j$ finite. If the coupling vanishes on every word, $m_{jk}=+\infty$. The same acquisition for coordinate pairs yields an attained nominal minimum $N=-C_0$. The adapter uses unit rows for left-coordinate tests and unit columns for right-coordinate tests, in both cases preserving chronological order. It applies the bounded row-orbit theorem to original vectors and actual words. [Bounded nominal orbit theorem](../../formal/SpectralCertificates/BoundedOrbitLattice.lean)

`product_factor` proves the original matrix identity for every list of error ports and intervening nominal segments. The prefix column and suffix row form the outer product. The scalar contains *each* actual signed pairing $c_j A_s b_k$ and every port scaling. Consequently, with $W_{jk}=\ell_j+m_{jk}$, `path_lower` and `path_attained` prove exactly

\[
 P_{j_1}+\sum_{i=1}^{k-1} W_{j_i j_{i+1}}+\ell_{j_k}+S_{j_k}.
\]

This value is the attained minimum of the products with these specified ports. Each nominal segment can be chosen independently. A zero pairing makes the whole product zero.

## Boundedness, cycles, and the actual witness

`physical_bounded_iff` proves boundedness of the original normalized affine uncertainty if and only if the nominal family is bounded and the source-acquired graph has no negative cycle. Zero ports are permitted. `noNegative_iff_simple` reduces the condition to cycles with distinct internal vertices. `noNegative_iff_potential` gives the equivalent finite system $z_k\le z_j+W_{jk}$. An infinite edge imposes no restriction.

`cycle_product` gives a compact augmented word whose trace has exactly the total weight of its closed port sequence. Its matrix $X$ satisfies $X^2=\operatorname{tr}(X)X$. For a negative simple cycle, `negative_period` proves that a period of at most $hd$ letters has powers below every proposed rational lower bound, where $h$ is the number of ports. `negative_actual` transfers each such violation to a nominal-or-single-error variant on the same repeated **parent** word. Its actual perturbation choices may vary by occurrence. The fixed-choice obstruction of RS.01 continues to apply. [Switching transfer and fixed-choice counterexample](../../formal/SpectralCertificates/TaggedSwitching.lean)

## Sharp transient and its epigraph

`shortest_distances` constructs finite rational distances $D_k$ from the actual initial costs $P_j$. Each distance is attained by a simple path. `endpoint_formula` proves that an intercept $C$ works exactly when

\[
 C\ge -N,\qquad C\ge -D_k-\ell_k-S_k\quad\text{for every port }k .
\]

Thus the least intercept is the maximum of those finitely many terms, with the nominal term alone for zero ports. `physical_sharp` specializes `sharp_actual` to the original port strengths, normalized physical letters, and coefficient ring. It proves existence of the least intercept and of an attaining nominal-or-single-error variant with fewer than $(h+1)d$ letters. `actual_epigraph` also proves the extended formulation using $D_j\le P_j$, $D_k\le D_j+W_{jk}$ and $D_k+\ell_k+S_k\ge-C$. The acquisition of $P,S,m$ uses the nominal operators and port geometry alone, so these data can be held fixed across strength changes. These statements concern rational valuations and inequalities. The source's discussion of real polyhedral closures, integer optimization and implementation complexity has separate hypotheses.

The written $2\times2$ cancellation example itself has rank one and shows why entrywise tropical multiplication loses a signed pairing. `rank_two_cancellation` additionally checks a $4\times4$ rational matrix of **exactly rank two** whose entries are all $\pm1$ and whose square vanishes. Its entry order is zero and the square's order is infinite for every additive valuation on $\mathbb Q$ in the stated value group. The rank proof exhibits a factorization through dimension two and a two-dimensional identity obtained by multiplying on the left and right. No higher-rank graph rule or splitting of correlated errors follows from the rank-one theorem.

