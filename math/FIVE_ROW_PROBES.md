# Five-coordinate measurements over every field

The previous chapter left a specific choice between 16 and 17 measurements. **Sixteen suffice**, and the same seed works at every width. The construction below also solves the complementary rank-three problem. [Previous bound and width transfer](INTEGRAL_PROBES.md) · [Lean statements](../formal/SpectralCertificates/FiveRowProbes.lean) · [Runnable integer encoder](../src/five_row_probes.py)

## CB.06 · Optimal five-row measurements by dual polynomial seeds

**Question.** Fix integers $b\ge k$, $k\in\{2,3\}$. A detector is a list of integer linear forms on $b\times5$ matrices. At every prime $p$ the simultaneous vanishing of their reductions on a matrix over $\mathbb F_p$ of rank at most $k$ must imply the matrix is zero. The list is chosen before the prime. Let $g_{\mathbb Z}(5,b,k)$ be the least list length. Transposition identifies the two orientations.

**Theorem.** $g_{\mathbb Z}(5,b,2)=2b+6$ for $b\ge2$, and $g_{\mathbb Z}(5,b,3)=3b+6$ for $b\ge3$. The exhibited lists detect over every field. They can be evaluated in $O(b)$ ring operations at these fixed ranks. In particular a $5\times5$ matrix needs 16 readings at rank two, and 21 at rank three. These are minima for one integer design across all primes. A designer choosing separate coefficients after learning the field faces another optimization problem.

### The two finite certificates

Use the two integral polynomial matrices
$$
 B=\begin{pmatrix}-1&t&-1&t^2-1&0\\-1&t^2&-t^2&-t&0\\-t&0&1&0&t^2\end{pmatrix},
 \qquad
 H=\begin{pmatrix}0&-t^3+t-1&-t^3&t^2-t&t\\t^3&t^2+t&t^2&0&t^2-1\end{pmatrix}.
$$
A constant $s$-frame is a $5\times s$ matrix of rank $s$ over the base field. We show that $B$ takes every constant three-frame to an invertible matrix over $F(t)$, and $H$ takes every constant two-frame to an invertible matrix over $F(t)$. Testing at a single scalar $t$ would give a different condition.

Index columns by $0,\ldots,4$ and pairs lexicographically. Direct determinant expansion gives $HB^\top=0$ and
$$
 \det H_{ij}=(-1)^{i+j-1}\det B_{\{0,\ldots,4\}\setminus\{i,j\}}\quad(i<j)
$$
as identities over $\mathbb Z[t]$. Define the ten entries of $w=(A,B',C,D,E,F',G,H',I,J)$ as the pair minors of a two-frame, or the complementary signed triple minors of a three-frame with these same signs. For either frame Cauchy–Binet gives the **same** coefficient list, from constant term to degree six, for the determinant of its polynomial image:
$$
 G,\quad -G+J,\quad -E+F'-2G-J,\quad A+E+G+H'-J,\quad
 -A+C-D+E-F'-H'+J,\quad -C-G-I,\quad A+B'.
$$
If the list vanishes, successive pivots of coefficient $\pm1$ give
$$
 w=(-x-y,x+y,-z,x-z,x,x,0,y,z,0).
$$
All minors in either convention obey $w_{ij}w_{hl}-w_{ih}w_{jl}+w_{il}w_{jh}=0$ for $i<j<h<l$. On this kernel the five left sides in lexicographic order are
$$
 -x^2-2xy-xz-y^2,\quad x^2-2xz-yz,\quad x^2-xz,\quad
 xy-yz+z^2,\quad -xz.
$$
Subtract the fifth from the third to force $x^2=0$. Then the first forces $y^2=0$ and the fourth forces $z^2=0$. In a field all three coordinates vanish. A full frame has a nonzero maximal minor. This proves both assertions and explains why the certificate survives characteristic two. The argument only requires square-zero elements to vanish at the last step. For example, a nonzero square-zero scalar times the first kernel generator satisfies the displayed quadratic equations over the dual numbers. The field conclusion about arbitrary solutions of those equations cannot be carried to this ring unchanged.

### From a frame certificate to an optimal interface

For threshold $k$ put $s=5-k$, $S=B$ at $k=2$ and $S=H$ at $k=3$. Put $\ell=b-k$. Identify a $b\times5$ matrix with its five column polynomials of degree less than $b$. Take all products $U(t)S(t)$ where $U$ is a row of $s$ polynomials of degree less than $\ell$ (only the zero row when $\ell=0$). Their coefficients give a linear code $C_b$.

If an output had rank at most $k$, its constant right kernel would contain a constant $s$-frame $V$. Then $USV=0$. As $SV$ is invertible over $F(t)$, this forces $U=0$. This argument also proves injectivity of the encoding by taking zero output. Thus $\dim C_b=s(b-k)$, and every nonzero codeword has rank greater than $k$.

**The actual readings.** Take pivot columns $P=(0,2,3)$ for $B$ and $P=(1,4)$ for $H$. The constant coefficient $S_{0,P}$ has determinant $\pm1$. Given an arbitrary matrix $Y$, recursively recover the unique row $U_i$ for $0\le i<\ell$ that matches the pivot cells of $Y$:
$$
 U_i=\left(Y_{i,P}-\sum_{j=1}^k U_{i-j}S_{j,P}\right) S_{0,P}^{-1},
 \qquad U_h=0\ \text{for }h<0.
$$
Return $Y-US$ on all cells except those matched pivots. These are integer linear forms with kernel exactly $C_b$ after passage to any field. Their number is
$$
 5b-(5-k)(b-k)=k(5+b-k).
$$
Evaluating the recurrence uses constant work per row at fixed $k$ and a bounded window if readings are streamed. Storing the whole output costs $O(b)$ cells. The cost unit is a ring operation. The theorem counts scalar readings and makes no estimate for recovering an unknown matrix from noisy readings.

**Necessity.** Projectivized matrices of rank at most $k$ have dimension $k(5+b-k)-1$ over $\overline{\mathbb Q}$. On a rank-$k$ chart an invertible $k\times k$ pivot block and the cells in its row and column strips are free parameters, and the remaining block is their Schur complement. Lower-rank strata have smaller dimension. Fewer than $k(5+b-k)$ homogeneous linear forms intersect this projective variety. A normalized intersection point has algebraic coordinates. Specialization into a prime field preserves its equations and its coordinate equal to one, contradicting the proposed uniform detector. The specialization uses primes with a root of a fixed minimal polynomial away from finitely many denominators as proved in CB.05. At $b=k$ this simply recovers all $5b$ coordinates. [CB.05 and its specialization argument](INTEGRAL_PROBES.md) · [Projective dimension theorem](https://stacks.math.columbia.edu/tag/0B2N)

**Cost against independent dot products.** Expand these very same integer readings by feeding coordinate basis matrices through the algorithm. Each dot product with $h$ nonzero coefficients uses $h-1$ binary additions when evaluated independently. Count the actual addition/subtraction calls of the recurrence, including accumulation into zero. Unary signs and multiplications are excluded for both. At width 64 the expanded coefficients have up to 56 bits for threshold two and 55 bits for threshold three.

| Width | Independent, $k=2$ | Recurrence, $k=2$ | Independent, $k=3$ | Recurrence, $k=3$ |
|---:|---:|---:|---:|---:|
| 5 | 57 | 97 | 27 | 77 |
| 16 | 716 | 416 | 609 | 418 |
| 64 | 12,092 | 1,808 | 11,649 | 1,906 |

The small instance favors direct evaluation. At width 64 shared computation uses about one sixth as many binary additions. These are exact operation counts for the two stated algorithms; neither count is an arithmetic-circuit lower bound. [Cost replay](../tests/verify_five_row_probes.py)

### Which comparisons inherit the count?

For rank promises $\operatorname{rank}X\le r,\operatorname{rank}Y\le t$, the possible differences over a field are exactly the matrices of rank at most $\min(r+t,5,b)$. Subadditivity proves containment. Conversely split a rank factorization into at most $r$ outer products and at most $t$ remaining outer products, and negate the second sum. Consequently the 16 square readings distinguish all rank-one matrices from one another, and 21 distinguish a rank-one candidate from a rank-at-most-two alternative. The zero detector at threshold two alone gives no guarantee for comparing two arbitrary rank-two candidates. With symmetry, positivity or common-factor constraints the attainable differences must be computed again. [Contextual criterion](OBSERVATION.md) · [Scientific consequences and counterexamples](../docs/RESEARCH_TRANSFERS.md)

There is an actual collision for two rank-at-most-two candidates for each seed and each $b\ge k+1$. Set $U=(1,0,\ldots,0)$. The first row of $S$ gives $k+1$ nonzero coefficient rows with a unit maximal minor. Split the first two rows from the remaining $k-1$, keeping both in their original positions and negating the second piece. Each piece has rank at most two and the difference is this nonzero codeword. Their measured records coincide in every characteristic.

**Failure witness.** Erase the $t^2$ at the end of the last row of $B$. The input row $(0,0,1)$ now produces $(-t,0,1,0,0)$, a nonzero coefficient matrix of rank two. This breaks the width-three construction already. It isolates the coefficient responsible for one obstruction and demonstrates the difference between a degree bound and an actual certificate.

### Inverting the response costs an extension of degree five

The same seven readings have a different consequence if the desired determinant polynomial is specified. For each field $K$ they define a morphism $\pi:\operatorname{Gr}(2,5)_K\to\mathbb P^6_K$ by linear projection in the Plücker coordinates. Every target has a preimage over a field extension of degree at most five. Every real target has a real preimage. The bound of five is attained over both $\mathbb Q$ and $\mathbb F_2$ by the polynomial $t$.

**Uniform bound.** The center misses the Grassmannian over an algebraic closure by the seed proof. Thus the pullback of the hyperplane line bundle is the Plücker line bundle, which is ample. A positive-dimensional geometric fiber would contain a projective curve on which this line bundle is both trivial and of positive degree. The map is proper with finite fibers, hence finite. Its image is closed of dimension six, hence all of $\mathbb P^6$. Since both varieties are smooth of dimension six, the finite map is flat by miracle flatness (at closed points, parameters on the target are a system of parameters on the Cohen–Macaulay source). Its degree equals the sixth hyperplane intersection number of the Plücker embedding. Pieri's rule gives the number of standard tableaux of shape $(3,3)$, namely $6!/(4\cdot3\cdot2\cdot3\cdot2\cdot1)=5$. Every fiber therefore has algebra dimension five, counting multiplicities and residue degrees. Some residue field has degree at most five. Over a real closed field the only possible residue degrees are one and two. Odd total dimension forces a point of degree one. This is a consequence of the classical geometry for this particular integral projection. It applies to projective frames and projective polynomials; imposing a controller chart or charging the cost of finding it requires further hypotheses. [Gorla–Rosenthal and the Schubert degree](https://arxiv.org/abs/0912.2932) · [Miracle flatness](https://stacks.math.columbia.edu/tag/00R4)

**A fiber that requires all five degrees.** Normalize the response to $t$. The linear equations now give
$$
 w=(2-x-y,\ x+y-2,\ -z,\ x-z-2,\ x-1,\ x,\ 0,\ y,\ z,\ 1).
$$
The fifth Plücker equation gives $x(1-z)=1$ and the third solves for $y$. Consequently $x=1/(1-z)$ and $y=z(3z-2)/(z-1)^2$. Write
$$
 f(z)=z^5-6z^4+3z^3+4z^2-4z+1.
$$
After substitution, the five Plücker left sides are $f(z)/(z-1)^4,0,0,f(z)/(z-1)^3,0$ in their original order. As $f(1)=-1$, these formulas give mutually inverse constructions between roots of $f$ and points of this fiber in every field. The last coordinate $w_{34}=1$ also gives an explicit two-frame: choose columns numbered $3,4$ to be $(1,0)^\top,(0,1)^\top$ in a two-row matrix; for $i<3$ use $(w_{i4},-w_{i3})^\top$. The Plücker identities reconstruct all other minors. Transpose to obtain a constant frame for $H$.

Modulo two, $f=z^5+z^3+1$ has no root and is nonzero modulo the only irreducible quadratic $z^2+z+1$. A reducible quintic must have a factor of degree at most two. Thus $f$ is irreducible over $\mathbb F_2$ and, by monicity and Gauss's lemma, over $\mathbb Q$. Over $\mathbb F_{2^h}$ the target $t$ occurs exactly when $5\mid h$. Over $\mathbb Q$ every realization contains a quintic extension, and adjoining any root suffices. Distinguishing zero uniformly therefore coexists with a sharp arithmetic obstruction to prescribing even this simple nonzero outcome. [Symbolic replay](../tests/verify_five_row_probes.py)

**Which primes realize the target?** The answer for $t$ can be counted exactly. The discriminant of $f$ is $-4903$. Modulo two it is irreducible. Modulo three it factors as $(z^2+1)(z^3-z+1)$, with both factors irreducible (check the three possible roots). At these unramified primes the Galois group therefore contains a five-cycle and an element of cycle type $(2,3)$. Cubing the latter gives a transposition. Conjugating this transposition by powers of the five-cycle gives edge transpositions of a connected graph on five vertices: their cyclic step is nonzero modulo five. They generate $S_5$. Thus even for this target a rational radical expression for a realizing frame is impossible, since its chart coordinate would supply a root of an irreducible quintic with nonsolvable splitting group.

For an unramified prime, the minimum field-extension degree required to realize $t$ is the shortest cycle length of its Frobenius permutation. There are 76 permutations in $S_5$ with a fixed point, 20 of type $(2,3)$, and 24 five-cycles. Chebotarev gives the respective Dirichlet densities among primes $19/30,\ 1/6,\ 1/5$ for minimum degrees $1,2,5$. The single excluded prime 4903 has the root $z=1662$. In particular zero detection works at every prime even though $t$ itself is attained over the prime field on a set of primes of density $19/30$. Over $\mathbb R$ there are three realizing planes, since the negative discriminant of this separable quintic forces exactly one pair of nonreal roots. [Frobenius and the density theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf) · [Polynomial roots as Frobenius fixed points](https://math.mit.edu/~drew/CMSA2022.pdf)

The field itself has an independent identification. For the LMFDB defining polynomial $g(a)=a^5-a^4-a^3+2a^2-a-1$, substitution of $z=a^4-2a^3+a^2+a-1$ in $f$ has remainder zero modulo $g$. This embeds one degree-five field in the other and hence identifies them. The construction supplies this known number field as the precise field cost of a specified response. [LMFDB 5.3.4903.1](https://www.lmfdb.org/NumberField/5.3.4903.1)

### Prior results, verification and the next finite question

Rank-metric codes over a specified finite field, subspaces avoiding low Schmidt rank over $\mathbb C$, and explicit rank condensers give three relevant comparisons. In systems theory a *nondegenerate* polynomial matrix has precisely the required nonvanishing determinant against full-rank constant frames (up to transpose / complement and the specified coefficient field). Gorla and Rosenthal discuss the related Grassmannian center, positive-characteristic obstructions to osculating constructions, and nondegenerate systems over small fields. Their section on monomial systems rules out monomial nondegenerate systems at field sizes at most the larger dimension, while Example 5 constructs a nonmonomial two-by-four system over the binary field. Both dimensions here thus face a real obstruction to the simpler monomial construction in small characteristic. A pole assignment problem further specifies the target polynomial and base field. Generic existence over one field and choosing different systems prime by prime both leave a different integral uniformity obligation. The seven integral coefficient forms above prove the displayed result directly. Priority for the exact all-characteristic pair or the resulting numerical formulas is unresolved. [Gorla–Rosenthal](https://arxiv.org/abs/0912.2932) · [Forbes–Guruswami](https://arxiv.org/abs/1411.7455) · [Delsarte](https://doi.org/10.1016/0097-3165(78)90015-8) · [Cubitt–Montanaro–Winter](https://arxiv.org/abs/0706.0705)

Lean checks both sets of Plücker equations, zero-response separation, both explicit polynomial seed matrices, the general constant-kernel frame transfer, the two all-width coefficient rank theorems, and the equivalence between realizing the target $t$ and possessing a field root of the quintic, including realization by two actual constant inputs. The systematic integer reading count, complexity, projective lower bound, degree-five map and irreducibility arguments are written proofs. [General frame transfer](../formal/SpectralCertificates/FrameTransfer.lean) · [Explicit coefficient rank at every width](../formal/SpectralCertificates/FiveRowRank.lean) · [Quintic equivalence](../formal/SpectralCertificates/QuinticResponse.lean)

The independent replay recomputes every maximal minor symbolically, the unit pivots, the integer coefficient identities, the rank of the actual reading map on three widths per seed, the damaged codeword, and every projective codeword at width five over $\mathbb F_2$ and $\mathbb F_3$. [Exact scope](../docs/CONTRACTS.md#cb) · [Independent replay](../tests/verify_five_row_probes.py) · [Retained results](../evidence/five_row_probes.json)

By transposition, these formulas together with CB.04–05 settle every rank when the smaller side is at most five. Rank one uses polynomial convolution. For a smaller side $a=k+1$, a single polynomial row $(1,t,\ldots,t^k)$ gives the required full-rank coefficient code. The new cases with $a=5$ supply the intermediate thresholds. At $6\times6$, threshold two leaves $20$ versus $21$, and threshold three leaves $27$ versus $28$. A degree-two $4\times6$ polynomial matrix preserving every constant four-frame would settle the former at every width. Its dual would also need a controlled row-degree profile to transfer optimally. An obstruction to a particular polynomial seed still leaves other integer designs open.
