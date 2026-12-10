# From quadratic equations to exact counts

[Application and replay guide](../applications/sufficient_interfaces/README.md) · [Aggregate Lean theorem](../applications/sufficient_interfaces/formal/SI17Audit.lean) · [Theorem index](../applications/sufficient_interfaces/evidence/counting_index.json)

This continuation of [SI.13–19](FINITE_OBSERVATIONS_AND_LIMITS.md) closes the structural counting proof of SI.17 for Boolean equations in a supplied frame. SI.20 proves a finite determination theorem. SI.21 connects executable recovery to the recursive bound. SI.22 gives a sharp example. SI.23 tests which operations the representation must allow. All new formal names are in the Joint namespace.

## SI.20 — Finite determination of infinite quadratic families

### A finite set of source equations that preserves every row combination

Consider a family of Boolean equations $F_k(x)=0$ on a fixed set of $m$ bits. Every $F_k$ has degree at most two over $\mathbb F_2$. The index set $K$ may be infinite. All sums below are XOR. The question is whether we can preserve all available linear combinations of the equations, including those that might become useful after an additional observation.

**Theorem, `Joint.finite_records`.** For any covering coordinate list of length $m$ there exists a list $L$ of distinct original indices with

$$
|L|\le D_m=1+\frac{m(m+1)}2
$$

such that for each finite word $w$ in $K$ there exists a word $u$ supported in $L$ satisfying

$$
\forall x,\qquad \bigoplus_{k\in w} F_k(x)=\bigoplus_{k\in u}F_k(x).
$$

The order of the quantifiers matters. One selection works for every future word and every assignment. It also works after restriction to any affine slice. When the coordinate list is irredundant, $D_m$ is the number of coefficients in the multilinear basis $1,x_i,x_ix_j$ for $i<j$. For unrestricted quadratic rows this size bound is sharp in the worst case. Take those monomials themselves as the source. Evaluating at zero, then the individual unit vectors, then the distinct pairs proves independence. This last sharpness observation is a written corollary.

#### Proof through the actual operators

Lean uses a finite-difference definition of degree. An affine bit preserves ternary XOR. A quadratic bit has an affine difference $x\mapsto f(x+u)+f(x)$ for every $u$. The development proves these laws for affine functions, their pairwise products and the source polynomials.

1. Probe zero, every unit vector and every unordered pair sum. For an affine bit vanishing at zero and on the axes, toggling one coordinate preserves its zero value. Those toggles generate the cube. Apply this argument to the coordinate differences of a quadratic bit vanishing on the whole probe set. All those differences vanish everywhere. A final induction on toggles proves the bit vanishes everywhere. The same proof for the XOR of two functions proves injectivity. Repeated coordinates are harmless, although they enlarge the length bound. See `sample_length`, `quad_zero` and `sample_injective`.
2. Evaluate all source rows on the probe set. Take an initial empty span. If some original row lies outside the current span, adjoin that index. The dimension rises strictly. A separating list of $D_m$ Boolean probes bounds the dimension by $D_m$. This argument uses arbitrary choice of an outside row. No enumeration of $K$ enters `thin_nodup`.
3. Each original probe row is now an XOR of selected probe rows. Step 1 turns that identity into equality of functions on every assignment. Concatenating representations gives one for each word. The selected rows already belong to the original family, giving the reverse inclusion of spans.

`records_zero` identifies the common zero set. `records_targets` proves for **any** requested Boolean function $f$ that some word differs from $f$ by an affine function if and only if a word supported in $L$ does. Thus the same selection preserves the ability to acquire each pivot product. `unbounded_source_count` uses that fact to feed an arbitrary index family of cross-block equations, under the full availability hypothesis, into the finite counting result of SI.21. With 24 covering coordinates the unconditional bound on the selection is 301. The actual dimension can be smaller.

#### The limit that a finite prefix cannot detect

`delayed_row` supplies a direct obstruction. For each proposed prefix length $N$ let $F_k(x)=[k=N]$ on natural indices. All observations at $k<N$ agree with the identically zero system, but the complete family is inconsistent. One row is a complete certificate. Its arrival time has no bound in terms of the number of bits alone.

A finite set of sufficient observations, a way to obtain it, and a certificate of completeness have distinct mathematical roles. For a finite source the next chapter gives an executable recognition procedure. For an unbounded source a complete separation oracle would suffice to run the rank argument. Merely observing a long stretch of unchanged rank provides no such oracle. This is the same distinction as a recurrence learned from a prefix versus a certified recurrence law in SI.01.

#### Interpretation and limits

This result treats an infinite **family of operators on finitely many coordinates**. It does not discretize arbitrary continuous fields or prove norm convergence. A comparison with the spectral chapters is useful. A finite probe basis is exact here because it separates a finite-dimensional function space. In the one-plaquette estimates the discarded part is infinite-dimensional, so the proof instead needs a quadratic-form estimate on its full response. In both settings the decisive premise is a law about what the unobserved part can return.

## SI.21 — Certified recovery, obstruction and the counting tree

### Discovering and refuting sufficient pivot equations

Fix a supplied block map $g:I\to B$ and a covering list of $m$ coordinates. Let $X_a$ denote the vectors supported on block $a$. A `CrossPoly` is a list of products $x_i x_j$ with $g(i)\ne g(j)$ and an arbitrary affine Boolean tail. Repetition is permitted. A flat predicate $P$ supplies optional additional affine constraints. The empty set is flat. Write $Z$ for the assignments in $P$ on which every source equation vanishes.

**Theorem, `Joint.count_or_obstruction`.** Given finite covering lists of coordinates and source indices, the executable `completeTest` decides whether every requested cross-block product is an XOR of source rows up to an affine remainder. The proof gives the following two outcomes.

- Acceptance implies a disjoint affine partition of $Z$ into at most $m^3+1$ pieces, a tally of its exact size $n$, and equivalences between $n=0$ and inconsistency and between $n>0$ and satisfiability.
- Rejection gives a particular cross-block product and a list of at most $m^2$ ordered coordinate pairs. The parity of its polar entries is zero for every source row and one for that product. No combination of the rows plus any affine function can give this product.

The rejection conclusion concerns this frame and this kind of lift. A rejected system can be satisfiable. It may still be tractable by joint forms, a different frame, or independent components. Where the raw equations originally have a different representation, `on_original` requires mutually inverse coordinate maps and an exact equivalence binding the transformed predicates to the input. The executable procedure assumes the given frame. The separate endomorphism and center construction in SI.17 remains a written argument with Python tests.

#### Recover a row or prove its absence

For a Boolean function set

$$
B_f(i,j)=f(0)+f(e_i)+f(e_j)+f(e_i+e_j).
$$

The map $f\mapsto B_f$ commutes with XOR. For quadratic bits, $B_f=0$ exactly when $f$ is affine. The kernel proof first extends the derivative identity from the coordinate directions and then to arbitrary translations. The table of products is therefore a faithful representation of quadratic bits modulo affine functions.

Request $T=x_i\sum_{j\in J} x_j$, with all neighbors outside block $g(i)$. The executable function `discover` takes the coordinate list, source list, source equations, pivot and neighbor list. It solves for $B_T$ in the span of $B_{Q_k}$. The algorithm maintains provenance as lists of original indices. A symmetric difference operation cancels two occurrences of an index. On success it returns a duplicate-free word $w$ of length at most the supplied source-list length. Its exact affine remainder is

$$
L(x)=T(x)+\sum_{k\in w}Q_k(x).
$$

Using $T=L$ as a branch constraint is justified on every source solution. All original rows remain in the residual predicate. A successful lift need not generate every equation.

The proof of `Acquire.solve_spec` explains the dual answer without appealing to a trusted linear algebra library. At a coordinate $a$, if all current rows vanish and the target has a one, evaluation at $a$ separates them. If the target also vanishes, recurse. Otherwise choose a pivot $p$ equal to one at $a$ and apply

$$
E(v)=v+v_a p
$$

to every row and the target. Recurse on the remaining coordinates. A successful combination lifts by adding the pivot when necessary. A separating functional $\lambda$ lifts through $E$ by the exact transpose rule

$$
\lambda E=\lambda+\lambda(p)e_a^*.
$$

The separator continues to annihilate every original row and still evaluates to one on the target. At most one coordinate is appended at each step. `dual_size` gives the bound on length. `discover_spec` and `found_iff` prove soundness and completeness, including duplicate or reordered coordinate probes and repeated source letters. `fuse_min_support` concerns formal words under all letter valuations. Additional compression can occur when the particular rows obey further relations.

#### A case where the joint relation survives

Take the three bits $x,y,z$ with blocks $\{x\}$ and $\{y,z\}$. Start with $q_0=xy+xz$ and $q_1=xz$.

| Request | Original family | Family with only $q_0$ |
|---|---|---|
| $xy$ | $q_0+q_1$ | Refuted by the two columns $(x,y),(x,z)$ |
| $x(y+z)$ | $q_0$ | $q_0$ |
| Complete frame | Accepted | Rejected |

On the reduced source the two columns sum to zero for $q_0$ and one for $xy$. This is the returned separator. The full system has four solutions with $x=0$ and one with $x=1$. Lean computes the positive and negative certificates by kernel reduction in `AcqDemo` and separately enumerates the five assignments. The theorem `five_tally` links that count to the certified partition. `ProbeTests` exhibits a failed lift that passes zero and singleton probes, and another situation where dropping the residual accepts a false witness.

#### The relation between the children

Let the current nonempty affine slice have direction space $S$. Set

$$
d=\dim S,\qquad w=\min_a (d-\dim(S\cap X_a)).
$$

Choose a block attaining the minimum. Whenever $w>0$ some genuinely varying coordinate $i$ lies outside that block. Available pivot relations have the form $x_i N_{ij}(x)=L_{ij}(x)$, with $N_{ij}$ linear and zero on $X_{g(i)}$, and $L_{ij}$ affine on all coordinates. Use the joint kernel $K_i=\bigcap_j\ker N_{ij}$. For the general result assume

$$
\dim K_i\le\dim X_{g(i)}+h+1
$$

for every pivot. Complete recovery gives $K_i=X_{g(i)}$ and $h=0$. Even one additional blind direction per pivot is free in this estimate. The menu theorem `acquired_count` allows any proposed family of neighbor lists and acquires the available rows. The deficiency hypothesis for that menu must be established separately.

Set $x_i$ first to zero and then to one and impose the corresponding linearized rows. Let $T,U$ be the children's direction spaces, ordered by dimensions $a\ge b$, with widths $u,v$. An inconsistent child contributes the zero space. Both spaces lie in $S\cap\ker e_i^*$, of dimension at most $d-1$. For a common direction $r$, the zero child gives $\Delta_r L_{ij}=0$. The one child gives $\Delta_r L_{ij}=N_{ij}(r)$. The difference of an affine function is independent of the starting point. Consequently $T\cap U\subseteq K_i$, even when the children have different base points.

Write $C=T\cap U$ and $X=X_{g(i)}$. Since $X\subseteq K_i$,

$$
\dim C\le\dim(C\cap X)+h+1.
$$

The chosen pivot block is disjoint from the maximizing block, giving $\dim(S\cap X)\le w$. Also $\dim(U\cap X)\le b-v$. Combining both bounds with $a+b\le d-1+\dim C$ yields

$$
a+b\le d+w+h,\qquad a+v\le d+h,\qquad a<d,\qquad u,v\le w.
$$

The final inequality uses monotonicity of the external projection dimensions. Lean derives these facts from Boolean space axioms and the given rows in `ordered_children`. They are no longer supplied arithmetic premises.

#### Why this bounds the whole tree

Use truncated subtraction and put

$$
\Phi(S)=(d-2h)_+^2(w-h)_+ .
$$

At a legal fork $d>2h$ and $w>h$. If $a\le2h$, both child costs vanish. Otherwise write $A=a-2h$, $B=(b-2h)_+$, $W=w-h$, $V=(v-h)_+$ and $p=d-a\ge1$. The inequalities give $B\le A$, $B\le p+W$, $V\le p$ and $V\le W$. Thus $BV\le2pW$ and

$$
\Phi(T)+\Phi(U)\le A^2W+2ApW < (A+p)^2W=\Phi(S).
$$

One unit of integer potential pays for each internal node. The tree has at most $\Phi(S)+1\le m^3+1$ leaves and at most $2(m^3+1)-1$ nodes. `run_exists` establishes existence and `run_bound` applies to every legal run. `finite_horizon` and `no_infinite_trap` also instantiate the earlier finite-decision formalism. They exclude an invariant obstruction to reaching an empty or narrow slice, even one defined by an arbitrary predicate on slices.

A narrow leaf has $w\le 2h$. Split on a separating list of outside coordinates, giving at most $2^w$ disjoint slices. Only one block varies on each slice. Every cross product there is affine, so the original residual can be imposed exactly. A nonempty flat of dimension $r$ contributes $2^r$ distinct witnesses. Empty leaves contribute zero. The result is

$$
k\le (m^3+1)4^h,\qquad n=\sum_{\text{nonempty leaves}}2^{r_\ell}\le 2^m.
$$

`polynomial_budget` gives an explicit polynomial size bound when $2^h\le(m+1)^c$ for fixed $c$. `HasCount` uses a duplicate-free witness list as a mathematical specification. A `Tally` verifies a decomposition without requiring that list as input. The abstract tree and dimension arguments use classical existence. Their size bounds alone are not a verified running-time analysis.

#### Removing many equations without increasing the exponent

On two blocks of $t$ bits remove the perfect matching. For each pivot the only invisible off-block coordinate is its mate. `matching_dimension` proves the blind dimension is exactly one above the block dimension. This gives $h=0$ for all $t$ with arbitrary affine right sides and any affine side predicate. For zero right sides and no other restrictions, all assignments supported on a single block survive. The additional assignments have exactly one matched pair active. The count is

$$
1+2(2^t-1)+t.
$$

At $t=12$, `count_8203` proves the count is 8,203. The control parameter is the dimension of the directions missed together at a pivot. The total number of removed equations can grow without increasing that parameter.

## SI.22 — Optimal affine partitions of three blocks

### The exact minimum after mixing coordinates

Let $A,B,C$ be disjoint coordinate blocks, each of dimension $t\ge1$. Impose $x_i x_j=0$ across every pair of distinct blocks. The solution set is $Z=A\cup B\cup C$ in the direct sum. We use the term *partition* for a family of disjoint affine subsets whose union is exactly $Z$. The Lean type `Cover` permits empty leaves and charges one for each.

**Theorem, `three_optimum`.** The minimum size of such a partition is $2t$. This optimizes over all affine partitions, beyond the partitions obtained by following a specified pivot policy.

#### Upper bound

Retain $A$ whole, including the origin. The nonzero vectors of $B$ partition by their first live coordinate. This gives $t$ affine sets of sizes $2^{t-1},2^{t-2},\dots,1$. Do the same for $C$. The direct construction uses $1+2t$ leaves. Pair the two remaining singleton points, one from each block. Over $\mathbb F_2$ any two distinct points are a complete affine line. Replacing the two singletons by this line gives $2t$ leaves. `PairCover` implements this construction with an equivalent coordinate order.

#### Lower bound

A mixed affine subset of $Z$ has only two points. For example take nonzero $b\in B$ and $c\in C$. If a third distinct point $z$ lay in the subset, ternary closure would require $b+c+z$ to lie in it. When $z$ is in $B$ or $C$, at least two nonzero components survive. When $z$ is in $A$, including zero, the components in $B,C$ survive. Every case violates the equations. This is the content of `leaf_shape`.

In any partition choose the leaf containing zero. It belongs to a single block, say $A$, with arbitrary choice if it is just zero. The remaining $k-1$ leaves must cover $2^t-1$ nonzero points in $B$ and the same number in $C$. Assign cost one to each singleton contribution and two to each larger power-of-two contribution. A pure leaf contributes to at most one of $B,C$. A mixed leaf contributes at most two singletons. Thus total cost is at most $2(k-1)$.

For a nonnegative integer $r$ write

$$
b(r)=(r\bmod 2)+2\,\operatorname{popcount}(\lfloor r/2\rfloor).
$$

Grouping equal powers of two into one higher power never increases cost. Two singletons merge at equal cost, and all higher carries save cost. The binary expansion therefore gives a lower bound for any such list of summands. Each punctured block needs cost at least $b(2^t-1)=2t-1$. Hence

$$
2(k-1)\ge 2(2t-1),\qquad k\ge 2t .
$$

`BitPrice` proves the carry bound. `PriceLower` proves the assignment of two simultaneous costs by induction over disjoint partitions, including empty leaves and all possible locations of the zero leaf. The optimum depends on disjointness. With overlaps permitted the three whole blocks cover $Z$. They all contain zero and adding their sizes overcounts it.

#### The 24-bit demonstration

At $t=8$, the count is $1+3(2^8-1)=766$. The earlier coordinate-pivot run used 17 leaves. The new optimum is 16 in the larger class of all disjoint affine partitions. No claim is made that the earlier branching algorithm itself produces 16 leaves.

Index bits by $(a,j)$ with $a=0,1,2$ and $0\le j<8$. Put

$$
s(x)=1+x_{00}+x_{10}+x_{20}+x_{21},\qquad M(x)_i=x_i+s(x).
$$

The four added copies of $s(x)$ cancel in $s(M(x))$, so $M^2=I$. Every output bit responds to flipping the first bit in either other block. The preimage $M^{-1}(Z)$ is genuinely different from $Z$, since zero no longer satisfies the transformed equations. The affine involution transports every partition both ways, preserving its number of pieces. The same bijection transports the count.

`demo_optimal` proves that for every covering list of these coordinates a tally with 16 pieces and count 766 exists. For every other tally, the piece count is at least 16 and the answer is exactly 766. This explicit mixing is a separate demonstration from the randomly generated scramblings of SI.17.

#### Distinguish the structural invariant from the answer

Flip the right side for one unordered cross pair to one, in both orientations. Both endpoints must be one. Every other coordinate is forced to zero by a cross constraint against an endpoint. The altered system has precisely one solution. Every second difference is unchanged. `same_polar_different_counts` proves both counts and row-polar equality in one statement. Thus a polar certificate can discover an appropriate method without determining the output. The affine information and residual equations still matter.

#### Literature comparison

The classical punctured-space covering problem is a close relative. [Bishnoi and collaborators, Subspace coverings with multiplicities](https://arxiv.org/abs/2101.11947) treat affine covering with specified multiplicities and codimensions. The three-block argument above instead optimizes disjoint variable-dimension pieces across a union whose blocks share the origin. The cross-block two-point lines are precisely what a separate punctured-block count would fail to price. This comparison establishes context only. We make no priority claim.

## SI.23 — When multiplication replaces partitioning

### When to replace a partition by a product

The following small system is an exact obstruction to relying exclusively on affine leaves. On $2r$ bits require $x_i\lor y_i$ for each independent pair. There are $3^r$ witnesses. The projection of an affine subset onto one pair cannot contain all three allowed patterns $10,01,11$. Their ternary XOR is the forbidden $00$. Each projection has at most two possible patterns, so the whole subset has size at most $2^r$. Even with overlaps, an exact cover by $k$ affine subsets requires

$$
k2^r\ge 3^r.
$$

`cartesian_count`, `pair_obstruction`, `pair_leaf` and `pair_overlap_barrier` prove this for any finite index type listed once. The family is easy to count by independent multiplication. This is an exponential lower bound for a representation and a positive reason to enlarge the set of legal operations.

#### An exact rule for changing representation

For a finite relation $R\subseteq X\times Y$ put $U=\pi_X R$, $V=\pi_Y R$. Let the sizes of $R,U,V$ be $k,m,n$. Then

$$
k\le mn,\qquad
k=mn\iff
\forall (x,y),(x',y')\in R,\quad (x,y')\in R .
$$

The implication to exchange is forced by the inclusion $R\subseteq U\times V$ and equality of finite cardinalities. For the converse, any $x\in U$ and $y'\in V$ have separate witnessing pairs. Exchange produces the common witness. Lean proves this for Boolean vectors over disjoint coordinate types in `product_sharp`, including empty relations. `hasCount_product` supplies multiplication and `product_positive` its decision consequence.

A diagonal $D=\{(x,x):x\in U\}$ and $U\times U$ have identical marginal projections. Their counts are $m$ and $m^2$. The involution $(x,y)\mapsto(x,y+f(x))$ can expose hidden independence. With $f(x)=x$ the diagonal becomes $U\times\{0\}$. `xor_product` allows any given Boolean-vector function $f$, since triangular XOR is invertible without assumptions on $f$. An arbitrary such map need not preserve affine pieces. The mixed optimum in SI.22 uses the stronger affine hypothesis.

This gives three precise composition rules. Add only after disjoint union has been certified. Multiply only after Cartesian independence, equivalently exchange closure, has been established. Change coordinates only with a proved binding and the structure required by the receiver. For a classical reversible XOR circuit the triangular map is a permutation of computational basis labels. A claim about quantum interference would require separate amplitude and phase data. A relation between solution counts alone cannot verify a general quantum circuit or its optimal gate cost.

#### What the result leaves to acquire

An unrestricted representation theorem would need a rule that finds the profitable decomposition from the source, proves it complete, and controls *all* recursive work. An arbitrary solution relation can hide the cost of deciding a product split. Even a compact expression can be expensive to find. The precise opportunity is to certify product splits from source identities before producing all affine leaves, then use the joint branch bound on the interacting factors. The development proves sound operations and a necessary-and-sufficient semantic test. It supplies no uniform polynomial procedure to discover such decompositions for arbitrary SAT instances. There is no implication here settling P versus NP.

#### Reading the formal evidence

- Begin with `SI17Audit.lean`, particularly `count_or_obstruction` and `demo_optimal`. The first is a recognition dichotomy and the second is a sharp optimizing statement.
- For the infinite-family theorem follow `InfiniteRows.lean` to `Windows.lean` and `ThinRows.lean`. For executable recognition follow `FromSource.lean` to `Discover.lean` and `Acquire.lean`.
- For the branch proof follow `SI17.lean` to `Plan.lean`, `JointBound.lean` and `PartialRows.lean`. For the exact optimum follow `MixedDemo.lean` to `PriceLower.lean`, `PairCover.lean` and `BitPrice.lean`.
- `evidence/counting_index.json` links each new public theorem to its source, line range, module imports and project dependencies. `evidence/lean_receipt.json` records the elaborated signatures, axiom sets and build outputs. `evidence/replay.json` is a separate record of finite application tests.

The audit checks all 237 new public declarations in 37 modules and 87 retained declarations in 13 earlier modules. These counts include supporting lemmas and examples. They are not counts of distinct research breakthroughs. All proof modules in this auxiliary build use the Lean 4.19 standard distribution. The unchanged core workbench has separate historical evidence. Its full Mathlib build is outside this replay.
