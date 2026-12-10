# From quadratic equations to exact counts

[Application and replay guide](../applications/sufficient_interfaces/README.md) · [Aggregate Lean theorem](../applications/sufficient_interfaces/formal/SI17Audit.lean) · [Theorem index](../applications/sufficient_interfaces/evidence/counting_index.json)

This continuation of [SI.13–19](FINITE_OBSERVATIONS_AND_LIMITS.md) closes the structural counting proof of SI.17 for Boolean equations in a supplied frame. SI.20 proves a finite determination theorem. SI.21 connects executable recovery to the recursive bound. SI.22 gives a sharp example. SI.23 tests which operations the representation must allow. SI.24 adds executable counting and circuit witnesses. SI.25–27 test the approach on P versus NP. [Resolution](../applications/sufficient_interfaces/formal/Resolution.lean) collects the exact implications. The open complexity question remains. All new formal names are in the Joint namespace.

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

## SI.24 — Executable quadratic counting and circuit witnesses

### From a counting theorem to executable decision and witness recovery

SI.21 gave an executable test for the presence of certain equations and a structural bound for a specified branching argument. Here the computation itself is a Lean function. Run `Joint.Exec.solve` on a duplicate-free list of all Boolean coordinates and a list of quadratic Boolean functions required to vanish. The result has a count, a number of leaves, a number of affine substitutions and a point. Read the point only when the count is positive.

#### Contract

Let $Q$ be the supplied list of functions on $\mathbb F_2^n$. The system is $\forall q\in Q,\ q(x)=0$. Write $(c,L,p,x)$ for the four output fields. `solve_correct` and `solve_certified` prove all of the following.

- The original set of solutions admits a disjoint tally with $L$ affine leaves, including any empty leaves. Its exact cardinality is $c$.
- $c=0$ iff the system is inconsistent. $c>0$ iff the returned point satisfies all rows.
- $L+p\le 2^n$ and the count needs at most $n+1$ binary digits with the convention that zero uses one digit.

The type of a row is a function. Its degree promise is proved separately. The program cannot infer a global degree promise by a handful of queries. It does use the promise to certify a local test. The executable policy here scans for affine rows, substitutes pivots and otherwise splits on a bit. The polynomial tree bound of SI.21 concerns the structured policy with its prescribed pivots. Transferring that running time to this implementation without a policy comparison would be invalid.

#### Why the executable algorithm terminates and tells the truth

The active support shrinks by one at each step. All coordinates outside it are set to zero in the residual system. Evaluating a quadratic on zero, unit vectors and sums of two distinct unit vectors determines its restriction. A constant one row kills a branch. An all-zero system contributes the entire supported cube. If an affine equation $g$ changes when coordinate $i$ flips, its unique satisfying extension is $x_i=g(x\text{ with bit }i\text{ cleared})$. Substitute this expression in all remaining rows. Affine substitution preserves degree at most two. The inverse projection simply clears the recovered bit. `forced_cover_iff` preserves the attainable disjoint partition sizes on this branch. Without an affine pivot, fix one bit each way. The two images are disjoint, the counts add and the program returns a witness from a positive child. The depth bound follows from support loss. In a pivot step one adds one to the child's resource count and in a split one adds the two child counts. No upper bound on the cost of evaluating an arbitrary input function is hidden in the tree measure.

Normalization clears the eliminated coordinate even inside functions used by later tests. The unnormalized alternative remains correct under its contract. On $x=y$, $xy=1$, $z^2=1$, the raw version needs two leaves and two substitutions. The normalized version needs one leaf and three substitutions. Both counts equal one. The three-bit test `both_stats` recovers five solutions from the rows $xy+xz,xz$. Dropping the second row leaves six. A nonzero cubic $xyz$ evades the low-weight probes and makes the reported eight unsound. Duplicating the sole coordinate makes an unconstrained two-state problem appear to have four states. `cubic_breaker` and `duplicate_breaker` prove the failures in the kernel.

#### Circuits and a cost check

`Net` builds an acyclic typed graph by introducing one fresh output at each gate. The library supplies AND, XOR and NOT gates and accepts other gate functions with a quadratic proof. Introduce $y_g+g(x)=0$ for each output and pin the desired output to one. Each accepting input extends uniquely and every solution of the pinned graph decodes to an accepting input. `net_correct` certifies the resulting executable count, decision, decoded input, forward re-evaluation, and $L+p\le 2^{n+\#\text{gates}}$. `nand_three` checks a small instance by kernel reduction. This is a semantic circuit model. Complexity claims about conventional encodings require charging every gate and every operation.

| Input and order | Count | Leaves | Pivots | Evidence |
|---|---:|---:|---:|---|
| 24 bits, 192 complete cross products | 766 | 17 | 192 | Evaluated Lean program |
| Same solution family after affine mixing, four mixing inputs first | 766 | 22 | 207 | Evaluated Lean program |
| Either representation, best disjoint affine partition | 766 | 16 | — | Existence and lower bound proved in Lean |

`actual_766`, `actual_mixed` and `gateFirst24_correct` give kernel guarantees for the count and witness and the lower cost bound. The particular operational statistics in the first two rows are measurements. The two timed runs took about 14 and 122 seconds in this environment. An earlier unnormalized mixed run in the original block order was stopped after 110 seconds. No ratio between unlike policies is a complexity estimate. A known invertible mixing map allows `solve_through` to solve in the original frame and move a witness back. Frame acquisition is a separate cost.

For $r$ independent clauses $u_i\lor v_i$ the model count is $3^r$. `actual_exponential` proves that even this executable solver needs $L 2^r\ge 3^r$, whereas the direct product evaluator computes $3^r$. A lower bound for the leaves is compatible with an easy decision and an easy count. This is why the next two sections separate the cost of a representation from the cost of its consequence.

## SI.25 — Quadratic graphs and the exact MAX-3-SAT price

### What an optimal affine representation knows about a formula

Let $f:\mathbb F_2^n\to\mathbb F_2^J$. A flat is a set closed under $x+y+z$ for all triples of its points. A nonempty flat is an affine subspace. A region of a map is an input flat on which the map respects this ternary operation. Cost is the smallest number of disjoint regions partitioning all inputs. In `graph_cover_iff` this is exactly the minimum disjoint affine partition of the graph of $f$. The projection to inputs is injective on the graph. Its inverse $x\mapsto(x,f(x))$ respects ternary sums on a region. `restricted_graph_iff` works for any predicate selecting inputs. This equivalence specifies what has to be preserved when a description is changed.

#### An extremum for every vector of quadratics

For coordinatewise quadratic $f$, form its polarization
$$B_f(u,v)=f(u+v)+f(u)+f(v)+f(0).$$
Write $\alpha(f)$ for the maximum dimension of a subspace $S$ with $B_f(S,S)=0$. Then
$$C(f)=2^{n-\alpha(f)}.$$
The same lower bound applies to arbitrary exact overlapping covers. The output index set may be infinite. Existence of an extremizing subspace follows from the bounded set of attainable dimensions. This reasoning does not enumerate infinite outputs or find the optimum efficiently.

Here is the proof verified by `best_isotropic` and `quadratic_optimum`. The derivative in every direction of a quadratic is affine. Its ternary identity says that translating an affine restriction by an arbitrary vector gives another affine restriction. Thus translating a nonempty patch to zero gives a common isotropic space. No patch has more than $2^{\alpha(f)}$ inputs. A union bound gives the lower bound even if patches overlap. Conversely all cosets of an extremizing space work. `translated_budget` constructs them by adjoining one independent direction at a time. The upper and lower arguments identify the same quantity from opposite sides.

For $r$ independent AND gates this costs exactly $2^r$ pieces for a graph of $4^r$ points. The triangular map $(x,y)\mapsto(x,y+f(x))$ is its own inverse. It sends a graph to $y=0$ in one step. `reset_involution`, `reset_spec` and `graph_optimum` check the example. The changed cost is lawful because the transformation is nonlinear. An output query now evaluates $f$ again. If acceptance required a predicate $A(x,y)$ on the original graph, the transformed predicate on the zero plane is $A(x,f(x))$. Discarding that predicate would solve a different problem.

#### The exact reduction

For a finite loopless graph $G$ on $n$ vertices let $f_G$ list $x_i x_j$ on edges and zero on nonedges, using ordered pairs. Denote the minimum vertex cover size by $\tau(G)$. Then $C(f_G)=2^{\tau(G)}$.

Fixing a cover makes each product affine. Conversely every flat of dimension $d$ has $d$ actual coordinates realizing all assignments together. This follows by choosing a live direction, restricting its pivot coordinate to zero, and continuing. Two such coordinates cannot be adjacent on a region. At their projected corners $00,10,01$ the product vanishes, whereas their ternary sum has product one. The complement of the projected coordinates is therefore a vertex cover. This is a constructive mathematical reason why rotating the inputs does not evade the bound. The existence arguments use classical reasoning. See `projection_basis`, `vertex_of_flat` and `vertex_optimum`.

Given a three-slot formula $F$ on $m$ clauses, put one vertex at each literal occurrence. Make the three in a clause a clique. Across clauses join opposite signs of the same variable. An independent set selects at most one literal per clause and these choices can all be made true. An assignment gives an independent set by choosing one true occurrence per satisfied clause. This works with repeated literals, tautologies and zero clauses. If $M$ is the maximum number of satisfied clauses, the following three equalities hold simultaneously.

$$\alpha(f_{G_F})=M,\qquad \tau(G_F)=3m-M,\qquad C(f_{G_F})=2^{3m-M}.$$

`max_isotropic_score` equates the two extrema. `score_and_optimum` gives optimal witnesses and both inequalities for cost. `sat_price` yields
$$F\text{ satisfiable}\quad\Longleftrightarrow\quad C(f_{G_F})\le 2^{2m}.$$
Each additional unavoidable unsatisfied clause doubles the price. A two-clause example with both clauses requiring $x$ costs 16. Changing the second to require $\neg x$ costs 32. The threshold uses $2m+1$ bits. The construction has $3m$ inputs and at most $9m^2$ ordered output entries. A compact formula and a binary threshold suffice to ask the question.

#### Amplification and the exact endpoint

The vertex cover prices of disjoint graphs add. On $r>0$ copies the cost is $C_r=2^{r(3m-M)}$. If $C_r\le z<2^r C_r$, then
$$M=3m-\left\lfloor \frac{\lfloor\log_2 z\rfloor}{r}\right\rfloor.$$
The computation uses the leading bit index and integer division. `decode_max` proves the score equality. At the inclusive endpoint the two example formulas share a valid estimate $z=2^{5r}$. `no_inclusive_decoder` excludes any rule of $z$ alone at fixed sizes. `extra_copy_sat` repairs the decision test by increasing the number of copies by one while holding the factor fixed.

#### What this means for P versus NP

In the conventional finite bit encoding the graph threshold problem on this family lies in NP. One can provide the short vertex cover and verify it by scanning the edges. The many-one reduction above from 3-SAT is polynomial in the explicit input size. Together these give NP-completeness of the exact threshold problem for graph products. The reduction also shows why approximating the numerical price could suffice. With $r$ polynomial in $m$ the construction and the integer threshold still have polynomial descriptions. Computing all the affine pieces would defeat the purpose. Lean proves the combinatorial implications. This project has no formal Turing-machine cost calculus for the outside complexity classification.

The graph-to-isotropic-space connection has a direct precedent in [Bei, Chen, Guan, Qiao and Sun](https://arxiv.org/abs/1904.03950). The occurrence graph uses the classical 3-SAT independent-set construction. The [official Clay formulation](https://www.claymath.org/millennium/p-vs-np/) asks about uniform computation. Neither an existence proof for a short witness nor a lower bound in one representation model answers that question. No priority claim is attached to the conjunction of results here.

## SI.26 — A sharp joint error threshold

### A sharp threshold for errors in an entire vector of edge products

Let $g$ be any predictor on $\mathbb F_2^n$ affine on each of $k$ disjoint affine regions covering the inputs. Measure the joint error
$$b=|\{x:g(x)\ne f_G(x)\}|,\qquad \epsilon=b/2^n.$$
A single wrong output bit makes the entire input bad. Separate coordinatewise guarantees do not imply this error rate. The regions must be affine subsets of the input cube. Allowing a general circuit for assigning inputs to otherwise affine formulas changes the problem.

**The quantitative inequality.** For every finite loopless graph,
$$2^n\ \le\ k\,2^{n-\tau(G)}+2b,\qquad k\ \ge\ (1-2\epsilon)\,2^{\tau(G)}.$$
`flip_regions` proves the integer inequality for every lower bound on $\tau$. At $\epsilon<1/4$, taking the ceiling of the binary logarithm of the minimum achievable $k$ recovers $\tau(G)$ exactly. The shape of the error set is unrestricted. Both the predictors and partitions can depend on the input graph.

#### First attempt with the ordinary quadratic distance

On a flat $P$, failure of affinity has a witnessing parallelogram. Its four-corner sum is nonzero. For quadratics, translating all four corners by the same vector leaves their sum unchanged. An affine predictor must miss at least one corner in every translate. The four translates of its error set cover $P$. Thus fewer than $|P|/4$ errors on this flat force the target itself to be affine there. This is the elementary degree-two distance phenomenon for binary Reed–Muller codes. `quarter` proves it for vector-valued functions.

Summing over leaves gives $2^n\le k2^\alpha+4b$ where $\alpha$ is the maximum common isotropic dimension. The inequality is strict for positive $b$ because a bad leaf still receives a positive size allowance. For graph products this preserves every power-of-two threshold up through $\epsilon=1/8$ inclusive. The factor four is the expense of charging all four corners indiscriminately.

#### Improved proof by simultaneous reversal

Fix one nonempty affine input region $P$ and write $b_P$ for its error count. Choose $d=\dim P$ coordinates $L$ whose projection is surjective. Find $u,v\in P$ projecting to all zeros and all ones respectively. The direction $w=u+v$ lies in the direction space of $P$ and flips all $L$ coordinates. For every $x\in P$,
$$g(x+w)+g(x)=g(u)+g(v).$$
For an edge inside $L$, if both evaluations are correct, this implies
$$x_i+x_j=1+g(u)_{ij}+g(v)_{ij}.$$
The right side is fixed over the whole region. This one direction converts all the valid paired observations into simultaneous parity relations.

Keep the coordinates in $L$ and set all others to zero. The resulting vectors satisfying these parity equations form an affine set. On an internal edge parity zero means the product equals the first bit. Parity one means the product vanishes. All external products vanish after masking. The edge map is affine on this masked set, so it has at most $2^{n-\tau(G)}$ points by the vertex argument. The set may be empty.

The full masked cube is contained in the union of that parity set, the masked error list and the masked translation of the error list by $w$. Indeed each masked word has a preimage $x$ by the pivot choice. Either $x$ or $x+w$ is bad, or the pair satisfies every displayed parity. Hence
$$|P|=2^d\le 2^{n-\tau(G)}+2b_P.$$
No inverse of the pivot projection has to be computed. Summing over the partition proves the claim. See `parity_size`, `flip_leaf` and `flip_regions`. The gain from four to two comes from using relations between outputs rather than testing each individual product for a failed parallelogram.

#### Exact tolerance, counterexample and a second layer of approximation

For every $s\ge0$, `noisy_vertex` proves that a predictor of joint error strictly below $1/4$ with at most $2^s$ regions exists iff there is a vertex cover of size at most $s$. If every cover has at least $s+1$ vertices, the lower bound forces $k>2^s$. Conversely an exact representation already suffices. At equality, the one-edge map on two bits is approximated by constant zero with exactly one error in four. Its exact cost is two. `quarter_edge` therefore refutes the inclusive version of this universal threshold. This endpoint example is for the general graph theorem. It does not by itself establish optimality of the tolerance on the narrower family of clause graphs.

Let $K$ be the minimum number of regions with joint error below one quarter for the graph of $r+1$ disjoint copies of the occurrence graph. Suppose only an integer upper estimate $K\le z\le 2^r K$ is available. The following holds, including $r=0$.
$$M\ge 3m-s\quad\Longleftrightarrow\quad z\le 2^{(r+1)s+r}.$$
For the forward direction the exact cost is at most $2^{(r+1)s}$. In the reverse direction $M<3m-s$ makes the exact cost at least $2^{(r+1)(s+1)}$. The noisy cost is strictly greater than half of that value. `noisy_estimate` and `sat_noisy_estimate` establish this claim. In the SAT test take $s=2m$. The tolerance is global across the output of all copies, with uniform inputs. Success on each copy separately does not supply this guarantee.

For $m=2$ and $r=2$, three copies of the satisfiable example have exact price $4096$. The opposing example has exact price $32768$. The decision threshold is $16384$. The upper estimate for the first cannot exceed this value. Even the best noisy representation of the second must exceed it. This reduction exposes the cost of *acquiring* a certified number. No enumeration of the leaves or evaluation of their descriptions is used by the decoder.

## SI.27 — Clause search and the cost of choosing

### Searching the clauses directly and measuring what it costs to choose

The previous reduction asks for a number that determines a global optimum. A decision algorithm may need far less. Here are two verified ways to recover one assignment. One uses a relation computed directly from occurrences. The other consumes coarse conditional information. They agree on satisfiability even if they return different assignments.

#### An executable antichain algorithm

A plan chooses one literal position per clause. A valid plan chooses no conflicting pair. A history $p$ is a list of already chosen occurrences. For every future occurrence $s$, compute
$$A_p(s)=[\text{no member of }p\text{ conflicts with }s].$$
Let $p$ dominate $q$ when $A_q(s)\Rightarrow A_p(s)$ for every remaining occurrence. This is a preorder. It permits replacing $q$ by $p$ for the question of whether *some* completion survives. The mutual compatibility of a proposed future selection depends only on that selection. Every one of its entries allowed by $q$ is also allowed by $p$. It therefore remains valid after replacement. Counts of original histories generally change.

Start with the empty history. For the next clause append each of its allowed positions to each current history. Insert candidates into a list, skipping a candidate already dominated by a retained one and deleting retained elements dominated by a new insertion. The retained list is an antichain and each discarded history has a surviving dominator. Transitivity is essential when a dominator is itself removed. Continue until no clauses remain. Set a variable true if a retained plan chose a positive occurrence of it. All chosen negative literals are true under that assignment because conflicts were excluded.

`frontierAssignment` is total and uses no marginal estimator. `frontier_assignment_sat` proves that it returns a value iff $F$ is satisfiable. `frontier_assignment_sound` verifies every returned assignment against the original clauses. `assignment_iff_budget` shows that existence of this output is precisely the noisy representation threshold in SI.26. The solver never constructs a partition.

For an explicit finite occurrence table and constant-cost indices, a simple implementation with peak surviving width $W$ compares at most $O(W^2)$ candidate pairs per step. A comparison may scan $3m$ future positions against two histories of length at most $m$. This gives a conservative $O(m^3 W^2)$ elementary comparison budget before any bit-cost adjustment. This accounting is a paper bound in that model. The formal development proves the logic and the width traces. It does not certify a machine runtime. No polynomial bound for $W$ is assumed.

#### The importance of arrangement

Consider $a_i\lor b_i\lor b_i$ and $\neg a_i\lor\neg b_i\lor\neg b_i$ for three pairs. The survivors, including the initial state and the state after each step, were checked by Lean reduction.

| Order | Start | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| All positive clauses first | 1 | 2 | 4 | 8 | 4 | 2 | 1 |
| Each positive clause beside its negative mate | 1 | 2 | 1 | 2 | 1 | 2 | 1 |

Each pair requires opposite truth values. After the first $t$ positive clauses of the grouped order, the choices of one variable from each pair yield $2^t$ distinct masks. Each choice rules out its own negative position and leaves the other. Two different choices therefore exclude each other's preferred continuations. With the paired order the two histories agree in future consequences as soon as the pair closes. This general pattern has a direct combinatorial proof. `blocked_width` and `paired_width` check the concrete traces. `pair_diagonal` and `pair_ports` prove the arbitrary-size obstruction for representing every pair of plans across the grouped cut.

More generally let a relation on $m$-bit words be equality, represented as $x=y\iff\exists a\in D,\ L(x,a)\land R(a,y)$. One port serving both $(x,x)$ and $(y,y)$ would accept $(x,y)$. Thus $|D|\ge2^m$ even if a word is allowed many ports. `diagonal_ports` verifies it. The same obstruction occurs on two copies of the tautologies $a_i\lor\neg a_i\lor\neg a_i$. All assignments satisfy them, yet which signed occurrences may be selected together across the cut realizes equality. `repeated_tight` attains the bound. The obstruction is to a particular factorization of the whole continuation relation. A symbolic equality test needs only compare corresponding bits. Exponential cardinality of a port set is compatible with short bit strings and a fast decision.

#### A constant-precision route to an assignment

For a viable prefix with $d>0$ remaining clauses set $N=3^d$. There are $N$ suffix plans before compatibility testing. Give a good completion weight $8N$ and every other one weight 1. Let $G$ be the good count, $G_j$ the good count starting with position $j\in\{0,1,2\}$. The total weight and bin weights are
$$T=N+(8N-1)G,\qquad T_j=N/3+(8N-1)G_j.$$
At least one good suffix implies positive mass and bad weight at most $T/8$. Supply integers $e_j$ with $|T e_j-24T_j|\le T$ and choose any largest estimate. The integer guarantee corresponds to probability error at most $1/24$. No accuracy is required for nonviable prefixes, but the estimator must always return.

First, the general weighted inequality `marginal_max_floor` retains good weight at least $T/6$. This is sharp with bin weights $7,8,9$, of which three units in the first bin are bad, and scores $8,8,8$. Blindly conditioning would leave $3/7$ bad in the first bin. Reweighting at each new prefix re-establishes the premise.

Second, the formula structure gives a stronger conclusion. At a largest estimate either the score is at least eight and its mass is at least $7T/24$, or every score is at most seven and both other masses are at most $8T/24$. Substitution gives
$$(8N-1)(7G-24G_j)\le N.$$
Since $8N-1>N$ and the left factor in parentheses is integral, $24G_j\ge7G$. This is about counts of **literal plans**, which need not have the same multiplicity per assignment. The bound keeps a viable child. Induction for $m$ steps and a final check give a correct decision and explicit witness. `signal_decision`, `signal_witness` and `signal_retention` prove these implications.

The following formula attains the bound.
$$
(\neg y\lor y\lor z)\land(z\lor y\lor\neg y)
\land(\neg z\lor y\lor\neg x)\land(\neg x\lor\neg y\lor x).
$$
Of 81 candidate plans, 24 are good, split $7,8,9$. The totals are $4556,5203,5850$ out of $15609$. The scores $(8,8,8)$ meet the allowance and the specified tie break selects bin zero with 7 plans. `signal_retention_sharp` checks the estimator on every required prefix and the equality case. `referenceEstimate` uses the floor of the scaled ratio and explicitly enumerates $3^d$ suffixes. The integer weights have short descriptions, yet computing the sums remains expensive. A deterministic polynomial-time provider of these scores on the required prefixes would give polynomial-time 3-SAT. A polynomial-time decider need not implement these particular estimates.

#### What probing alone costs

For a deterministic adaptive procedure querying membership of complete ternary words of length $d\ge1$, the exact worst-case cost of selecting a feasible first symbol is $2\cdot3^{d-1}$. Follow the all-false transcript. If its answer is $j$, every word beginning with either other symbol must have been queried, since an unseen singleton would give the identical answers. Choose the last newly probed word among those to force as many queries on a genuinely feasible singleton. Testing both nondefault bins and otherwise returning the default attains the bound. `blind_lower` and `blind_upper` verify this for adaptive trees. A clause algorithm can read the source and is outside this oracle model.

#### Research conclusion

The representational objective has separated into three tasks. Computing a global geometric optimum determines MAX-3-SAT. Estimating the three conditional weights suffices for a search. Dominance between future masks can bypass both, with an explicit width parameter. These are distinct cost claims. The remaining unrestricted task for this last approach is to obtain a polynomially bounded cost including the construction of the order, any changes of coordinates, pruning and witness decoding, or to find a weaker invariant that avoids retaining all incomparable histories. The usual NP-complete formulation requires one uniform algorithm for every encoded formula, with no uncharged oracle or advice. These results prove neither direction of P versus NP.

For context, [Jerrum, Valiant and Vazirani](https://doi.org/10.1016/0304-3975(86)90174-X) relate approximate counting and almost-uniform sampling for self-reducible problems. The deterministic coarse selection guarantee here has a different contract. The equality argument is the usual rectangle lower bound in communication complexity. The local distance result is a degree-two code argument. None of these arguments uses the circulated December proof claims or assumes that any unreviewed formal statement is a theorem.
