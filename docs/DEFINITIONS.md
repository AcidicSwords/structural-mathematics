# Definitions used in the checked proofs

The source editions reuse letters such as `D`, `H` and `C` in different roles. The tables and formulas below fix their meanings locally. The index covers 85 preserved records and ten successor records, CO.01–CO.05 and RC.01–RC.05. Each ledger entry gives the Lean type with all its binders. [Contract index](CONTRACTS.md) · [Declaration ledger](workbench_ledger.json)

## Additive realization and Hankel rank

For integer matrices $T_a$, a row $c$ and a column $b$, let $F(w)=cT_w b$. The reachable lattice $R$ is the integer span of the rows $cT_u$, and the suffix lattice $S$ is the integer span of the columns $T_v b$. The pairing sends $x$ in $R$ to the linear functional $s\mapsto xs$ on $S$. Its image is linearly isomorphic to the span of the actual Hankel rows $v\mapsto F(uv)$. The isomorphism respects each letter action and the output at the empty word. Every word-generated additive realization of $F$ maps onto this image by a unique linear map preserving words, actions and output. The map is injective precisely when the realization's suffix observations separate its states. [Source RR.01](../research/relational_reconstruction/math/THEORY.md) · [Universal quotient and realization](../formal/SpectralCertificates/HankelRealization.lean)

The integer rank of the pairing image equals the least dimension of a rational linear realization. The conclusion includes the zero series. Short words below the respective intrinsic ranks generate both integral lattices. A global integer basis can require combinations of tags. For example, $2e_1,3e_1,e_2$ span $\mathbb Z^2$, and none of the three pairs spans it. [Integral horizon and basis obstruction](../formal/SpectralCertificates/HankelRealization.lean)

Let $s_i$ be the positive Smith factors of the inclusion of the pairing image in the integral dual of $S$. At every positive modulus $m$, the number of distinct additive suffix profiles is $\prod_i m/\gcd(m,s_i)$. With identity action, $c=1$, $b=2$, and $m=6$, the additive profiles have the three constant values $0,2,4$, while every word realizes the constant value $2$. This example fixes the quantifier over states in the counting law. [Modular rank theorem and example](../formal/SpectralCertificates/HankelRealization.lean)

## Contextual observations and exact realizations

Let $X$ be a state type, $A$ an action type, $T_a:X\to X$ a deterministic transition for each action, and $q:X\to Y$ the protected observation. These objects need not be finite or topological.

| Object | Exact definition |
|---|---|
| Chronological execution | $\operatorname{run}(x,[]) = x$ and $\operatorname{run}(x,a::w)=\operatorname{run}(T_a x,w)$. The first list element acts first. |
| Behavior | $\beta(x)(w)=q(\operatorname{run}(x,w))$, for every finite word $w$. The empty word includes the current observation. |
| Contextual equivalence | $x\sim y$ means $\beta(x)=\beta(y)$. Equality of $q(x)$ and $q(y)$ alone is a necessary condition, not in general a sufficient one. |
| Exact realization | An encoding $e:X\to M$, updates $\widehat T_a:M\to M$, and an output $\widehat q:M\to Y$ satisfying $e(T_a x)=\widehat T_a(e(x))$ and $\widehat q(e(x))=q(x)$. These equations hold for every supplied state and action. |
| Canonical realization | The set $\beta(X)$ of attained behavior functions, with update $f\mapsto(w\mapsto f(a::w))$ and output $f\mapsto f([])$. Every attained exact representation $e(X)$ has a unique surjection to $\beta(X)$ respecting the encoded behaviors. |
| Prefix equivalence | `Observation.PrefixEq T q n x y` requires agreement for **all words of length at most $n$**, including the empty word. It differs by one from the strict word-span convention below. |

CO.01 proves that a finite exact realization exists precisely when $\beta(X)$ is finite, and gives the corresponding cardinal lower bound. This is a minimality statement about exact representations of all future observations. It does not provide an algorithm for acquiring $\beta(X)$ from an arbitrary description of $T$ and $q$.

CO.02's plateau certificate is the global assertion $\forall x,y,\;x\sim_n y\iff x\sim_{n+1}y$. Under this hypothesis $\sim_n$ already equals full contextual equivalence. Agreement at two consecutive horizons for one pair is insufficient. For binary streams with shift as the transition and head as the observation, contextual equivalence is equality of the entire stream; no fixed finite horizon distinguishes all streams. [Definitions and 19 checked theorems](../formal/SpectralCertificates/ContextualObservation.lean)

## Linear detectors and uniform precision

Let $R$ be a commutative ring and $V$ an $R$-module. A detector is an $R$-linear map $f:V\to R$. For a set $F$ of detectors and an ideal $I\subseteq R$, define

$$
x\equiv_{F,I}y
\quad\Longleftrightarrow\quad
\forall f\in F,\;f(x-y)\in I.
$$

The detectors satisfying $f(x-y)\in I$ form an $R$-submodule. It follows that $\operatorname{span}_R(F)=\operatorname{span}_R(G)$ gives $\equiv_{F,I}=\equiv_{G,I}$ **for every ideal $I$ and every input pair simultaneously**. The zero ideal means exact detector equality; a power of a maximal ideal gives a particular precision convention when the ring supports it.

For the horizon theorem, $R$ is a commutative local ring and $D$ is a supplied finite free detector module of rank $r$. It has integral updates $U_a:D\to D$, seeds generating $D$ under all words, and a linear interpretation $\iota:D\to(V\to_R R)$. To connect these objects to actual state updates $T_a:V\to V$, the formal theorem requires

$$
\iota(U_a d)=\iota(d)\circ T_a
\qquad\text{for every }a,d.
$$

Pullback reverses a chronological state word; the checked interpretation lemma accounts for that reversal. Under these hypotheses, the seed observations after **all words of length strictly less than $r$** determine every future seed observation modulo any ideal. The same rank horizon works at all ideal precisions and includes rank zero. It is a bound on word length. A finite enumeration additionally needs finite action and seed choices, and the theorem does not construct the finite free module from an ambient valuation estimate. [CO.03 and nine checked theorems](../formal/SpectralCertificates/ObservableSpan.lean)

## Words and valuations

| Object | Definition in the workbench |
|---|---|
| Parent word | A finite ordered list of action labels. Products use written order for row actions. The empty list evaluates to the identity. |
| Integral coefficients | For an additive valuation $v$ of a field $K$ with values in `WithTop ℚ`, the ring $O$ consists of the $z$ with $v(z)\ge 0$. The rational model sends zero to $+\infty$ and each nonzero rational to its ordinary `padicValRat`. For prime $p$, $v_p(p)=1$. |
| Entry order | The minimum of $v(X_{ij})$ over the finite matrix entries. The minimum of an empty index set is $+\infty$. Over a field the entry order is $+\infty$ exactly for the zero matrix. |
| Integral entry ball | For threshold $t$, all matrices whose entries have valuation at least $t$. Closure under sums uses the ultrametric inequality. Closure under $O$-multiples uses nonnegative coefficient valuation. |
| Normalized parent | Choose a positive common denominator $D$, units $\pi ,p$ in the extension with $\pi ^D=p$ and $v(\pi )=1/D$. For $q_a=n_a/D$, set $A_a=\pi ^{-n_a}T_a$. Integer numerators and strengths may be negative. |
| Normalized port | If the original error is $p^{M_j}b_j c_j$, its normalized factor is $F_j=\pi ^{D M_j-n_a}b_j c_j$ for its parent $a$. The scalar has valuation $M_j-q_a$. The theorem takes the chosen field, units and valuation as inputs. |

The formal coefficient restriction uses a unital homomorphism into $O$. A valuation-preserving embedding of fields restricts to `mapIntegral` between their rings of integers. Choosing the identity gives all coefficients in the extension. Choosing the rational valuation ring and an embedding extending its valuation gives the rational coefficient case. [Valuations and affine choices](../formal/SpectralCertificates/Switching.lean) · [Rational order and normalization](../formal/SpectralCertificates/TaggedSwitching.lean)

### RS.01

For each parent $a$ with finite error index set $J_a$, the following are sets of full matrices.

| Set | Its elements |
|---|---|
| Augmented letters $G_a$ | $A_a$ and each raw error $F_j$, for $j\in J_a$ |
| Actual affine letters $L_a$ | $A_a+\sum _{j\in J_a} z_jF_j$, with the allowed integral coefficients |
| Unit variants $V_a$ | $A_a$ and each $A_a+F_j$ |

For a parent word $w$, `products L w` selects one matrix at each position independently and multiplies them in order. Thus repeated occurrences of the same parent can use different coefficients. The least entry order of the actual products equals the least entry order of the augmented products, and an actual product made of unit variants attains it. If $J_a$ is empty the three sets consist of the nominal letter. The fixed-word equality preserves every prescribed lower bound, hence preserves the feasible intercepts at each normalized rate. The proof of `replace_marked_word` also starts with an individual augmented witness and constructs the existence of a same-length actual variant with no greater valuation. [Written RS.01](../math/THEORY.md?plain=1#L5-L17) · [Checked statements](../formal/SpectralCertificates/TaggedSwitching.lean)

## Rectangular operators and marked words

Let matrices have entries in a commutative ring $K$ with an algebra structure over the commutative scalar ring $O$. For modules $S\subseteq K^{a\times b}$ and $T\subseteq K^{b\times c}$, write $ST$ for the $O$-span of all $AB$ with $A\in S$ and $B\in T$. The intermediate dimension is finite. The product is associative, respects arbitrary module sums on both sides, and retains the order of all factors. [Operator product](../formal/SpectralCertificates/OperatorProduct.lean)

For the FI.01 return algebra take a common matrix $B$ of shape $d\times r$ and complete factors $C_j$ of shape $r\times d$. Absorb the scalar strength into $C_j$. A single error is $B C_j$, including all its correlated columns and rows. A tagged word records whether an occurrence is nominal or is this complete error, even when the two matrices happen to be equal.

| Module | Definition | Shape |
|---|---|---|
| $N$ | Span of all nominal word values, including the identity | $d\times d$ |
| $D$ | Span of the scaled $C_j$ | $r\times d$ |
| $P$ | $N$ times the span of $B$ | $d\times r$ |
| $H$ | $DP$ | $r\times r$ |
| $Q$ | $DN$ | $r\times d$ |
| $U_k$ | Span of values of all actual augmented words with exactly $k$ marks | $d\times d$ |

The star $H^*=\sum _{n\ge 0}H^n$ is an algebraic sum of submodules. Each element uses a finite sum and $H^0=O I_r$. Lean proves $U_0=N$, $U_{n+1}=P H^n Q$ and $\sum _{k\ge 0}U_k=N+P H^*Q$. These identities apply for any supplied factorization. The application's minimal dimension $r$ comes from choosing a basis of the combined error image. No boundedness hypothesis is needed to prove the identities themselves. [Written FI.01](../math/INTERFACES.md?plain=1#L5-L28) · [Checked word decompositions](../formal/SpectralCertificates/MarkedReturns.lean)

## Lattices, probes and the finite certificate

| Term | Definition and boundary |
|---|---|
| Word-span layer | `Horizon.layer T S n` is the span of all values obtained from a seed in $S$ by a word of length strictly less than $n$. If all values span a finite free rank-$r$ module over a commutative local ring, layer $r$ is the whole module. This includes rank zero. |
| Shared $k$-row probe | A single $k\times a$ matrix $X$ acts on one entire $a\times b$ operator $A$, giving $XA$. Modules are probe equivalent when every $X$ gives the same set of attainable complete $k\times b$ outputs. |
| Probe hull | $A\in \operatorname{Ref}_k(S)$ if for every $X$ some $B\in S$ gives $XA=XB$. The choice of $B$ can depend on $X$. For zero probe rows every source has the full matrix space as its hull. |
| Retained compression instance | Record 8, using zero-based indexing, has $p=2,a=b=2,k=e=1$. Four coordinates are row-major. Primitive factor tests are run modulo four before reduction to a normalized binary coefficient direction. Lean checks both directions of coverage, the finite row minimum, and every hull residue. |

Coefficient reduction in the intrinsic module $M/\pi M$ and entrywise ambient reduction have different carriers. The finite fixture has a full-rank diagonal sandwich that makes its reported coordinates explicit. A theorem for one such fixture leaves the general lifting and checker-soundness obligations in OC.04–05 open. [Local horizon](../formal/SpectralCertificates/Horizon.lean) · [Probe modules](../formal/SpectralCertificates/ProbeModules.lean) · [Fixture replay](../formal/ReplayCompression.lean)

## Finite lattice separation and factored trace tests

Let $R$ be a principal ideal domain, $K$ its fraction field, $V$ a $K$-vector space, and $M\subseteq V$ a finitely generated $R$-submodule. No finite dimension or full-rank assumption on the ambient $V$ is needed. The scalar-image separation theorem states

$$
x\in M
\quad\Longleftrightarrow\quad
\forall f:V\to_K K,\;\exists y\in M,\;f(y)=f(x).
$$

The source witness $y$ may depend on $f$. If $x\notin M$, some field-linear functional separates $f(x)$ from the image of the complete source module. For the additive valuation $v:K\to\mathbb Q\cup\{+\infty\}$ used by the project, when its valuation ring is a PID this specializes to

$$
x\in M
\quad\Longleftrightarrow\quad
\forall f:V\to_K K,\;\exists y\in M,\;v(f(y))\le v(f(x)).
$$

A nonmember has a strict separator: $v(f(x))<v(f(y))$ for every $y\in M$. The value at zero is genuinely $+\infty$, including zero modules and rank-deficient modules. This finite lattice argument needs no completeness or finite residue-field assumption.

For a finite matrix module $S\subseteq K^{a\times b}$ and a shared probe $X\in K^{k\times a}$, every field-linear scalar functional on the output $XA$ has the form $XA\mapsto\operatorname{tr}(YXA)$ for some $Y\in K^{b\times k}$. Consequently the workbench proves

$$
A\in\operatorname{Ref}_k(S)
\quad\Longleftrightarrow\quad
\forall X,Y,\;\exists B\in S,\;
\operatorname{tr}((YX)B)=\operatorname{tr}((YX)A).
$$

In the valued version, replace the last equality by
$v(\operatorname{tr}((YX)B))\le v(\operatorname{tr}((YX)A))$. Two finite source modules are shared-probe equivalent exactly when, for every $X,Y$ and threshold $t\in\mathbb Q\cup\{+\infty\}$, they give the same answer to

$$
\exists A\in S,\qquad v(\operatorname{tr}((YX)A))\le t.
$$

These are tests of complete, correlated operators. Products and sums are formed before taking scalar valuations. The formal statements quantify explicitly over the two factors $Y,X$; replacing these factors by the intrinsic matrix predicate $\operatorname{rank}(Z)\le k$ is a remaining rank-factorization bridge. The theorems do not prove the normalized residue direction or precision-lifting claims of OC.01–02. [Fourteen checked separation theorems](../formal/SpectralCertificates/ValuedSeparation.lean)

## Effective acquisition and the bounded observation

For a Mathlib partial-recursive code $c$, an input $u$ and a natural-number budget $n$, define

$$
h_{c,u}(n)=\operatorname{isSome}(\operatorname{Code.evaln}(n,c,u)).
$$

This is a total Boolean observation, uniformly primitive recursive in all three inputs. The budget is Mathlib's bounded-evaluation parameter; it is not asserted to count Turing-machine instructions. A successful observation stays true at every larger budget. Each stream is eventually constant, and

$$
\bigl(\forall n,\;h_{c,u}(n)=\mathrm{false}\bigr)
\quad\Longleftrightarrow\quad
\operatorname{Code.eval}(c,u)\text{ is undefined}.
$$

For each fixed $u$, no `ComputablePred` on codes recognizes the left-hand property. The existence of a classical `DecidablePred` instance is not an effective decision procedure. The eventual-constancy theorem supplies an existential bound, not a computable method for finding it. CO.05 derives the broader acquisition obstruction in prose; the Lean module checks the exact bounded-evaluator reduction to Mathlib's halting theorem. [Eight checked theorems](../formal/SpectralCertificates/ObservationBarrier.lean)

## Topology and precision

A behavior records the protected output after every finite action word. Finite prefixes give its observation tower. Two distinct behaviors have distance $2^{-m}$ when $m$ is the length of their shortest distinguishing word. For finitely many actions and outputs, a behavior image of size $N$ stabilizes by depth $N-r_0$, where $r_0$ is the number of distinct outputs at depth zero. On a compact state space, closed fibers ensure that every compatible sequence of attained prefixes comes from a state. The doubling map with a half-open detector exhibits the failure when the fibers lose closedness. [Word distance, horizon and reconstruction](../formal/SpectralCertificates/PrecisionCompletion.lean)

For a Smith image over a complete discrete valuation ring, taking compatible residues at every precision reconstructs that same image. For example, the second coordinate in $\mathbb Z_2\times4\mathbb Z_2$ remains divisible by four at the limit, so $(0,1)$ cannot be reconstructed. Scalar separatedness gives uniqueness. [Precision tower and its hypotheses](research/frontier_precision_completion.md)

The positive-circuit, signed asymptotic, reconstructed arithmetic and historical singular-structure families retain the carriers and quantifiers in their own written sources. The source register provides a line range and a file digest for each. [Project notation](../math/NOTATION.md) · [Historical register](registry.json)
