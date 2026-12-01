# Definitions used in the checked proofs

The source editions reuse letters such as `D`, `H` and `C` in different roles. The table and formulas below fix their meanings locally. The [contract index](CONTRACTS.md) opens the exact source ranges for all 85 records. The [declaration ledger](workbench_ledger.json) gives the actual Lean type, including all binders, for each checked theorem.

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

The positive-circuit, signed asymptotic, reconstructed arithmetic and historical singular-structure families retain the carriers and quantifiers in their own written sources. The source register provides a line range and a file digest for each. [Project notation](../math/NOTATION.md) · [Historical register](registry.json)
