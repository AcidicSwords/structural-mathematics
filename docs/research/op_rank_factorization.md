# Rank-bounded trace tests

FI.05 gives a trace-dual characterization of the shared-probe hull. For an
operator matrix $A$ of size $a\times b$, the test $Z$ has the opposite
shape $b\times a$. The row index of a joint probe has cardinality $k$.
The following results in `SpectralCertificates.RankTests` prove that **every**
field matrix $Z$ of rank at most $k$ occurs as a test. OC.01 uses this family
to define its directions and OC.02 uses it in the residue criterion.
[FI.05](../../math/INTERFACES.md#fi05--operator-equivalence-by-probes-congruence-and-a-shorter-context-horizon)

## Rectangular factorization

`rank_le_iff_factor` proves $\operatorname{rank}Z\le k$ if and only if
$Z=YX$, with $Y$ of size $b\times k$ and $X$ of size $k\times a$,
over any field. To construct the factors, choose coordinates on the image of
the linear map of $Z$. Its image has dimension $r=\operatorname{rank}Z$.
Restricting the codomain to this image and then including it back gives a
factorization of width $r$. Embed its coordinate indices in the $k$ probe
indices. The resulting extraction and zero-padding matrices compose to the
$r\times r$ identity, so inserting them preserves the product. In the reverse
direction the product rank is bounded by the rank of $Y$, which has $k$
columns. The construction needs finite domain and middle indices and allows
the codomain index to be arbitrary. [Proof](../../formal/SpectralCertificates/MatrixRankTests.lean)

An empty middle index makes every product zero, including when an outer index
is empty. `zero_probe_rank_test` proves the equivalence with $Z=0$.
The module also checks that the $2\times2$ identity cannot factor through one
row over any field. This rules out replacing the requested joint rank by a
smaller one in a certificate.

## Shared-probe semantics

Suppose $S$ is a finitely generated module of $a\times b$ matrices over a
PID, with entries in its fraction field. Then `mem_probeHull_iff_rank_trace`
asserts

$$
 A\in\operatorname{Ref}_k(S)
 \quad\Longleftrightarrow\quad
 \forall\,Z,\ \operatorname{rank}Z\le k
 \ \Longrightarrow\
 \exists B\in S,\ \operatorname{tr}(ZB)=\operatorname{tr}(ZA).
$$

The factors $Y,X$ parameterize the whole test. For each test the equality
uses a complete operator $B$. The witness may vary with the test. The proof
uses the prior finite PID-lattice separation theorem on the shared image
$XS$, including zero and rank-deficient source modules.
`probeEquiv_iff_rank_trace_images` gives equality of the trace image sets for
two finitely generated sources. If $k\ge\min(a,b)$, all opposite-shaped
matrices satisfy the rank bound. Every scalar functional is such a trace, so
`probeHull_eq_of_full_rank_tests` recovers $S$ itself.
[Finite lattice separation](../../formal/SpectralCertificates/ValuedSeparation.lean)

For an additive valuation $v:K\to\mathbb{Q}\cup\{+\infty\}$ whose valuation
ring is a PID, `mem_probeHull_iff_rank_valuation` replaces trace equality by
the existence of $B\in S$ with $v(\operatorname{tr}(ZB))\le
v(\operatorname{tr}(ZA))$, for every rank-bounded $Z$.
`probeEquiv_iff_rank_valuation_profiles` proves that two sources have equal
probe actions exactly when existence of a trace of value at most $t$ agrees
for each such $Z$ and each threshold $t$, including $+\infty$. These
statements quantify over source elements and thresholds directly.

## The zero-row boundary

`probeHull_entry_bounds_iff` requires a nonempty probe index. A probe that
reads row $i$ gives, for every hull element, one actual source operator with
that same row. Thus any lower valuation bound on each source entry also holds
on every hull entry. Entry bounds may be different, and the argument applies
without finite generation or a PID hypothesis. For zero rows the hull is the
entire ambient module, even for the zero source. In a nonzero ambient matrix
space that example precludes passing arbitrary source entry bounds to the
hull. [Zero-row hull theorem](../../formal/SpectralCertificates/ProbeModules.lean)

The distinct shorter-context word horizon in FI.05 and the normalized-direction,
residue-lifting and generator optimization claims in OC.01 and OC.02 have
additional hypotheses and proof obligations.

