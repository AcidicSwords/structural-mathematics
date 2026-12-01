# When a word orbit generates an invariant lattice

Let $v$ be an additive non-Archimedean valuation on a field $K$ with values in the rationals and infinity. Let its valuation ring $O$ be principal, and choose a nonzero element $\pi$ of positive value. For each word $w=a_1\cdots a_n$, multiply $A_w=A_{a_1}\cdots A_{a_n}$ in written order. The module $L$ is the integral span of the actual rows $s_j A_w$. The letters may have nonintegral entries. [Lean proof](../../formal/SpectralCertificates/BoundedOrbitLattice.lean) · [Source SC.01](../../research/spectral_certificates/math/THEORY.md)

**Criterion.** The valuations of every coordinate of every seed word have a common rational lower bound if and only if $L$ is finitely generated over $O$. A bound supplies one exponent $m\ge0$ with $\pi^m L\subseteq O^d$. This embeds $L$ in a finite free module over a principal ideal domain. Conversely, the finitely many coordinates of a finite generating family supply a lower bound, and integral linear combinations preserve it. Appending a letter proves invariance of $L$.

**Finite witnesses.** On acceptance, $L$ is free of rank $r\le d$. A basis consists of original tagged rows $s_j A_w$ with $|w|<r$. The proof uses the intrinsic horizon on the restricted actions and lifts a basis from the residue field. At rank zero the selected family is empty. Taking the rows of the identity as seeds forces $r=d$. With finite seeds and alphabet the criterion reduces to checking seed membership and every one-letter extension of the tags of length less than $d$ in their integral span. [Intrinsic horizon](../../formal/SpectralCertificates/Horizon.lean)

**Sharp consequences.** In positive dimension, for a bounded row orbit and any output column $b$, the global minimum of $v(c A_w b)$ is attained with $|w|<d$. The identically zero port attains infinity at the empty word. For matrix products a short word and an entry attain the smallest valuation over every entry and every word.

For signed tags $n_a\in\mathbb Z$ and a positive denominator $D$, assume a valuation-preserving field embedding $F\hookrightarrow K$ and a unit $\pi$ of value $1/D$. Multiplying the normalized letters $\pi^{-n_a} A_a$ preserves word order and subtracts the sum of the tags divided by $D$ from each original entry valuation. Repeated occurrences count separately. At a fixed accepted rate there is a least $C\ge0$ such that

$$
v_F((A_w)_{ij})\ \ge\ \frac{\sum_{k=1}^{|w|}n_{a_k}}{D}-C
$$

for every word and every entry. One original word of length below $d$ and one entry realize equality. A candidate $c$ satisfies every inequality exactly when $C\le c$. The existence of the stated valued extension is a hypothesis. The critical shift across different rates, its denominator bound, and the extension to real rates remain separate claims in SC.01. [Signed normalization](../../formal/SpectralCertificates/TaggedSwitching.lean)
