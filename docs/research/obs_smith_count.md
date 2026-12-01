# Exact size of an observation precision quotient

Let $O$ be a discrete valuation ring with uniformizer $\pi$, finite residue field of size $q$, and finite coordinate index $k$. For the image lattice $L\subseteq O^k$ of a source system and its detector basis, the attained all-word behavior at precision $n$ has exactly

$$
\left|L/(L\cap\pi^nO^k)\right|=q^{\sum_{i\in k}\max(n-s_i,0)}
$$

classes. One tuple of nonnegative exponents works simultaneously for every natural $n$. The proof works for every DVR with the given finite residue field, including complete DVRs. [CO.04 source](../../math/OBSERVATION.md) · [Lean proof](../../formal/SpectralCertificates/PrecisionCardinality.lean)

## Why the actual image has full rank

For source matrices $A_a,B$ and a basis $b_i$ of the actual detector lattice, `coordinates` maps each admitted row state to its evaluations on $b_i$. Restrict the $k$ coordinate functionals to the attained image $L$. Any linear relation among these restrictions vanishes on the image of every ambient coordinate state. Evaluating those states coordinate by coordinate gives the same linear relation among the original detector basis vectors. Basis independence forces every coefficient to vanish. A finite PID basis of $L$ and its dual then give $\operatorname{rank}L=|k|$. The theorem `coordinates_full_rank` covers proper lattices such as $O\times4O$.

The theorem `chart_exists` uses Smith bases of $L$ and $O^k$ over the PID. Their nonzero diagonal coefficients are associated to uniformizer powers. The units preserve divisibility. The resulting integral coordinate change $U$ characterizes membership by $z\in L\iff \forall i,\ \pi^{s_i}\mid(Uz)_i$. The proof permits repeated exponents and arbitrary ordering. [Pinned Smith basis construction](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/LinearAlgebra/FreeModule/PID.lean) · [Pinned DVR factorization](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/DiscreteValuationRing/Basic.lean)

## Calculation on the image quotient

1. An integral matrix preserves coordinatewise membership in every ideal because each output coordinate is a finite sum of integral multiples. Applying this to $U$ and $U^{-1}$ proves `chart_preserves_precision`.
2. Lift a coefficient vector $v$ into the actual lattice by applying $U^{-1}$ to $(\pi^{s_i}v_i)_i$. The membership characterization proves surjectivity onto $L$. Modulo ambient precision, the lift vanishes exactly when $v_i\in(\pi)^{\max(n-s_i,0)}$ for every $i$. The lemma `scaled_mem_power` includes $n\le s_i$.
3. The first isomorphism theorem and the quotient of a product give `coordinateQuotient`, an integral linear equivalence from the actual quotient to $\prod_i O/(\pi)^{\max(n-s_i,0)}$. For the nonzero prime ideal $(\pi)$, each factor has $q^{\max(n-s_i,0)}$ elements. Product cardinality gives `card_image`. Positivity proves `finite_image`. [Pinned prime-power quotient theorem](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean#L147)

The theorem `full_rank_count` gives the result for an arbitrary full-rank lattice. The theorem `carrier_count_exists` applies it to the exact `PrecisionQuotient.Carrier` of every supplied system and detector basis. The all-initial-states minimality statement follows from `PrecisionQuotient.quotient_eq_iff_future`, `encode_surjective` and `minimal` for all allowed row states and the specified future-word observation. [Precision carrier and minimality](../../formal/SpectralCertificates/PrecisionQuotient.lean)

## Independent matrix checks

Write $M:O^d\to O^k$ for the actual coordinate matrix in column notation, and $D=\operatorname{diag}(\pi^{s_i})$. The predicate `MatrixWitness.Checks` requires four exact identities over $O$.

$$
UV=VU=I,\qquad UM=DH,\qquad (UM)G=D.
$$

The two inverse products establish an integral coordinate change. The third identity expresses every transformed image generator in the proposed diagonal image. The fourth supplies a source preimage of every proposed diagonal generator. Together they prove `checked_chart`. With decidable equality of entries these identities are decidable by ordinary kernel reduction. The theorem `checked_carrier_count` applies them to the matrix of the actual `coordinates A B b` map and binds the system, basis, uniformizer and precision to the count. The constructor may discover the proposed matrices and exponents by any method.

## Boundary cases

At $n=0$, every coordinate quotient is trivial and the carrier has one class. An empty basis yields one class at every precision. Two equal exponents $s$ contribute $2\max(n-s,0)$ to the exponent of $q$. These cases have explicit kernel checks.

The rectangular map $(x,y,u,v)\mapsto(x,\pi^2 y)$ has exponents $0,2$. The theorem `anisotropic_count` verifies its matrix certificate over a DVR. The theorem `padic_anisotropic_count` specializes it to the actual $p$-adic integers using their residue-field isomorphism with $\mathbf Z/p\mathbf Z$. At $p=2,n=3$, the count is 16. Integer matrix checks also reject an incorrect exponent, a changed source matrix, an invalid inverse, a missing inclusion witness, and missing generator preimages. Each rejection has a kernel proof. [Original worked example](../../math/OBSERVATION.md)

