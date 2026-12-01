# Residue lifting for shared matrix probes

Let $K$ be a valued field whose valuation ring $O$ is a PID and let
$\kappa=O/\mathfrak m$ be its residue field. In particular this applies to
a discrete valuation ring. For any integral matrix module
$N\subseteq O^{a\times b}$, the following equivalence is machine-checked.

$$
 N\approx_k O^{a\times b}\quad\Longleftrightarrow\quad
 \forall\,0\ne T\in\kappa^{b\times a},\quad
 \operatorname{rank}T\leq k\ \Longrightarrow\
 \exists B\in N,\ \operatorname{tr}(T\overline B)\ne0.
$$

On the left, each probe $X\in K^{k\times a}$ uses one complete operator
to produce a prescribed output $XA$. On the right, the bar reduces the
entries of an integral operator modulo the maximal ideal. The trace test has
opposite rectangular shape to $B$, which is the transpose convention for
the entrywise pairing in OC.02. Both sides allow an infinite residue field.
The stated positive range $1\le k\le\min(a,b)$ is included. At $k=0$
every probe has zero rows and the residue condition is vacuous.
[OC.02](../../math/COMPRESSION.md#oc02--sharp-universal-rectangular-compression-by-rank-metric-interpolation) · [Lean statements](../../formal/SpectralCertificates/ResidueLifting.lean)

## Why the two rank changes are valid

For necessity, factor a residue test as $T=YX$ through the prescribed row
index. Lift the entries of $Y$ and $X$ separately to $O$, then multiply
these matrices. Their product $H$ reduces to $T$. The displayed
factorization also survives in $K$, so its field rank is at most $k$.
A nonzero entry of $T$ pairs nontrivially with the opposite matrix unit.
The rank-bounded trace-image theorem transfers the same trace value to an
actual member of $N$. This proves necessity even when the residue field has
no ring section back into $O$.
[Rank factorization and trace duality](../../formal/SpectralCertificates/MatrixRankTests.lean)

For sufficiency, choose an actual entry $c$ of a nonzero field test $Z$
with maximal multiplicative valuation, equivalently minimum additive valuation.
Then $Z=cH$, all entries of $H$ are integral, and one entry is $1$.
Its residue is nonzero. The field rank of $H$ satisfies the original bound.
To prove that reduction preserves this upper bound, choose an integral basis
of the image of $H$ over the PID. Its coordinates give a factorization that
can be reduced over $\kappa$. The basis vectors stay linearly independent
over the fraction field and lie in the actual field image. Thus the rank of
the reduction is bounded by the rank of the field matrix.

The residue condition now gives $B\in N$ with $\operatorname{tr}(HB)$
a unit of $O$. For any integral $A$, multiply $B$ by
$\operatorname{tr}(HA)/\operatorname{tr}(HB)\in O$ to obtain *exactly* the
same pairing as $A$. Scaling back by $c$ gives equality of the field
trace images, and FI.05 gives equality of the complete shared-probe images.
A zero test has identically zero traces and is handled separately. The main
declaration is `probeEquiv_full_iff_residue`.

## Precision and an exact failure case

`one_witness_all_precisions` obtains one $B\in N$ for each integral
probe and target. That same $B$ realizes the target modulo
$\mathfrak m^{n+1}$ simultaneously for every natural $n$. No
search over finitely many precision levels enters the proof.

Vanishing minors over a nonfield quotient can give an incorrect rank-lift
certificate. The determinant of $2I_2$ vanishes modulo four. Every integral
lift has diagonal entries $2+4a,2+4d$, off-diagonal entries $4b,4c$, and
determinant $4+8(a+d+2ad-2bc)$. It therefore has rank two over the rationals.
`mod_four_determinant_counterexample` checks the determinant identity's
consequences for every such lift.

