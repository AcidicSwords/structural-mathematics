# Exact finite-alphabet machine target and arithmetic-transfer audit

## Executed formal contribution

`AlphabetProjection.lean` is an independently written physical machine
construction. It does not use or import the experimental `AlphabetPairs.lean`
file. The latter is a close adaptation of an upstream file with no recovered
license and must remain outside publication.

Fix finite input alphabets A,B, a total letter map f:A→B, and an actual Cook
machine M over B. The lifted machine has M's state set and tape symbols
A⊕M.Symbol. A raw source symbol a is interpreted as M.input(f(a)); a work
symbol is interpreted as itself. Each transition applies M's transition to
that interpretation, writes a tagged work symbol, and takes the same head
move. Its input embedding is a↦inl(a), so f need not be injective.

The proved tape projection commutes with every tick, maps the initial tape of
w to M's tape for map(f,w), and consequently preserves the answer state at
**every exact physical time t**. It preserves the original polynomial clock
exponent without extra transitions. This is a machine construction, not an
assumed polynomial alphabet-conversion procedure.

If f has a section e:B→A, the inverse-image language L_f is in POver A if and
only if L is in POver B. Both directions use the constructed physical lift.
For any two distinct a0,a1 in A, choose f(a)=true exactly when a=a1 and choose
e(false)=a0,e(true)=a1. Applied to binary CNFSAT this proves

    projectedCNFSAT(a0,a1) ∈ POver A  ↔  binary P = NP.

Applied to the existing exact signed source semantics, for every finite A of
cardinality at least two:

    binary P = NP
    ↔ ∃ M:Machine A, ∃ d, ∀ w, ∃ b,
        run(M, |w|^d+d, start(M,w)).state = halt(b)
        ∧ (b=true ↔ wordNetwork(map(f,w)) ≠ 0).

The exact negation is also proved with ∀M∀d∃w. Mapping letters preserves word
length, so the previously proved 31|w|+1 cell and 122|w|+2 local-vertex
structural budgets remain valid on this representative.

### Scope

This establishes an equivalent physical-machine resolution target over every
finite alphabet with at least two symbols. It does not assert a newly defined
full NPOver class, nor a general block recoding theorem for every arbitrary
alphabet checking relation. The existing Cook–Levin theorem and the P and NP
sets in the iff remain the pinned binary ones. No positive solver, negative
all-machine lower bound, or efficient scalar evaluation is supplied.

## Current arithmetic literature: exact scope

The current [OpenAI formalization scope](https://github.com/openai/math/blob/main/lean/docs/379.md)
reports strict separations of the nonuniform arithmetic hierarchy over fields.
Its exact circuit claims concern formal polynomial outputs. It separately
identifies stronger asymptotic and approximation statements that have not been
formalized. The [VP/VNP comparator](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/VPVNP.lean)
defines gates by equality of `MvPolynomial` values, allows free scalar
constants, bounds a nonuniform family of circuit sizes, and defines VNP by a
sum over Boolean witnesses. That file is a comparator challenge with a proof
placeholder, not the implementation proof; this audit did not rebuild the
external formalization.

[Ran Raz, TR26-359 revision 1, December 9, 2026](https://eccc.weizmann.ac.il/report/2026/359/revision/1/download/)
proves bounds for formal noncommutative arithmetic circuits and induced
functions over free noncommutative rings. The scalar weights of the SAT
compiler are rational and commute. A result whose operations preserve words in
free noncommuting variables cannot be applied to them by changing names.

### Discriminating the missing transfer

A hypothetical polynomial SAT machine could be unrolled to Boolean circuits.
Ordinary arithmetization gives polynomials agreeing with the Boolean answers
on the Boolean cube. It does not supply exact formal equality to the hard
polynomial of an arithmetic lower bound. Moreover, the input bits encoding a
CNF and the assignment variables of that CNF are different carriers; a SAT
machine's arithmetic extension is over the former.

The repository already verifies an explicit breaker in
`ReleasePush.BooleanQuotient`: (x²−x)y is zero on every Boolean input, but its
degree-two and block-linear coefficient projections are −xy and are nonzero
at (1,1). Thus these coefficient projections do not descend to Boolean-value
equivalence classes. Unique multilinear representatives exist semantically;
a generic polynomial-cost construction of those representatives from arbitrary
Boolean circuits has not been supplied.

The exact signed construction yields a model count. A machine deciding whether
that count is zero need not produce the count, its coefficient tensor, or a
formal arithmetic circuit for a symbolic family. Therefore counting or formal
polynomial lower bounds do not alone refute the required zero decision.

The Euclidean price construction in Raz's paper assigns price zero to every
nonzero scalar and minus infinity to zero. Local maps can decrease price.
Hence a large price before closing ports cannot force nonzero final output:
the identity matrix of size two contracts to zero against (1,1) and (1,−1),
while it contracts to two against (1,1) and (1,1). To evaluate the scalar price
of a succinct signed instance efficiently would already solve its zero test.
Existence and monotonicity of prices do not provide that evaluator.

The unresolved discriminating question is therefore precise: can one construct
an efficient, uniform zero evaluator on this translated image, or prove that
every physical polynomial clock fails? The arithmetic results can inform a
candidate proof, but their stated carriers and preserved operations must be
connected to this exact target by additional proved theorems.
