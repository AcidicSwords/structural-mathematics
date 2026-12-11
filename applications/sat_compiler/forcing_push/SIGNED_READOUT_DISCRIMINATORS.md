> Research-stage review. This records independent inspection of the modular sources. The integrated complete-source replay and current scope are recorded in [the report](../CURRENT_RESEARCH.md) and [the receipt](../evidence/current/consolidation_receipt.json).

# Exact readout tests for the signed EQ4 and OR3 gadgets

## Result

The constant-size signed gadgets survive the ordinary matching-existence obstruction, but the most direct Pfaffian readouts fail concrete algebraic tests. `SignedReadoutDiscriminator.lean` proves three distinct facts:

1. The normalized EQ4 table cannot be the compatible boundary-minor table of any six-by-six skew matrix over a field. Its nonzero extreme entries and zero two-deletion entries contradict an explicitly proved Pfaffian identity.
2. No edge orientation aligns the six perfect-matching terms of the three-by-three bipartite subgraph inside the complete six-vertex gadget. All 512 edge-sign assignments are rejected by kernel reduction.
3. There is **no invertible common rational two-by-two basis** for the concrete EQ4/full-six-port-OR3 dictionary satisfying the stated necessary matchgate parity and quadric conditions. This result does not assume unary or paired pins.

These statements reject identified Pfaffian/matchgate implementations. They do not rule out other algorithms, larger changes of representation, separate bases at different occurrences, or every possible exact weighted-sum evaluator. The common-basis classification is over the rationals; it does not claim the corresponding classification over arbitrary fields.

## The exact six-vertex identity

Write the fifteen upper-triangular entries of a six-by-six skew matrix as `a01,...,a45`. The source defines `pf4` by its three matching terms and `pf6` by its first-row expansion. These are explicit polynomial definitions of the small Pfaffians, so their identities can be proved directly by `ring` over a commutative ring.

With boundary vertices `0,1,2,3` and internal vertices `4,5`, the proved identity is

\[
\operatorname{Pf}(012345)\operatorname{Pf}(45)
=\operatorname{Pf}(2345)\operatorname{Pf}(0145)
-\operatorname{Pf}(1345)\operatorname{Pf}(0245)
+\operatorname{Pf}(1245)\operatorname{Pf}(0345).
\]

For EQ4, the extreme boundary values are both one, whereas every two-deletion value is zero. Thus the left side is nonzero and the right side is zero. The theorem `no_six_vertex_pfaffian_eq4_support` permits arbitrary nonzero extreme values, so independent nonzero signs or scales on the two extremes cannot repair the contradiction.

This is stronger than observing that one attempted orientation produces the wrong number. It excludes every choice of the fifteen skew entries for this compatible small-minor representation. It does not exclude an accidental equality between one scalar Pfaffian and one scalar matching sum; representing all boundary conditions requires the compatible family of minors.

`normalized_eq4_violates_quadric` applies the same identity directly to the already verified sixteen-entry signed signature. `normalizedWeight_nonzero_iff_distinct` confirms that the gadget's nonzero support is indeed the complete graph, rather than a graph whose relevant edges disappear after normalization.

## Coefficient-level orientation witness

Consider the six perfect matchings between the vertex sets `{0,1,2}` and `{3,4,5}`. The determinant coefficients for a three-by-three matrix give the six signs, and the corresponding Pfaffian coefficients have one common additional sign. A common additional sign does not change whether all coefficients agree.

The Lean predicate `BipartiteOrientationCoherent` writes all six coefficient expressions explicitly using nine Boolean edge signs. `no_bipartite_orientation_signing` checks every assignment and proves coherence impossible.

The short mathematical reason is that the product of all six determinant coefficients is negative: there are three odd permutations, and every edge sign appears twice. If all six coefficients were equal, their product would be positive. This is an orientation obstruction to the term-by-term Pfaffian evaluation used by the usual matching-polynomial method, not a statement that a six-vertex graph is computationally difficult.

In a larger graph, this local obstruction transfers whenever the vertices outside the gadget have a perfect matching: fix that outside matching and extend each of the six local alternatives. The source module checks the finite local coefficient obstruction. A generic graph-extension/conformality theorem is not separately formalized here, and arbitrary assembled instances should not be claimed to satisfy the extension premise without proof.

## The common rational basis is classified and rejected

The equality side uses the dual matrix from `PinnedBasisObstruction`, while the clause side uses the primal matrix

\[
B=\begin{pmatrix}a&b\\c&d\end{pmatrix}.
\]

For the transformed symmetric EQ4 values `f0,f2,f4`, the necessary quadric reduces to `f0*f4 = f2*f2`. The source proves the exact factorization

\[
f_0f_4-f_2^2=(ad-bc)^2(ad+bc)^2.
\]

An invertible basis satisfying the quadric must therefore have `ad+bc=0`. Over the rationals, EQ4 cannot have only odd support: its weight-zero value is `d^4+c^4`, and making that zero forces `c=d=0`, contradicting invertibility. Its odd entries must therefore vanish.

Combining that parity condition with the factorization proves that `a` and `c` are nonzero and that the basis is one of the two forms

\[
\begin{pmatrix}a&a\\c&-c\end{pmatrix}
\quad\text{or}\quad
\begin{pmatrix}a&-a\\c&c\end{pmatrix}.
\]

This is `rational_eq4_common_basis_classification`. It is a derived conclusion, not an assumption restricting the search to Hadamard in advance.

The OR3 gadget is treated as its **full six-port signature**, with all 64 boundary deletion patterns. Its eight valid paired-input states alone do not specify how a physical basis change acts. `transformedOr3` sums over all 64 actual physical states.

For either classified basis, Lean computes

\[
(B^{\otimes6}F)(000000)=8a^6,
\qquad
(B^{\otimes6}F)(100000)=-8a^5c.
\]

Both are nonzero. One output has even Hamming weight and the other odd, so the transformed clause signature cannot have pure parity. The final endpoint `no_common_rational_eq4_or3_basis` rejects even the weak necessary condition that at least one of these two entries vanish.

The argument applies to the supplied EQ4 and OR3 signatures under a single common physical-wire basis. It does not assume both pin gadgets are in the dictionary. It does not cover a four-by-four basis acting on paired logical symbols, arbitrary complex bases, or context-dependent physical-wire bases.

## Paired pins also give the monomial restriction

The actual logical encoding uses pairs of physical ports. A column `(x,y)` becomes the tensor-square signature `(x^2,xy,xy,y^2)` under a common basis acting on both ports.

The added `pairedPinParity` states that either both odd entries vanish or both even entries vanish. Over a field it is equivalent to `x=0 or y=0`. Therefore admitting both paired pins under the same invertible basis forces the same diagonal-or-antidiagonal form as the earlier unary-pin theorem. `paired_pins_obstruct_dual_eq4_quadric` then rejects the transformed EQ4 quadric directly.

This paired-pin obstruction does not use support faithfulness and therefore does not confuse cancellation with matching existence. The pin-free EQ4/OR3 classification above is stronger for the specified rational dictionary.

## Meaning of the readout result

The signed gadgets provide exact local Boolean signatures. A correct graph-composition theorem can preserve those signatures and their rational coefficients. If the global sum is proved to be zero exactly for unsatisfiable inputs, a SAT algorithm needs a uniform polynomial-time zero test; an exact sum evaluator would be sufficient but is stronger. Neither type of readout bound is supplied here. The distinction between existence/decision and counting must remain explicit.

The results here show why two immediate evaluator candidates do not follow from the local construction. The complete signed EQ4 gadget is not a compatible Pfaffian boundary signature, and the concrete EQ4/OR3 dictionary cannot be moved into the necessary common rational matchgate conditions by an invertible two-by-two basis. The clause six-cycle itself is planar; its local planarity does not make the whole copied-variable construction a planar matchgate network.

An alternative evaluator or a larger representation change remains a mathematical possibility. No bound over all deterministic polynomial-time machines, and no P-versus-NP resolution, is asserted.

## Verification and negative controls

All endpoints compile under Lean 4.36.0 with warnings treated as errors. The accompanying axiom audit checks every public theorem. Two separate negative controls fail for the intended semantic reason:

- `SignedSupportEquivalenceFalseControl.lean` attempts to identify ordinary matching existence with nonzero signed sum at the cancellation boundary. Lean's `decide` rejects the resulting proposition `0 != 0`.
- `BasisPinOmissionFalseControl.lean` drops the pin condition and incorrectly applies the vanishing-weight-two conclusion to invertible Hadamard. Lean's `decide` rejects `2 = 0`.

These are false-proposition failures, not missing typeclass instances or setup errors. Source hashes and exact outcomes are in `signed_readout_verification.json`.

## Primary-source connection

Cai and Gorenstein, *Matchgates Revisited*, establish the matchgate identities and their relation to planar signatures, explain the parity condition, and treat the sign changes relating perfect-matching polynomials to Pfaffians. Their discussion requires term-by-term sign agreement for the ordinary Pfaffian-orientation evaluation and keeps compatible boundary deletions explicit. These are the external interpretation facts used here; the finite identities, coefficient obstruction, basis classification, and concrete signature calculations are proved independently in the local Lean source.

Source: <https://theoryofcomputing.org/articles/v010a007/v010a007.pdf>, especially Section 2, equations (2.4)–(2.6), and the parity discussion.
