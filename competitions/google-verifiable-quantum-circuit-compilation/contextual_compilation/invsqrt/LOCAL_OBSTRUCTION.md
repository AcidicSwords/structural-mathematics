# An exact boundary on the proposed phase simplification

This concerns the actual first four-AND guarded macro of the public 44-qubit
inverse-square-root circuit, at zero-based text index 8374. The source circuit
has SHA-256
`d0227f3c548ae7f1a409159a143cf4a401de56a2414a5230a3efc4b38e0a8160`.
The independently generated prefix-domain certificate is
`../math_bridge/macro_domains/macro_08375.json`.

## Local domain and function

The macro touches 15 physical wires. Four are constrained to zero at entry.
The exact reachable image of the remaining eleven bits, over every legal
integer input x=1..3,133,452, is the entire 2^11-point Boolean cube. This is a
checked image, not an assumption of independent wires.

The local verifier checks each admitted boundary assignment and all 16 joint outcomes of the
four internal HMR measurements (32,768 assignments in total). It finds that the block restores its quantum data,
erases no externally live classical record, and applies a sign (-1)^F. The
unique algebraic normal form of F has 485 nonzero terms and degree six. One
degree-six term is the product of the values on q12,q13,q14,q15,q16,q17.

## Obstruction to affine-parity CCZ replacement

**Proposition.** On this local input space, no composition of diagonal sign
gates whose phases are products of at most three affine linear forms can
implement (-1)^F, even allowing an arbitrary number of such terms and arbitrary
quadratic sign corrections.

**Proof.** A product of three affine linear Boolean functions has degree at
most three in the Boolean quotient ring
F2[z1,...,z11]/(z1^2-z1,...,z11^2-z11). XOR sums cannot increase the maximum
degree. On the full Boolean cube, the reduced multilinear representation is
unique. Since the checked F has a nonzero degree-six coefficient, it cannot
equal any such sum. Invertible affine coordinate changes do not evade the
obstruction: composing with an affine map cannot increase degree, and applying
the affine inverse gives the reverse inequality. QED.

A CCZ conjugated by an invertible CNOT/X network supplies exactly a product of
three affine parities; a Z or CZ sign correction has degree at most two. Thus
the proposed pure phase-parity replacement fails its prerequisite before a
tensor-rank search should be attempted.

This is **not** a lower bound for arbitrary quantum circuits, for all
measurement-based schemes, or even for a replacement that introduces new
nonlinear intermediate features. The existing four-AND macro creates such
features and therefore lies outside the excluded family.

## Enlarging the probe language

Other live wires may encode nonlinear functions of these eleven local bits.
The preceding degree argument therefore cannot be transported to all 44 live
wires. That enlargement was tested separately against their actual joint
reachable states:

* At the first one-AND macro, all 991 constant, linear and quadratic coordinate
  features on the 44 wires fail to represent the required phase. Exact GF(2)
  elimination finds a contradiction after 797 actual input rows, with row rank
  747. The retained XOR witness independently sums to zero on every feature
  and to one on the desired phase.
* At the first four-AND macro, the same feature family fails after 777 actual
  input rows, with row rank 742. Its separate XOR witness is retained.
* For the four-AND macro, enumeration of all coordinate cubic monomials modulo
  the quadratic feature span on 2,048 distinct actual input rows finds no
  representative using zero, one or two such monomials. The exact row set and
  its source bindings are retained. This last search does not include products
  of newly synthesized affine parities, so its conclusion is narrower than the
  local full-cube degree obstruction.

The evidence files are `extended_live_probe_fit.json`,
`extended_live_probe_fit_08375.json`, and
`sparse_extended_probe_fit_08375.json` under `evidence/`. None of these results
asserts a global optimum for the public circuit. They reject precisely stated
ways of shortening real code and identify where a different representation
would have to add capability.
