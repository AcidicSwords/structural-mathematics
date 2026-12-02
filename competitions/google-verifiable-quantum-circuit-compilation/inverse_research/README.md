# Inverse-square-root compilation experiments

The public 36-qubit inverse-square-root circuit has 147 disjoint phase-repair regions that can each be replaced by a directly controlled cubic phase. The organizer’s verifier passes the resulting circuit on 200,540,928 shots. Its reaction depth falls from 1,641 to 1,541. Both versions use exactly 1,433.75 expected Toffoli-equivalent gates before T gates and rotation synthesis, 4.5 expected T gates and 33 fine rotations. These resource counts give the same expected leaderboard contribution. [Organizer verifier results and exact checks](verification.json)

## Direct cubic phases

The inputs at a repair boundary are Boolean wire values on the actual reachable state. A measured temporary AND can contribute a sign with exponent

```text
f(z) = a(z) b(z) c(z) + Q(z)   over GF(2).
```

Here the three factors are independent parities of the live wires and Q has degree at most two. The compiler computes those parities with CNOTs, applies CCZ, restores the input wires, and applies the signs specified by Q. The source region’s classical guard controls the whole replacement. The output has 1,462 padded measurement variables, compared with 1,609 in the pinned input. The exact checker covers all 3,133,452 inputs and every padded outcome. [Source region discovery](../structure_transport/phase/current_balanced_regions.json) · [Factor and source bindings](cubic_phase_factors.json)

For the derivation, we symbolically executed each selected block’s phase over GF(2), setting the block’s guard and using the zero branch for its local HMR outcomes. A wire at the entrance was substituted as a constant only if the full record-polynomial checker found that value on the guard’s support. Contracting the cubic coefficient tensor on pairs of coordinates recovers a three-dimensional space for every emitted block. Multiplying a basis of that space recovers the cubic coefficients. Subtraction gives Q. The independent composite certificate then checks every outcome, including the branches omitted during factor discovery. Initial forms inferred from sampled wire dependencies failed complete validation.

From the competition directory, using the published Kickmix Python environment:

```sh
python inverse_research/compile_phase_repairs.py structure_transport/reference_inputs/invsqrt.kmb /tmp/direct-cubic.kmb
python contextual_compilation/certify_invsqrt.py /tmp/direct-cubic.kmb --output /tmp/direct-cubic.cert.json
```

## Encoding an exponent flag in the mantissa

Write the normalized input as n = x·4ᵏ, where 2²⁰ ≤ n < 2²². On the full domain, the public circuit already flips normalized bit 0 precisely for k = 10. After normalization, the wires (q28, q32, q33, q0, q1) have exactly 12 possible five-bit patterns. In the listed little-endian order their integer values are 0 through 8, then 15, 16 and 24. [Full multiplicities and measured costs](verification.json)

For z in this support, two reversible maps of the form z ↦ z ⊕ v[(a·z)(b·z)] set its first coordinate to zero. Their triples (v,a,b) are (9,6,9) and (19,7,17). Neither an affine transformation nor a single affine-conjugated Toffoli places all 12 states in a hyperplane. The second map would erase q28, so its control product equals the old q28. The measured encoder copies that existing value to the other targets and repairs its HMR sign with a CZ on the two control parities. Encoding consumes one Toffoli and decoding consumes two.

The resulting physical circuit keeps q28 clean for the next 1,072 source instructions, verified across all inputs and branches. Later arithmetic makes all 32 patterns of the same five wires reachable, and the whole circuit still uses 36 qubits. The measured version increases the component cost to 60,253.776. It is an executable workspace-encoding experiment. [Encoding implementation](compile_exponent_marker.py)

```sh
python inverse_research/compile_exponent_marker.py structure_transport/outputs/invsqrt_dead_guard_cleanup.kmb /tmp/exponent-marker.kmb
python contextual_compilation/certify_invsqrt.py /tmp/exponent-marker.kmb --output /tmp/exponent-marker.cert.json
```

## The integer identity behind a public carry repair

The pinned public circuit measures q24 at canonical instruction 24,616. Its result controls five T rotations on later values of q34, a T or T† on each of the two endpoint values of q3, and an S or S† on each endpoint value of q4. Let f be the value of q24 just before measurement, and let a and b denote the initial and final values of the two-bit word 2q4 + q3. The five q34 values are c₁ through c₅. The observed wire values obey the ordinary integer equality

```text
4f = b − a + c₁ + c₂ + c₃ + c₄ + c₅.
```

Each quarter-turn of a Z exponent contributes π/4 radians. When the measurement result is one, these nine gates therefore apply the sign (−1)ᶠ that the measurement produced. This explains how seven conditional T gates and two conditional Clifford gates repay the carry after its original wire has been reused. The exact interpreter found that all ten observed wire values are independent of every previous measurement outcome. The integer residual vanishes on all 3,133,452 inputs, including the 1,428,479 on which f equals one. This identity belongs to the published circuit. [Integer proof receipt](integer_carry_verification.json) · [Public comparison circuit](https://www.kaggle.com/datasets/ghazarosbarseghyan91/vqcc-combo-candidates)

The check uses Python 3.12 or newer and the same Kickmix environment as the other proofs.

```sh
python inverse_research/verify_integer_carry.py structure_transport/reference_inputs/invsqrt.kmb
```

### Minimum T count for this repair

Seven T gates are necessary if the repair can place diagonal gates at top-level cuts in the next 2,500 canonical instructions, using the saved result as its condition. The allowed gates are T or T† on a physical wire, arbitrary free S, Z and CZ on available wires, and a constant phase. Allowing the constant odd phase to cost one only enlarges the search. The original Toffolis, wire assignments and arithmetic remain part of the model. A changed arithmetic circuit or an extra CNOT conjugation can expose additional observables. [Lower-bound verifier](verify_carry_t_floor.py) · [Reproducible receipt](carry_t_floor.json)

For a lower bound it suffices to restrict to one padded history and a subset of inputs. On 9,724 inputs the 464 distinct single-wire and constant phase columns form a 279-dimensional binary quotient after free phase identities are imposed. Doubling a T gives a free S, so each odd-cost column is used at most once in a minimum repair. The script enumerates all 16,649,945 subsets of at most three columns. No two subsets sum to the required syndrome, even after a 64-bit linear projection. This rules out every repair of weight at most six. The seven public gates attain the exact syndrome, and the integer proof above establishes their correctness over the entire domain. The following command regenerates the lower-bound receipt in the Kickmix environment with NumPy.

```sh
python inverse_research/verify_carry_t_floor.py structure_transport/reference_inputs/invsqrt.kmb
```
