# Inverse-square-root compilation experiments

The public 36-qubit inverse-square-root circuit has 147 disjoint phase-repair regions that can each be replaced by a directly controlled cubic phase. The organizer’s verifier passes the resulting circuit on 200,540,928 shots. Its reaction depth falls from 1,641 to 1,541. Both versions use exactly 1,433.75 expected Toffoli-equivalent gates before T gates and rotation synthesis, 4.5 expected T gates and 33 fine rotations. These resource counts give the same expected leaderboard contribution. [Organizer verifier results and exact checks](verification.json)

## Direct cubic phases

The inputs at a repair boundary are Boolean wire values on the actual reachable state. A measured temporary AND can contribute a sign with exponent

```text
f(z) = a(z) b(z) c(z) + Q(z)   over GF(2).
```

Here the three factors are independent parities of the live wires and Q has degree at most two. The compiler computes those parities with CNOTs, applies CCZ, restores the input wires, and applies the signs specified by Q. The source region’s classical guard controls the whole replacement. The output has 1,462 padded measurement variables, compared with 1,600 in the pinned input. The exact checker covers all 3,133,452 inputs and every padded outcome. [Source region discovery](../structure_transport/phase/current_balanced_regions.json) · [Factor and source bindings](cubic_phase_factors.json)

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
