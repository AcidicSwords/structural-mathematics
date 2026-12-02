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

## In-place normalized root and signed remainder

For a normalized 22-bit mantissa $2^{20}\le n<2^{22}$, set $z=\lfloor n/64\rfloor$ and $q=\lfloor\sqrt z\rfloor$. The new reversible circuit converts the top 16 mantissa bits into seven variable root bits and a nine-bit remainder. The low six input bits pass through. Write $t=q\mathbin{\vert}1$, the odd number obtained by setting the low bit of q, and $s=z-t^2$. The missing sign bit of s equals the complement of the low bit of q. The full output determines the original input by $n=64(t^2+s)+(n\bmod64)$. [Native circuit generator](centered_root.py) · [Complete equivalence checks](centered_root_verification.json)

| Total qubits including mantissa | Toffolis to encode | Toffolis to decode |
| ---: | ---: | ---: |
| 24 | 56 | 56 |
| 25 | 50 | 50 |
| 26 | 45 | 45 |
| 27 | 41 | 41 |
| 28 | 38 | 38 |
| 29 | 36 | 36 |
| 30 | 35 | 35 |

Seven radix-four steps read the normalized high word. If q is the preceding root prefix, b its low bit, and d the next two input bits, the new signed residual before extracting its sign is $4s+d+1+(1-2b)(4q+2)$. Its sign determines the next root digit. For $q=2R+b$, the addend to $4s+d$ is $3+8(R\mathbin{\mathrm{XOR}}(-b))$ in two's complement. This requires one short ripple add per step. Each extra carry qubit replaces a coherent carry uncomputation with an X-basis measurement and a Clifford sign correction. All variants were checked against a coherent reference on every 22-bit input and every measurement history. The mathematical root interpretation was checked on all 49,152 normalized high words.

This encoding also supplies the centered variable for a degree-two approximation to the requested phase. For $D=8q+4$, let $\sigma=+1$ when q is odd and $-1$ otherwise. Then $n-D^2=64(s-\sigma t)+(n\bmod64)-16$. On each root bin, subtracting the third Chebyshev polynomial from the cubic Taylor expansion of $1/\sqrt n$ leaves a quadratic. Exact squared integer inequalities place that quadratic inside the required relative tolerance on all 3,145,728 normalized mantissas. It uses at most 0.632076 of the tolerance in the floating-point diagnostic. The encoder, decoder and scalar approximation are separate verified results. Emitting and pricing the full de-normalized phase remains open. [Numerical and circuit verifier](verify_centered_root.py)

```sh
python inverse_research/centered_root.py /tmp/root.kmb --carry-qubits 3
python inverse_research/centered_root.py /tmp/root-inverse.kmb --carry-qubits 3 --reverse
python inverse_research/verify_centered_root.py
```

### A native phase for the interval center

The centered-root register supports a complete phase block for $1/(8q+4)$. With 33 total qubits it uses 385 Toffolis and 26 fine rotations, including root computation, reciprocal digits, input restoration and workspace cleanup. The eight resource settings range from 435 Toffolis at 31 qubits to 260 at 38 qubits. The 33-qubit circuit passes every normalized mantissa and all $2^{144}$ padded measurement outcomes. [Phase generator](center_reciprocal.py) · [Counts, hashes and exact verification](center_reciprocal_verification.json)

Put $m=2q+1$. Since m is odd, doubling a residue modulo m is reversible. For an ordinary remainder r, store $w=r-q-1$ in nine signed bits. If s is the sign bit of w, the quotient digit is $1-s$. The new signed word is $2w+q+1$ when s is one and $2w-q$ otherwise. Its lowest bit XOR the lowest bit of q recovers s. A ripple add can therefore overwrite the old word, and the quotient bit can receive its phase immediately. Choosing $r=256$ makes the initial word $255-q$, which costs only CNOT and X gates to prepare.

After 26 emitted digits, the phase in turns is $2^{-36}\lfloor 2^{26}\cdot256/m\rfloor$. The remaining word depends only on seven root bits. Measuring its nine wires leaves a sign whose Boolean polynomial can be evaluated with 15 Toffolis. Four nonlinear monomials on three root bits and eleven on the other four suffice, since their pairwise products can be applied as free CZ gates controlled by the measurement records.

Adding the exact scalar within-bin correction to the quantized center passes the required integer inequalities on all 3,145,728 normalized mantissas. The largest floating-point diagnostic is 0.750146 of the allowed error. The current native block emits the center contribution. The within-bin correction and input exponent still need a native implementation for a competition submission. [Independent phase and quantization checks](verify_center_reciprocal.py)

```sh
python inverse_research/center_reciprocal.py /tmp/root-center-phase.kmb --carry-qubits 2
python inverse_research/verify_center_reciprocal.py
```

### Exponent-scaled center on the raw competition inputs

The raw-input circuit computes $k$ and $n=4^k x$, encodes the root, applies the scaled center phase, and reverses the arithmetic. It returns the original 22 input qubits and clean workspace. The exact output in turns is $2^{-36}\lfloor 2^{36+k}/(8q+4)\rfloor$. The full record and numerical check covers all 3,133,452 competition inputs and $2^{361}$ padded outcomes. The native costs are 38 qubits, 774 expected Toffoli-like gates, one T and 33 fine rotations. [Native generator](scaled_center_reciprocal.py) · [Exact checks and circuit hash](scaled_center_verification.json)

The exponent enters the nine-bit remainder before the first phase observation. For $k\ge2$, the ordinary remainder is $2^{k-2}$, at most 256. For $k=1$, use $r=q+1$ and subtract half a turn. For $k=0$, the signed word is $(q\mathbin{\mathrm{>>}}1)\mathbin{\mathrm{XOR}}(-(q\bmod2))$. A quarter-turn correction supplies the required phase. This permits a single sequence of 36 equally spaced binary place values for all eleven exponents. At the end, the measured remainder depends on seven root bits and four exponent bits. The eleven legal exponents require six nonlinear monomials on those four bits, and the root address requires 120 further nonlinear monomials.

The unimplemented within-bin phase is the difference between the analytic quadratic and the exact interval center. Adding this correction to the native scaled center passes a separate integer check at every input, using at most 0.750146 of the tolerance in the floating-point diagnostic. [Independent verification](verify_scaled_center.py)

```sh
python inverse_research/scaled_center_reciprocal.py /tmp/scaled-root-center.kmb
python inverse_research/verify_scaled_center.py
```
