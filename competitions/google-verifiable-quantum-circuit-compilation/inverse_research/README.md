# Inverse-square-root compilation experiments

For the full inverse domain, a constructive 29-rotation readout and a complementary-pattern lower bound of 23 separate phase representation from its reversible selection cost. [Rotation bounds and independent checks](ROTATION_COVER.md)

The four-digit inverse root interface has exact Boolean multiplicative complexity seven. A separating set of 18 legal rows rules out six ANDs. At nine digits the forward stage requires at least 21. [Root-stage proofs and programs](ROOT_CLOSURE.md)

The 36-qubit Elias T.-H. Shieh circuit with SHA-256 prefix `4c903fac` has 147 disjoint phase-repair regions that can each be replaced by a directly controlled cubic phase. The organizer’s verifier passes the resulting circuit on 200,540,928 shots. Its reaction depth falls from 1,641 to 1,541. Both versions use exactly 1,433.75 expected native Toffoli-like gates, 4.5 expected T gates and 33 fine rotations. These resource counts give the same expected leaderboard contribution. [Organizer verifier results and exact checks](verification.json)

## The published return-carry fold

Aaron Flouro’s 36-qubit update, SHA-256 prefix `19ac00a3`, changes one block in the return from the high-order correction. Let $A$ and $B$ be the independent fair measurement bits numbered 1384 and 1388. The earlier circuit builds two temporary nonlinear functions under $B$ and builds them again under a later parity guard that includes a fresh measurement. The update prepares those functions once under $A\lor B$. It repays a cubic sign with a CCZ under $B$ and uses Clifford phases under $A(1-B)$. The union occurs with probability $3/4$. Across the block the expected CCX count falls from $37/8$ to $29/8$, the expected HMR count falls by one, and the new CCZ costs $1/2$ in expectation. The whole circuit saves exactly half a native Toffoli per execution. [Public bundle and attribution](https://www.kaggle.com/datasets/aaronflouro/vqcc-33-62172-bundle) · [Exact source and resource audit](h1_fold_audit.json)

The ten live data coordinates entering this block take exactly 550 distinct values across all 3,133,452 inputs. The exact record interpreter proves that those coordinates are independent of every previous measurement outcome. The other four wires used by the block start clean. On each of the eight branches of $A$, $B$ and the adjacent return bit, we deleted each active paid gate and allowed arbitrary Z and CZ payments at all top-level cuts on the block’s data and temporaries. All 33 deletions failed on reachable inputs. We also tested all 70 ways to delete two active paid gates and insert one CCZ on any three parities at a single cut, together with the same free signs. Six cut spaces could represent the residual as a sum of cubics. Exhaustively testing possible first factors excluded a single CCZ in all six. This bounds the tested replacements on these wires. Changing the carry representation, the neighboring block or the allowed temporary operations remains an open construction. [Reproduce the finite search](h1_fold_audit.py) · [Per-branch counts](h1_fold_audit.json)

```sh
python inverse_research/h1_fold_audit.py old-invsqrt.kmb folded-invsqrt.kmb --output h1-audit.json
```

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

This encoding also supplies the centered variable for a degree-two approximation to the requested phase. For $D=8q+4$, let $\sigma=+1$ when q is odd and $-1$ otherwise. Then $n-D^2=64(s-\sigma t)+(n\bmod64)-16$. On each root bin, subtracting the third Chebyshev polynomial from the cubic Taylor expansion of $1/\sqrt n$ leaves a quadratic. Exact squared integer inequalities place that quadratic inside the required relative tolerance on all 3,145,728 normalized mantissas. It uses at most 0.632076 of the tolerance in the floating-point diagnostic. The full native design below uses a fixed-point correction with a small cubic term. [Numerical and circuit verifier](verify_centered_root.py)

```sh
python inverse_research/centered_root.py /tmp/root.kmb --carry-qubits 3
python inverse_research/centered_root.py /tmp/root-inverse.kmb --carry-qubits 3 --reverse
python inverse_research/verify_centered_root.py
```

### A native phase for the interval center

The centered-root register supports a complete phase block for $1/(8q+4)$. With 33 total qubits it uses 385 Toffolis and 26 fine rotations, including root computation, reciprocal digits, input restoration and workspace cleanup. The eight resource settings range from 435 Toffolis at 31 qubits to 260 at 38 qubits. The 33-qubit circuit passes every normalized mantissa and all $2^{144}$ padded measurement outcomes. [Phase generator](center_reciprocal.py) · [Counts, hashes and exact verification](center_reciprocal_verification.json)

Put $m=2q+1$. Since m is odd, doubling a residue modulo m is reversible. For an ordinary remainder r, store $w=r-q-1$ in nine signed bits. If s is the sign bit of w, the quotient digit is $1-s$. The new signed word is $2w+q+1$ when s is one and $2w-q$ otherwise. Its lowest bit XOR the lowest bit of q recovers s. A ripple add can therefore overwrite the old word, and the quotient bit can receive its phase immediately. Choosing $r=256$ makes the initial word $255-q$, which costs only CNOT and X gates to prepare.

After 26 emitted digits, the phase in turns is $2^{-36}\lfloor 2^{26}\cdot256/m\rfloor$. The remaining word depends only on seven root bits. Measuring its nine wires leaves a sign whose Boolean polynomial can be evaluated with 15 Toffolis. Four nonlinear monomials on three root bits and eleven on the other four suffice, since their pairwise products can be applied as free CZ gates controlled by the measurement records.

Adding the exact scalar within-bin correction to the quantized center passes the required integer inequalities on all 3,145,728 normalized mantissas. The largest floating-point diagnostic is 0.750146 of the allowed error. The exponent-scaled and corrected circuits below build on this phase block. [Independent phase and quantization checks](verify_center_reciprocal.py)

```sh
python inverse_research/center_reciprocal.py /tmp/root-center-phase.kmb --carry-qubits 2
python inverse_research/verify_center_reciprocal.py
```

### Exponent-scaled center on the raw competition inputs

The raw-input circuit computes $k$ and $n=4^k x$, encodes the root, applies the scaled center phase, and reverses the arithmetic. It returns the original 22 input qubits and clean workspace. The exact output in turns is $2^{-36}\lfloor 2^{36+k}/(8q+4)\rfloor$. The full record and numerical check covers all 3,133,452 competition inputs and $2^{361}$ padded outcomes. The native costs are 38 qubits, 774 expected Toffoli-like gates, one T and 33 fine rotations. [Native generator](scaled_center_reciprocal.py) · [Exact checks and circuit hash](scaled_center_verification.json)

The exponent enters the nine-bit remainder before the first phase observation. For $k\ge2$, the ordinary remainder is $2^{k-2}$, at most 256. For $k=1$, use $r=q+1$ and subtract half a turn. For $k=0$, the signed word is $(q\mathbin{\mathrm{>>}}1)\mathbin{\mathrm{XOR}}(-(q\bmod2))$. A quarter-turn correction supplies the required phase. A single sequence of 36 binary place values covers all eleven exponents. At the end, the measured remainder depends on seven root bits and four exponent bits. The eleven legal exponents require six nonlinear monomials on those four bits, and the root address requires 120 further nonlinear monomials.

The difference between the analytic quadratic and the exact interval center gives a scalar within-bin correction. Adding it to the native scaled center passes a separate integer check at every input, using at most 0.750146 of the tolerance in the floating-point diagnostic. [Independent verification](verify_scaled_center.py)

```sh
python inverse_research/scaled_center_reciprocal.py /tmp/scaled-root-center.kmb
python inverse_research/verify_scaled_center.py
```

### Feeding the within-bin correction into a phase digit

One more radix-four root step exposes $b=[n\ge(8q+4)^2]$ on an existing data wire. Replacing the normalized numerator 256 with $(513-2b)/2$ needs the same 26 fine rotations. The normalized circuit takes 33 qubits and 418 Toffolis and passes all 3,145,728 normalized inputs and $2^{177}$ padded outcomes. In the raw circuit a signed update to the quotient remainder at digit $11-k$ implements the same correction. It uses 38 qubits, 986.5 expected native Toffolis, one T and 33 fine rotations. All 3,133,452 raw phase outputs equal $2^{-36}\lfloor(513-2b)2^{25+k}/m\rfloor$. This first correction uses up to 32,768.4 times the allowed inverse-square-root error. [Normalized generator](corrected_center.py) · [Raw generator](corrected_scaled_center.py) · [Both source-bound checks](corrected_center_verification.json)

For a general streamed binary numerator, let $p,a$ be consecutive bits. Store $w=\lfloor t/2\rfloor$ for a signed remainder $t$ with implicit low bit $1-p$. The next signed remainder is $2t+a+m$ for $t<0$ and $2t+a-m$ otherwise. This changes the ordinary word update by $a-p$. If $u$ is the original low result bit, the ripple carry becomes the majority of $1-u,a,1-p$. One extra measured AND computes it. The original sign follows from the new low bit, the low root bit and $a\oplus p$. Each tested carry setting passes all 196,608 legal arithmetic transitions. Its measured version agrees with a coherent reference on every 22-bit input and padded record. [Transition and circuit verifier](verify_corrected_center.py)

### A complete integer-dividend circuit

The complete circuit factors the local nonlinearity through one scalar $t=8(16m^2-n)/m^2$. Since $n=16m^2(1-t/128)$, the normalized numerator is $256(1-t/128)^{-1/2}$. The first terms are $256+t+3t^2/512+5t^3/131072$. The last two coefficients are small enough to evaluate their terms with only ten and four fractional input bits. The leading multiplication uses one 19-bit coefficient per root bin. [Native arithmetic generator](integer_dividend.py)

Define $\operatorname{round}(z)=\lfloor z+1/2\rfloor$. The complete integer specification is

$$
\begin{aligned}
B&=\operatorname{round}(2^{35}/m^2),&
T&=\operatorname{round}((16m^2-n)B/2^{13}),\\
J&=\operatorname{round}(T/2^9),&
K&=\operatorname{round}(T/2^{15}),\\
H&=256\cdot 2^{19}+T+
\operatorname{round}(3J^2/2^{10})+
\operatorname{round}(5K^3/2^{10}),&
\theta&=2^{-36}\left\lfloor H2^{7+k}/m\right\rfloor \pmod 1 .
\end{aligned}
$$

The two coefficient-table circuits emit those exact digits for every raw input. Both pass the independent squared-integer accuracy check. Their largest error is 0.916236 of tolerance at $x=1,219,033$. Their independent record proofs cover every padded measurement outcome, including input restoration, workspace and measurement-dependent phase. [Verification program](verify_integer_dividend.py) · [Source hashes, gates and certificates](integer_dividend_verification.json)

| Complete circuit | Qubits | Expected native Toffolis | T | Fine rotations | Padded outcome bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Register-by-register reference | 305 | 4,977 | 1 | 33 | 2,276 |
| Reachable-state lowering and wire reuse | 234 | 3,817 | 1 | 33 | 2,396 |
| In-place root residual and two streamed divisions | 99 | 2,956 | 1 | 33 | 2,749 |
| Cyclic quotient with late exponent correction | 95 | 2,717 | 1 | 33 | 2,602 |
| Elias T.-H. Shieh public circuit | 36 | 1,433.75 | 4.5 | 33 | 1,609 |
| Aaron Flouro public fold | 36 | 1,433.25 | 4.5 | 33 | 1,606 |

The organizer's verifier passed the reduced circuit on all 200,540,928 scheduled shots. Its inverse component cost was 947,901.49130, with 4,050.86107 Toffoli equivalents and reaction depth 1,255. The measured worst input was the same one found by the exact checker. [Organizer resource result](integer_dividend_official.json)

The lowering removes 543 zero ANDs, 270 ANDs that equal affine wire values, 283 coherent AND uncomputations and 64 inactive controlled swaps. Each Boolean identity is checked as a full-domain truth table before rewriting. An output expressible as an affine function of the other wires can be restored after an HMR, with its old value's sign repaired by the input AND and that affine expression. Quantum wires with disjoint live intervals share physical locations. Classical records use five storage bits. The donor continues to give the lower inverse resource cost. [Lowering implementation](reduce_integer_dividend.py)

```sh
python inverse_research/verify_corrected_center.py
python inverse_research/integer_dividend.py /tmp/integer-dividend.kmb
python inverse_research/reduce_integer_dividend.py /tmp/reduced-dividend.kmb
python inverse_research/verify_integer_dividend.py
```

### Thirty fine rotations from the raw input

The folded-grid circuit computes all of its control bits from the 22-bit input $x$. Its fine angles are the 30 binary multiples of $d=2{,}181{,}570{,}689$ in units of $2^{-64}$ turns. In those units a T phase has period $P=2^{61}$, with $\lfloor P/d\rfloor=K=2^{30}-2^{24}$ and $P\bmod d$ within 0.00013 of half a step in units of $d$. Wrapping a selected index through $P$ gives the finest part of the grid a second, interleaved set of phase values. [Angular bounds and other constructions](ROTATION_COVER.md) · [Readout on supplied addresses](folded_angles.py)

For a circuit-sized selector, compute $G=\lfloor4\cdot2^{64}/(d\sqrt{x})\rfloor$ as the integer square root of $\lfloor C/x\rfloor$, with $C=\lfloor16\cdot2^{128}/d^2\rfloor$. Put $q=\lfloor8/\sqrt{x}\rfloor$, $f=[x\ge2^{19}]$, $V=G-(4K+2)q+2-f$, and $h=f\,[\operatorname{bit}_1(V)=1]$. The fine index is $\lfloor V/4\rfloor+(K+1)h\bmod 2^{30}$ and the coarse index is $q-h\bmod8$. The tests for $q\ge j$ are simply $x\le\lfloor64/j^2\rfloor$. Those predicates and $h$ determine one 32-bit addend. Adding it to the low root bits exposes the 30-bit index directly.

Both non-restoring arithmetic stages use signed remainders. In division, if $R<0$ represents the nonnegative remainder $R+x$, the next trial remainder after input bit $b$ is $2R+b+x$; otherwise it is $2R+b-x$. Its sign gives the quotient bit. In the root stage, let $p$ be the current root prefix. A negative $R$ represents $R+2p+1$. Bringing down digit $b$ in base four gives the trial $4R+b+4p+3$ in the negative case and $4R+b-4p-1$ otherwise. Its sign gives the next root bit. The root step overwrites the quotient wires and returns them when reversed. Each temporary binary carry $a+(a+b)(a+c)$ is erased by HMR after the sum $s=a+b+c$ is written. Applying its sign as $a+(a+c)(s+c)$ removes the measurement phase on either outcome.

The complete KMB uses **192 physical qubits, 4,436 charged gates, one T and 30 fine rotations**. Every one of the 3,133,452 raw inputs was replayed on the reloaded binary. Every phase matched the independently computed integer selector and the organizer's tolerance, and every wire was restored. The smallest remaining synthesis margin was 76,232,093 units of $2^{-64}$ turns. The 36-qubit incumbent has the lower competition cost. To reproduce, run `python folded_selector.py "$RUN/selector.json" --emit "$RUN/selector.kmb" --native-all` in the organizer environment. [Native compiler](folded_selector.py) · [Full-input receipt](folded_selector.json)

### Overwriting the root residual with quotient digits

The 99-qubit circuit obtains its slope by dividing twice by $m$. Let $R=16m^2-n$. Immediately after the normalized root chart, the low fifteen input wires contain $y=64(s\bmod512)+(n\bmod64)$. In these same wires

$$R\equiv\mathop{\mathrm{NOT}}y+17+64\bigl(q\mathbin{\mathrm{XOR}}(-[q\text{ is even}])\bigr)\pmod {2^{15}}.$$

Each addend bit is constant or affine in the root bits. One reversible addition therefore provides the complete signed residual without a squared-center lookup. [In-place circuit](inplace_integer_dividend.py)

For each streamed bit $a$, store a ten-bit signed remainder $t\in[-m,m)$. Its old sign $s$ exits the register as the quotient digit $1-s$. The incoming wire takes its place as the new low remainder bit $1-a$. The nine high bits receive the addition

$$\lfloor t'/2\rfloor\equiv (t\bmod512)+(q\text{ if }s\text{ else }\mathop{\mathrm{NOT}}q)+a\pmod{512}.$$

The two-stage pipeline computes $T=\operatorname{round}(2^{22}R/m^2)$ from fourteen magnitude bits, 23 zero precision bits and two flush steps. The root-bin endpoints imply $|R|\leq 32m+15<m^2/8$ for every $m\ge257$. Hence $\lfloor |R|2^{23}/m^2\rfloor<2^{20}$ and the first nineteen of the 39 outgoing wires are zero. Reusing them for incoming precision bits requires only six further zero wires. A single stage takes eight Toffolis with eight reusable carry qubits. The measured step passes all 196,608 legal signed transitions. The full-domain miter covers every 22-bit input and measurement record. [Division transition](destructive_division.py) · [Native transition frontier](corrected_center_verification.json)

For the remaining correction, write $J=\operatorname{round}(T/512)=32A+B$ with signed six-bit $A$ and unsigned five-bit $B$. The circuit uses the fraction in the preceding section with the integer numerator

$$ H=256\cdot2^{19}+T+3A^2+\operatorname{round}\left(\frac{5\lceil A/2\rceil^3}{1024}\right)
+\left\lfloor\frac{3AB+16}{16}\right\rfloor+
\left\lfloor\frac{3B^2+640}{1024}\right\rfloor . $$

The split rounding lets the two small tables and one six-by-five-bit cross product supply the correction. The two division remainders, input and workspace all return to their prescribed outputs. Every raw phase agrees exactly with this integer expression, with worst error 0.812637 of tolerance at $x=1,201,475$. The 99-qubit version passed all 200,540,928 organizer shots with inverse cost 315,410.83369. [Full-domain phase and record certificates](integer_dividend_verification.json) · [Organizer result](inplace_dividend_official.json)

The 95-qubit version delays the exponent until the final quotient is available. Let $k$ be the normalization exponent, $P=\min(\lfloor 2^7H/m\rfloor,2^{26}-1)$, and $v=P\mathbin{\gg}(26-k)$. Rotate $P$ to the left by $k$ positions on a 26-bit ring and emit the 36-bit phase numerator

$$Y=\mathrm{rotl}_{26}(P,k)+2^{26}v-(v\bmod128)\pmod{2^{36}}.$$

Only seven wrapped low bits require fine correction angles. The entire circuit uses 33 fine rotations. The native fixed-record numerator agrees with this expression on every raw input, and the record proof covers all $2^{2602}$ padded histories. The phase checker finds the same worst input and 0.812637 tolerance fraction as for the 99-qubit circuit. [Native quotient compiler](ring_integer_dividend.py) · [Compiler hashes and exact certificates](integer_dividend_verification.json)

The organizer’s verifier passed the corrected 95-qubit binary on all 200,540,928 shots. Its inverse cost was 279,961.95487, with 2,946.96795 Toffoli equivalents and reaction depth 1,645. The lower inverse cost determines portfolio selection. The 36-qubit public fold scored 60,127.75587 in the same verifier, so the independent quotient circuit stays a research reference. [95-qubit organizer result](ring_dividend_official.json) · [36-qubit source audit](h1_fold_audit.json)

```sh
python inverse_research/inplace_integer_dividend.py /tmp/inplace-dividend.kmb
python inverse_research/ring_integer_dividend.py /tmp/ring-dividend.kmb
python inverse_research/verify_integer_dividend.py
```
