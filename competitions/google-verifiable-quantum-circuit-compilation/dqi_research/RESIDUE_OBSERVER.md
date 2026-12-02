# A residue phase before the DQI conversion

The editable continued-fraction decoder exposes a numerator and a locator before converting them for its Chien scan. At that boundary the entire requested phase equals one coefficient of a polynomial remainder. Keeping 512 reciprocal coefficients gives a 64,260-Toffoli arithmetic construction for the middle of the circuit. This construction uses at least 6,960 qubits with the source registers live. Our submission candidate uses the 900-qubit circuit with the seventh-anchor selector documented in [README.md](README.md).

## Boundary and observable

On the published synthesis chart the rational function is

$$
\frac{A(X)}{B(X)}=\sum_{\beta}\frac{w_\beta}{X-\beta},
\qquad w_\beta=e_\beta\,\beta P(\beta).
$$

Here $e_\beta$ is the physical error magnitude, $P$ is the chart's known node polynomial and $B$ is monic of degree 35. The denominator includes padding when the true error weight is below 35. Its common factors with $A$ cancel in the rational function. The editable program calls its converter, scan and inverse converter in sequence before passing the original registers and measurement history to the inverse synthesis. A replacement for this middle must restore both polynomials and release all additional workspace. The upstream native 900-qubit file lacks an identified, phase-certified splice at this boundary. An earlier 888-to-900 direct transplant in a different extraction stage failed its odd-weight reverse-entry check. [Editable call sequence](https://github.com/Acceleratorer/quantum-circuit-compilation-clean/blob/7b6b08bfeeb708cfb3e30a913ddb6d8186a5fd44/src/dqi/pro_q2_897/final_decoder/decode.py#L262) · [Source rational-function construction](https://github.com/Acceleratorer/quantum-circuit-compilation-clean/blob/7b6b08bfeeb708cfb3e30a913ddb6d8186a5fd44/src/dqi/pro_q2_897/exp/confluent_extract/model.py#L109)

Turn the measured bit mask into its trace-dual field element $m_\beta$, so its binary dot product with $e_\beta$ equals $\operatorname{Tr}(m_\beta e_\beta)$. Interpolate the classical polynomial $M$ of degree at most 4,094 with $M(\beta)=m_\beta/(\beta P(\beta))$ on the nonzero field elements of this chart. Then

$$
\sum_\beta w_\beta M(\beta)
= [X^{-1}]\,M(X)\frac{A(X)}{B(X)}
= [X^{34}]\bigl(M(X)A(X)\bmod B(X)\bigr).
$$

The first equality follows by expanding each simple pole at infinity. The second uses polynomial division and the leading coefficient of monic $B$. Taking the binary trace gives the physical phase. Common factors of $A,B$ do not contribute spurious poles. A chart with physical zeroes of $\beta P(\beta)$ needs its own treatment at those labels.

## What was tested

[residue_observer.py](residue_observer.py) checks agreement between the upstream classical synthesis output, direct polynomial remaindering, three independent Frobenius split values, and the original bit-mask pairing. Two random cases at each weight from 0 through 35 passed. Seventy of the 72 cases had common padding factors. The tested source chart had no interpolation-pole exceptions in this sample.

[small_residue_circuit.py](small_residue_circuit.py) emits an actual Kickmix phase circuit over GF(8) using explicit HMR cleanup. On all 4,096 possible degree-two numerator/locator bit strings, every single-bit mask, zero, and eight additional random masks, 122,880 native trajectories returned the correct relative phase, restored all inputs and cleared all work qubits. The circuit uses 21 qubits and 72 CCX/CCZ. Its final contraction consists of 132 classically controlled Z/CZ instructions. [Recorded results](residue_verification.json)

## A costed large-field construction

Write $a(t)=t^{34}A(1/t)$, $b(t)=t^{35}B(1/t)$, so $b(0)=1$. For $D=2^s$, put $F=a b^{D-1}$ and $C=b^{-1}\bmod t^N$, $N=\lceil4095/D\rceil$. Then

$$
[t^k](a/b)=\sum_{i+Dj=k} F_i C_j^D.
$$

The power $D$ acts linearly on a field word. Once the two sides are live, the mask-dependent trace pairing is bilinear over bits. Each pair of bits requires at most a mask-controlled CZ, which the organizer prices at zero Toffolis. This removes the last field-multiplication layer.

Store the reciprocal coefficients and stream $F$ at $35D$ distinct field points. An arbitrary polynomial of degree below $35D$ is determined by those values. The interpolation weights and mask can be combined classically. For the reciprocal, $C(t)=b(t)C(t)^2$ to the required order. Its odd and even coefficients each reduce to a middle convolution. Computing a window of $L$ coefficients with a length-$k$ kernel takes at most $L+k-1$ field products by transposed evaluation/interpolation. At the final uncomputation of each fresh array, measure it in the X basis and apply the quadratic phase of its retained source operands with classically controlled CZ. The same cleanup applies to temporaries in scalar addition chains. The field-multiplication circuit uses 42 priced gates per GF(4096) product. [Source field kernel](https://github.com/Acceleratorer/quantum-circuit-compilation-clean/blob/7b6b08bfeeb708cfb3e30a913ddb6d8186a5fd44/src/dqi/pro_q2_897/exp/arithmetic/field.py) · [Source transposed middle-product construction](https://github.com/Acceleratorer/quantum-circuit-compilation-clean/blob/7b6b08bfeeb708cfb3e30a913ddb6d8186a5fd44/src/dqi/pro_q2_897/exp/convert/kernels.py)

| Split $D$ | Streamed points | Reciprocal words | GF products, evaluation + reciprocal | Middle CCX/CCZ upper bound | Qubits live before stream temporaries |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 140 | 1,024 | 280 + 1,235 | 63,630 | 13,104 |
| 8 | 280 | 512 | 840 + 690 | 64,260 | 6,960 |
| 16 | 560 | 256 | 1,680 + 401 | 87,402 | 3,888 |
| 32 | 1,120 | 128 | 4,480 + 240 | 198,240 | 2,352 |

The source comparison for the 888-qubit lineage is 63,336 static Toffolis for conversion, 44,275 for scanning and 65,674 for inverse conversion, or 173,285 total. An unrelated 900-qubit binary cannot inherit that ledger without a matched boundary. The table prices the proposed large-field arithmetic and records a storage lower bound for this implementation. No complete large-field KMB has been built for this observer. [Competitor's negative-results ledger, NR-0083](https://www.kaggle.com/datasets/manwithacat/vqcc-chemistry-negative-results)

## Reducing storage

A shorter algebraic representation of the reciprocal satisfies $b V_N=1+t^N R_N$, with $V_N=b^{-1}\bmod t^N$ and $\deg R_N<35$. Split $F$ into its $D$ residue classes of coefficient indices. At an interpolation point $c=\gamma^D$, these $D$ values are the coordinates of $F$ in the local algebra modulo $(t-\gamma)^D$. When $b(\gamma)\ne0$ the product needed for the contraction becomes

$$
F(t)V_N(\gamma)^D\equiv
\frac{a(t)\,(1+\gamma^N R_N(\gamma))^D}{b(t)}
\pmod{(t-\gamma)^D}.
$$

This trades a 128–1,024-word bank for a 35-word tail and reciprocal jets at the interpolation points. Independent storage of $A,B,R_N$ already costs 1,260 qubits. A base-field zero of $b(\gamma)$ requires a pole-safe rule. An extension point outside the error locations and known padding factors is one way to make the denominator invertible on a verified chart. A quantum full-width cost for this method remains open.

The tail can be translated into an existing same-width numerator on a squarefree chart. Reversing the identity gives

$$
X^{34}R_N(1/X)=X^{N+34}\bmod B(X).
$$

Choose a slightly longer series so $N+34=j2^k$ with $j<35$. On a squarefree chart, $\Phi_B:z\mapsto z^2\bmod B$ is an invertible binary linear map. Conjugating the single-bit translation by $X^j$ with $\Phi_B^k$ adds the entire reversed tail to an arbitrary dirty numerator. For strides 8, 16 and 32, $(N,j,k)$ can be $(542,18,5)$, $(270,19,4)$ and $(134,21,3)$ respectively. This uses the original monic $B$ even when $B(0)=0$.

[check_dirty_tail.py](check_dirty_tail.py) confirmed this translation against the independent series tail in 108 trials across 36 synthesized locators. In these source charts the irreducible factors have degrees one or two over GF(4096), so 24 squarings restore an arbitrary dirty polynomial. A repeated root destroys the permutation. For example, $X$ is nonzero modulo $X^2$ and its square is zero. A full 900-qubit implementation still needs a circuit for the forward and inverse modular squaring, a price for using it at all required access points, and a proof for its actual source chart.

There is a concrete way to use part of the numerator as temporary storage in the terminal contraction. Let $u_\gamma(A)$ be a linear observation of the first $D$ jet coordinates at $\gamma$. Choose a polynomial $w$ of degree below 35 divisible by $(t-\gamma)^D$ with $w(\delta)=1$ at a different point. The transformation $T(Z)=Z+w Z(\gamma)$ is linear and self-inverse. If a cleanly reversible circuit can XOR $R(B)$ into a dirty numerator, alternating it with $T$ translates $A$ by $w R(\gamma)$ in two oracle calls. The jet stays fixed, while $A(\delta)$ shifts by $R(\gamma)$. Applying $\operatorname{Tr}(u_\gamma(A)A(\delta))$ before and after the translation isolates the desired cross term with real phases. For $m$ distinct base-field points, simultaneous storage directions fit when $m(D+1)\le35$. At strides 8 and 16, the classical witness checked 72 full-width dirty phase batches covering 180 reciprocal-jet observations. Each batch reproduced the independently calculated phase and restored the arbitrary original numerator. The local batching schedule still incurs heavy recomputation. At stride 16 it uses 304 interpolation points in 152 batches. Each batch translates and restores its dirty directions with four tail-oracle calls. At four forward or inverse squarings per side of each call, that is 4,864 uses of the quotient Frobenius or its inverse, before pricing the reciprocal jets. A competitive construction must share tail work over many more points or implement the global pairing in a small number of dirty translations. A full implementation must also handle poles and verify the native splice.

A separate route turns the observed numerator map into a permutation. At most 4,095 distinct values $M(\beta)$ occur among the 4,096 field elements. Choose an omitted $c$ and multiply the numerator by $M+c$ modulo $B$. The additional phase is $\operatorname{Tr}(c A_{34})$, since $A_{34}=\sum_\beta w_\beta$. Known nonphysical padding factors can be given unit values by adding a multiple of $X^{4095}-1$ to the classical mask polynomial before quotient multiplication. This uses the Chinese remainder theorem when the padding factors and $X^{4095}-1$ are coprime. On the physical input the parallel choice $m'_\beta=m_\beta+c\beta$ has the free syndrome repair $\operatorname{Tr}(c S_1)$. The outstanding task is an in-place implementation of the resulting unit multiplication with a competitive gate count. [check_unit_mask.py](check_unit_mask.py) checks four independent masks at all 4,095 nonzero field points, enforces unit value on the 71-degree padding polynomial, and checks both phase repairs.

## Four translations for a global terminal phase

Let $L(A,R)$ be the terminal contraction over 315 fixed interpolation points for stride $D=16$, and define $F(U)=L(U,U)$. The contraction is linear in its first entry and applies the $D$-power Frobenius to scalars in its second. Therefore

$$
F(A+rR)+F(A)=r^D L(A,R)+r L(R,A)+r^{D+1}F(R).
$$

For $r$ equal to 1, 2 and 4, the three corresponding equations isolate the ordered term $L(A,R)$. Their field weights are 3895, 3390 and 326 in the competition's polynomial basis. Evaluating the four phases at $A,A+R,A+2R,A+4R$ and returning to $A$ takes four scaled dirty tail translations across the entire field. At a simple root of $b$ the last surviving jet uses $R'$ and $b'$. At a multiple root the folded jet vanishes. These rules avoid a root-free interpolation assumption.

[check_global_polarization.py](check_global_polarization.py) reproduces the full field coefficient on 72 source-derived examples and two deliberately repeated-root controls. Of the 74 cases, 53 contained interpolation poles. The test covered 116 simple poles and two repeated poles. The translation count falls from 608 in the local schedule to four. Each of the four phase evaluations still requires mask-dependent reciprocal jets. The complete 900-qubit board circuit and its gate count remain open. [Recorded field results](residue_verification.json)

## Reproduce

Download the pinned editable source oracle linked below, or use a previously reviewed local checkout. The scaled native test also requires the organizer's Kickmix 0.1 extension. [Source audit.py](https://github.com/Acceleratorer/quantum-circuit-compilation-clean/blob/7b6b08bfeeb708cfb3e30a913ddb6d8186a5fd44/src/dqi/pro_q2_897/playbook/exp/cf_check/audit.py)

```sh
python residue_observer.py --oracle /path/to/pro_q2_897/playbook/exp/cf_check/audit.py --repeats 2
python check_unit_mask.py /path/to/pro_q2_897/playbook/exp/cf_check/audit.py
python check_dirty_tail.py /path/to/pro_q2_897/playbook/exp/cf_check/audit.py
python check_global_polarization.py /path/to/pro_q2_897/playbook/exp/cf_check/audit.py
PYTHONPATH=/path/to/official/kickmix python small_residue_circuit.py
```
