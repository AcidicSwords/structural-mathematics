# Projective gauges in the 889-qubit DQI decoder

The public decoder produces 35 numerator coefficients and 36 locator coefficients. Multiplying both polynomials by the same nonzero field value preserves the rational function used to compute the physical error amplitudes. A circuit with a monic locator can therefore use a truncated-series kernel with unit constant term on the reversed polynomial. The terminal seed contains just two numerator and three locator words. Its projective scale propagates through all 33 remaining linear synthesis steps. [Source interface](EDITABLE_DECODER.md) · [Native generator](projective_key.py)

## Complete native circuits

The reference construction divides those five seed words by the actual final leading coefficient. If that coefficient is zero, it uses one as the divisor. As a result, the leading field word belongs to $\{0,1\}$ in every input state. Eleven of its physical qubits are clean at the middle. The construction retains a separate 12-qubit scalar so the original endpoint can be restored on the return.

A second construction changes the scalar already used by the native endpoint. On the 1,536 organizer-sampled syndromes used for the internal checkpoint, all 71 coefficients were exactly the projective rescaling of the parent for both implementations. Every tested locator was monic. [Native and organizer receipts](projective_key_receipt.json)

| Complete circuit before the public 56-gate postpass | Qubits | Static Toffoli-like gates | Measured mean | Organizer shots | Value or workspace errors | Phase errors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original | 889 | 333,740 | 333,293.9560 | 102,400 | 1 | 0 |
| Five-word reference normalization | 901 | 339,171 | 338,461.9418 | 102,400 | 1 | 0 |
| Direct normalization in F10 | 916 | 334,009 | 333,718.3750 | 2,048 | 0 | 0 |
| Narrow direct normalization in F10 | 903 | 334,254 | 333,954.6533 | 2,048 | 0 | 0 |
| Narrow direct normalization with split predicates | 901 | 334,253 | 333,953.7285 | 2,048 | 0 | 0 |
| Original chart with reciprocal bit loan | 889 | 333,685 | 333,240.1870 | 2,048 | 0 | 0 |

The original and reference made their single full-run error on the same input, shot 19,553 at seed 681516. Each passed the organizer's confidence criterion. The F10 and reciprocal-bit rows use shorter evaluations. The public leaderboard uses the complete portfolio, its own sample and the competition scoring rule. These circuit variants provide a verified interface for a replacement observer. Their measured width and Toffoli costs exceed those of the current portfolio's DQI component. [Organizer results and error indices](projective_key_receipt.json)

## Recovering the terminal scale

The field is $F=\mathrm{GF}(2^{12})$ with polynomial basis modulus `0x1053` and $\delta=2048$. In the source's F4 step, $U$ is the selected nonzero endpoint at zero and $T=1/U$. F7 selects the infinity pivot $u$. Write $v=1/u$. The branch flags are the source's $s$ and $h$, and $p$ is its squared zero-endpoint ratio. Let $e$ be the conjunction of $h$ and a zero head at slot 18. Write $H$ for the high field coefficient of head 17. The chart determines the coefficient multiplying the final seed.

| Chart | $\gamma$ |
| --- | ---: |
| $s=0$ | $1$ |
| $s=1$, $h=0$ | $p$ |
| $h=1$ | $\delta$ |

The native leading coefficient is

$$D_{35}=T v(\gamma v+e H).$$

Each leading transfer at infinity is a two-by-two matrix of determinant one. Before the escrow update, the leading coefficient is $\gamma T v^2$. On the odd padded branch the terminal numerator vanishes and its locator is $(v,v,\delta v)$. The scalar taking the terminal highest locator coefficient to the final leading coefficient is consequently $Tv$. Escrow adds $H$ to that terminal coefficient. The formula follows by linearity. At the physical midpoint, the numerator's leading coefficient also satisfies $N_{34}=f_1D_{35}$, where $f_1$ is the infinity input ratio.

The native gate trace checked the formula on 31 regular, 763 even-padded and 742 odd-padded cases. Setting the escrow input to a random value in each of the 742 odd cases gave exact agreement with the full 33-step transfer. Setting it to $\delta v$ forced all 742 leading coefficients to zero. A separate 1,536 constructed $s=1,h=0$ charts exercised the generic zero-endpoint branch. [Field and gate checks](projective_key_receipt.json)

## The two schedules

The reference propagates copies of the two terminal leading coefficients through the native 33-head transfer. It keeps the locator coefficient and X-measures the numerator coefficient. The resulting sign is the classical-mask bilinear phase between the normalized physical $N_{34}$ and the retained scale. Kickmix implements this phase with conditional CZ gates. The return restores the original five seed words and recomputes the locator coefficient to clear the retained word.

The direct construction retains $U$, starts the infinity pass at scale one and carries the selected pivot $u$ through F8. It sets the existing F10 multiplier to $(u+eH)/\gamma$. The two payload ratios entering F10 are invariant under this choice. On a selected odd escrow, the terminal numerator is zero and its locator is a common polynomial factor of the output pair. Changing that factor can change its zeros. The internal coefficient sample contained no naturally selected escrow. The forced-escrow tests check the leading coefficient law. A general proof of identical physical root behavior for the direct construction on selected escrows remains open. The five-word reference uniformly rescales both polynomials, including on those inputs.

The quadratic extractor also carries a field word in $\mathrm{GF}(2^{24})$. On 1,536 native trajectories its complete value was reconstructed from fifteen already-scheduled synthesis-return pivots, with alternating reciprocal orientation. When a degree-two interpolation node divided the locator, evaluating its first derivative recovered the cancelled value. At the last node 1,159 trajectories required cancellation. This gives a potential way to recover inactive workspace during the return. A gate-costed in-place schedule for that reconstruction remains open. [Per-node receipts](projective_key_receipt.json)

## Borrowing bits from reciprocal field words

The 889-qubit donor originally retained the reciprocal pivot through its F10 endpoint. We instead retain the pivot, use its reciprocal for the two F8 products and measure the reciprocal once. While both words are live, we can temporarily measure one or two pivot coordinates and reuse their qubits. For every possible pair of coordinate positions in the organizer's field basis, each missing bit can be restored with ten Toffolis, CNOTs and zero helper qubits. The final conditional Z pays its measurement sign. [Field identities and native circuit](reciprocal_bit.py) · [Complete donor integration](reciprocal_endpoint.py)

For one missing basis vector $e$, let $z=x/e$ and $w=e/x$, with both zero at $x=0$. In the field of order 4,096 choose $A,B$ with $\operatorname{Tr}(A)=\operatorname{Tr}(B)=1$ and $\operatorname{Tr}(B/A^2)=0$. Write $C=A+\sqrt B$ and $L(z)=Az^2+Cz+\sqrt{Bz}$. Since $z^2w=z$, $zw^2=w$ and the trace of $C$ vanishes, the identity

$$
\operatorname{Tr}(wL(z))=\operatorname{Tr}(Az)+\operatorname{Tr}(Bw)
$$

holds at every field input, including zero. The binary linear map $L$ vanishes on $1$, so its product with $w$ needs only the surviving coordinates of $z$. The square of $L(z)$ factors as $A^2 z(z+1)(z^2+z+B/A^2)$. The trace condition gives two additional roots in the field and hence binary rank ten. Gaussian elimination gives the ten gates. A known linear combination of the surviving bits converts $\operatorname{Tr}(Az)$ to the requested coordinate. With two omitted coordinates, the construction chooses the two-dimensional kernel to be their span and solves for a trace functional isolating each missing coordinate.

For joint restoration the two output slices pair the same ten-dimensional feature space $W$ against $y$ and a fixed multiple $\lambda y$. For every one of the 66 coordinate pairs, the generator finds five elements $v_i$ such that the ten vectors $v_i,\lambda v_i$ form a binary basis of $W$. Each pair needs three products by the degree-one polynomial multiplication identity. Transposition gives fifteen Toffolis for both outputs. All three nonzero binary combinations of the output slices have rank ten. A single binary product contributes to two of these three combinations, proving that this pencil needs at least fifteen terms. [Joint synthesis](reciprocal_bit.py)

The field test exhausts 49,152 one-coordinate cases and 540,672 two-coordinate cases. A separate replay covers 270,336 joint field and coordinate-pair inputs. Native measurement replay produced zero value, workspace or phase errors in 16,384 shots per circuit. One recovered coordinate used exactly ten Toffolis. The joint pair used fifteen. In the complete donor the optimized pivot reduced the measured cost from 333,293.543945 to 333,240.187012 Toffolis on 2,048 matched organizer shots, with 889 qubits and zero errors on either side. The binaries were measured before the public 56-gate postpass. The current 900-qubit portfolio component still has the lower priced cost. [Complete and primitive measurements](projective_key_receipt.json)

## Narrowing the monic endpoint

On the native $s=1$ branch the post-F9 value of $q_1$ is zero. The narrow construction borrows this field word for the selected divisor. On the other branch it temporarily multiplies by a clamped nonzero function of the original dirty word and divides by that same value. The return reverses the actions and pays the saved signs. This reduces the complete direct circuit from 916 to 903 qubits. Its 1,536 internal checkpoints all agreed on the full normalized numerator and locator arrays. In a separate stress test with 64 legal syndromes per weight from zero through 23, the narrow and uniform-reference circuits had the same failed inputs. Both passed all tested weight-zero and weight-16 through weight-23 cases. Both failed every weight-one through weight-15 case on value or workspace. These stress-test frequencies were chosen for branch coverage and differ from organizer sampling. [Native schedule](narrow_projective_key.py) · [Per-weight results](projective_key_receipt.json)

The 901-qubit schedule splits the 24-bit escrow zero test into groups of 22 and two, then combines the two flags. Inside one scalar phase it computes eight quadratic intermediates once and streams each required binary linear combination of the two cubic norm bits. The inner GF(64) trace costs 23 Toffolis and nine helpers. The native operation consumed 20 Toffolis and ten helpers. Both were correct on all 4,096 denominator and numerator pairs with four measurement seeds. In the complete decoder these changes saved two qubits and one static Toffoli from the 903-qubit construction. [Arithmetic implementation](compact_quotient.py) · [Full-decoder and primitive receipts](projective_key_receipt.json)

The narrow field division retains only twelve clean helpers. After the outer field norm, the circuit overwrites its six-bit norm register with the norm inverse. The measured old norm is quadratic in the still-live divisor, so conditional Z and CZ gates pay its full sign. Native replay over all divisors and four random target batches used 126.9375 mean Toffolis and twelve helpers, compared with 125.9375 and eighteen for the source operation. Both passed every value, workspace and phase check. Removing the old-norm phase payment caused 8,231 phase errors in 16,384 shots. [Division circuit](compact_quotient.py) · [Organizer-runtime reproduction](check_projective_primitives.py)
## Reproduction

Build the public 889-qubit generator first using its organizer runtime. Pass the resulting directory containing `full.kmb`, `src` and `code` as the first argument. The builder verifies the raw parent's SHA-256 and writes each requested variant to its own output directory. The original three scalar phase shortcuts use absolute physical wire IDs. The monic builds pay those signs using the original source operations. The reciprocal bit-loan build preserves the native handoffs.

```sh
python projective_key.py /path/to/completed/build /path/to/organizer /tmp/key-reference --mode reference
python projective_key.py /path/to/completed/build /path/to/organizer /tmp/key-direct --mode direct
python projective_key.py /path/to/completed/build /path/to/organizer /tmp/key-narrow --mode narrow
python projective_key.py /path/to/completed/build /path/to/organizer /tmp/key-reciprocal --mode reciprocal
python projective_key.py /path/to/completed/build /path/to/organizer /tmp/key-narrow-mixed --mode narrow901 --mixed-places 2
python reciprocal_bit.py
python check_projective_primitives.py /path/to/completed/build /path/to/organizer /tmp/projective-primitives.json
```
