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

The original and reference made their single full-run error on the same input, shot 19,553 at seed 681516. Each passed the organizer's confidence criterion. The direct F10 row uses a shorter evaluation. The public leaderboard uses the complete portfolio, its own sample and the competition scoring rule. These circuit variants provide a verified interface for a replacement observer. Their measured width and Toffoli costs exceed those of the current portfolio's DQI component. [Organizer results and error indices](projective_key_receipt.json)

## Recovering the terminal scale

The field is $F=\mathrm{GF}(2^{12})$ with polynomial basis modulus `0x1053` and $\delta=2048$. In the source's F4 step, $U$ is the selected nonzero endpoint at zero and $T=1/U$. F7 selects the infinity pivot $u$. Write $v=1/u$. The branch flags are the source's $s$ and $h$, and $p$ is its squared zero-endpoint ratio. Let $e$ be the conjunction of $h$ and a zero head at slot 18. Write $H$ for the high field coefficient of head 17. The coefficient multiplying the final seed changes with the chart:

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

## Reproduction

Build the public 889-qubit generator first using its organizer runtime. Pass the resulting directory containing `full.kmb`, `src` and `code` as the first argument. The builder verifies the raw parent's SHA-256 and writes each requested variant to its own output directory. The original three scalar phase shortcuts use absolute physical wire IDs. The modified builds pay those signs using the original source operations.

```sh
python projective_key.py /path/to/completed/build /path/to/organizer /tmp/key-reference --mode reference
python projective_key.py /path/to/completed/build /path/to/organizer /tmp/key-direct --mode direct
```
