# Native interfaces for the DQI decoder

The editable 889-qubit source exposes a 35-word numerator and a 36-word locator. Its forward conversion, root scan and return jointly account for 136,950 static Toffoli-like gates before the source kit's 56-gate final cleanup. An alternative observer can replace this interval if it supplies the physical mask phase, restores both field polynomials and preserves the surrounding measurement history. The 900-qubit public candidate has a separate, verified affine width obstruction. [Native and algebraic receipts](decoder_interface_verification.json)

## Editable 889-qubit boundary

The complete published build reproduced the final KMB with SHA-256 `3c03fa53dd86be8e2ea3caa5d37597d371bc49426605a57a6ae8d31adc3c2ef3`. The driver installs the packed conversion through `held_stage_hook.install` and `fusion_hook.install` in the generator kit. The active arithmetic is defined in `runs/20261118T033800Z-dqi-block-source/emit_finish_member.py` and `emit_fusion.py`. Rebuilding with transparent call markers and stripping them from the canonical instruction stream reproduces the unmarked stream's SHA-256. Both native exports are streamed. [Published source kit](https://www.kaggle.com/datasets/mliston/vqcc-milestone-generators-32-30740) · [Reproduction program](audit_packed_decoder.py)

| Native region before the final cleanup | Unconditional CCX/CCZ | Guarded CCX/CCZ |
| --- | ---: | ---: |
| Key extraction, end node and synthesis | 90,347 | 0 |
| Packed forward conversion | 43,632 | 0 |
| Root scan | 0 | 44,286 |
| Packed return conversion | 46,314 | 2,718 |
| Key restoration | 101,633 | 3,970 |

The scan visits 4,026 positions with eleven priced operations per enabled position. Both packed calls begin with 865 live qubits. The two field polynomials occupy 852 of them, leaving 24 free qubits at width 889. Within the two conversions the recursive `fwalk` costs 75,900 unconditional and 2,475 guarded operations. Its `xform` calls alone cost 33,600 unconditional operations, exactly 800 rank-42 field products. The ledger records inclusive and exclusive counts to avoid adding nested regions twice. The final public postpass removes 52 duplicated product calculations and four further Toffoli gates. [Build and region counts](decoder_interface_verification.json)

Let $D$ and $N$ denote the locator and numerator at the source boundary. The packed conversion writes a polynomial $K$ into the 35 words occupied by $N$. For the source's public polynomial $P$, a product of eight irreducible quadratics, its independent finite-field reference satisfies

$$
D'(X)K(X)\equiv P(X)^2 N(X)\pmod{D(X)}.
$$

Thus at a simple physical root $\beta$, the scan reads $K(\beta)=P(\beta)^2N(\beta)/D'(\beta)$. The known factor $P(\beta)^2$ can be transported into the classical mask when designing a new chart. The classical model's separate Bézout map takes a different input coordinate. Applying that map directly to the packed $K$ would change the returned numerator.

On the source's rational chart,
$N/D=\sum_\beta e_\beta\beta U(\beta)/(X-\beta)$.
Here $U$ is the public interpolation-node polynomial in `src/dqi_v8/v8_model.py`. When $D$ has degree 35 and leading coefficient $d$, set $\bar D=D/d$ and $\bar N=N/d$. The requested field contraction is $[X^{34}](M\bar N\bmod \bar D)$ for the classical mask polynomial $M$ in these coordinates. Its binary trace gives the requested sign. Six candidates at every integer weight from 0 to 35 gave 108 accepted source-model charts across weights 18 through 35. All 2,862 physical residues agreed after projective rescaling. The 108 lower-weight cases exited through the model's explicit extraction or return conditions. These equal-weight samples do not estimate the organizer's failure probability. [Projective chart check](check_projective_chart.py) · [Residue derivation](RESIDUE_OBSERVER.md)

A direct bucket construction computes the root predicate, routes two 12-bit field words under it, and tries to share the division within each bucket. This schedule spends 35 Toffoli-like gates for each enabled site before the bucket divisions. Running that schedule at all 4,026 sites would cost 140,910 gates. Taking the quotient of the two bucket sums failed on every one of the 108 tested charts. The 64-bucket test observed 510 colliding additional roots. The measured source costs leave a substantially smaller budget for a complete replacement.

## Width of the public 900-qubit circuit

At canonical KMX line 83,134,287, 1,536 valid organizer-sampled syndrome inputs give quantum value vectors of affine dimension 900. All runs used an identical classical mask and the same zero outcome for every enabled HMR. The corrected witness assigns each syndrome bit to its physical qubit from the named registers S0 through S69. All 840 IDs differ from their logical positions. An earlier positional assignment gave a different output hash. The corrected replay retains full affine rank. Native Kickmix replayed 816,706 effective value operations in this transcript. An affine reconstruction from 899 binary coordinates has image of dimension at most 899 and cannot reproduce all these states. This statement concerns that cut and an exact affine encoding. A different circuit schedule or nonlinear encoding can have a different width. [Public circuit](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi) · [Native witness program](check_native_width.py)

The check also examines the product of every pair of distinct physical wire values. All 404,550 products lie outside the affine span of the 900 wire values and the constant. A single Toffoli with two untransformed physical controls therefore cannot introduce an affine dependence that permits dropping a wire at this cut. The check uses exact binary elimination for any pair surviving the parity tests. [Input and output hashes](decoder_interface_verification.json)

## Reproduction

Use the organizer's Kickmix runtime and make its `verifiers` directory importable. The first command takes an already completed full build of the pinned source kit. The second reads the kit's word model. The third takes the canonical KMX text export of the public 900-qubit file.

```sh
python audit_packed_decoder.py /path/to/build /path/to/official --output packed.json
python check_projective_chart.py /path/to/build/fixed_input --output chart.json
python check_native_width.py /path/to/public-dqi.kmx --output width.json
```
