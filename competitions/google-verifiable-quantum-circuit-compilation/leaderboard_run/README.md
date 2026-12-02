# Quantum compilation leaderboard run

The 2 December 2026 13:21 UTC Kaggle archive lists 4,071 teams. Entangled Team leads at **35.16799**, up from 35.08412 in the 09:18 snapshot. Goodpjw2008's public **33.40544** is rank 141. The leaderboard publishes only the combined score. [Leaderboard](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/leaderboard) · [13:21 snapshot and updated targets](evidence/frontier_1321.json) · [09:18 snapshot and component receipts](evidence/frontier.json)

## Portfolio and price targets

The latest assembled ZIP scores **33.4055093684** on the local organizer metric. The leading public score was **35.16799** on the 15:23 UTC check. The Loose Goose's version-4 chemistry release changed three ANGLE loaders and the factorization. All 16 chemistry files were matched to the producer's pinned hashes before applying the exact Clifford rewrite. The updated chemistry costs **249,034,678.17**, with 116,990 fewer CNOTs than its public source across the 15 loaders. The seven-anchor DQI and cleaned inverse are byte-identical to the previous portfolio. The submission ZIP SHA-256 is `020870dbd75a45e20855a8beff67c0bb763f59d946c2756c9f960cabe7c80244`. [Version-4 source](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi) · [Pinned producer notebook](https://www.kaggle.com/code/konradbhopenottaken/qcc-best-per-task-merge-lb-33-31051) · [Organizer costs and member hashes](evidence/priced_portfolio_v2.json)

The two-place DQI quotient chart saves 252 unconditional Toffolis in the native post-deflation block. The complete 901-qubit normalized-key build saves 540 static Toffolis over the same key with the original final converter. The 900-qubit component still has the lower portfolio cost. [Root identity, Lean proof and native results](DQI_QUOTIENT.md)

The public parent is Kaggle version 50 of Goodpjw2008's notebook. Its circuit-generation narrative is marked version 47. All 18 circuit/factorization members are pinned by the producer's receipt. The organizer sample, an older public v16 entry and this public parent were evaluated with full shot budgets and the same local component salt. The original builder is Syed Asad Ali. The measured public circuits incorporate subsequent work by Maoxin123, Elias T.-H. Shieh, Konradbhopenottaken, Goodpjw2008 and other credited contributors. [Producer notebook](https://www.kaggle.com/code/goodpjw2008/qcc-shorter-chemistry-loaders-lb-33-40544) · [Source and license history](../structure_transport/NOTICE.md)

| Component | Organizer sample | Public parent | Single-component cost needed to tie |
| --- | ---: | ---: | ---: |
| Inverse square root | 2,076,774 | 60,145.78 | 51,548.54 |
| DQI | 24,439,467,022,283 | 305,021,413,222 | 261,421,611,217 |
| Chemistry | 3,355,599,588 | 249,035,835.82 | 213,438,619.81 |

The parent scored **33.40550** on this component-level replay, with zero sampled DQI failures. Let $C_i$ be its component costs and $C_i'$ those of a candidate. At those reference costs the threshold is $\prod_i C_i'/C_i\le(33.40549668/35.16799)^3=0.85705986$. Equal reductions need **5.0116% per leg**. At 900 DQI qubits and the same zero-failure penalty, the mean Toffoli target is **270,925** against 316,110. At fixed chemistry normalization and width, one would need to remove **937 ANGLE Toffolis per forward pass**. These are design thresholds conditional on the other legs and measured error rate. [Full component measurements](evidence/frontier.json)

An independent end-to-end run used the organizer's metric notebook, its Linux Kickmix binary, and the same predeclared full-length salt for the organizer sample and both ZIPs. The public parent scored **33.272527** and the published branch components plus the identical public DQI scored **33.272522**. DQI cost was 308,693,003,708 on this draw. The organizer also accepted all four individual source/candidate comparisons. Both chemistry instances have 13,108 charged Toffolis, 405 qubits, and $\lambda_{\rm eff}=46.91053542$. The cleaned inverse and its parent both have 36 qubits, an exact expected 1,433.75 Toffolis, 4.5 T gates and 33 other rotations. The 117,341-CNOT reduction is a simulator improvement. [Public ZIP replay](evidence/public_portfolio.json) · [Combined ZIP replay](evidence/combined_portfolio.json) · [Published component comparisons](evidence/published_components.json) · [Kaggle metric](https://www.kaggle.com/code/metric/google-quantum-ai-metric)

### First portfolio with lower measured component costs

The seventh-anchor DQI circuit and the fixed-geometry chemistry refit, combined with the cleaned 36-qubit inverse, scored **33.4054576121** in a full local run of the organizer's metric. The complete ZIP has SHA-256 `e0d82e6cdcc80a3af1dd01b1feafe92eeb69968d604dac2ed923acb326734298`. The submission slot is reserved for a candidate at the current leading score. [Full portfolio replay](evidence/priced_portfolio_v1.json)

On 102,400 identical DQI shots, both the public decoder and the new decoder had zero value and phase errors. The new decoder skipped 6,368 additional eleven-gate cells, saving **70,048 executed Toffoli-like gates in aggregate**, or **0.6840625 per shot**, at 900 qubits. The fixed-geometry chemistry change reduced its deterministic cost by **0.13037** at 405 qubits. Changing a circuit also changes the organizer's random seed, even when the salt stays fixed. The paired comparisons isolate the circuit savings. [DQI builder and comparison](../dqi_research/README.md) · [Chemistry builder and comparison](../chemistry_research/README.md)

Rebuild the chemistry directory with `chemistry_research/materialize.py` and the DQI circuit with `dqi_research/build_selector.py`, using the inputs named in each component guide. Pass both outputs and the cleaned inverse to `leaderboard_run/assemble_portfolio.py`. Include the upstream DQI `NOTICE`, the published `structure_transport/NOTICE.md` and `LICENSE`, and the [portfolio changes](CHANGES.md). The organizer scores the extracted circuit and parameter files. The receipt also identifies the particular ZIP evaluated.

## Program of experiments

| Track | Protected observation | Experiment and decision |
| --- | --- | --- |
| DQI | Signed character of the decoded error for every supplied classical mask, restored syndrome and clean scratch | Translate the error-recovery step into the final character pairing. Preserve mask duality when changing field coordinates. Bind any replacement to a repeated kernel in the current 900-qubit decoder and measure $R(\epsilon_+) Q^2 T$ on the complete circuit. |
| Inverse square root | Encoded phase on every $1\le x\le3{,}133{,}452$, with restored input, clean scratch and record-independent phase | Probe arithmetic stages and shared phase repairs. Fit phases after changing the available intermediate functions. Run both the all-input/all-record certificate and the organizer's charged rotation-synthesis check on the same bytes. |
| FeMoCo chemistry | One- and two-body Hamiltonians, positive SOS gap and the complete block-encoding cost | Fit lower-rank copy ensembles against the actual integral tensor and construct address-aware Givens encodings. Price every preparation, the forward and reverse ANGLE circuits, the precision and the qubits together. |

The repository's observation principle applies at a specific interface. An inverse arithmetic bit can be discarded when every remaining phase observation and cleanup obligation is preserved. An orbital-vector sign can be changed because the chemistry calculation consumes $u u^\mathsf{T}$. DQI's linear mask is an observation on an error register with dual coordinates. The existing Lean declarations supply the abstraction. The quantum interface and artifact checks have separate proof obligations. [Formal core and dependencies](../../../docs/CONTRACTS.md) · [Quantum bridge](../contextual_compilation/math_bridge/CORE_AUDIT.md) · [Organizer paper](https://arxiv.org/abs/2610.23832)

The editable 889-qubit decoder exposes a 136,950-gate conversion, scan and return. A rebuild identifies the actual numerator and locator at this boundary. On the 900-qubit circuit, one fixed transcript gives 1,536 physically reachable states of affine dimension 900 at its widest cut. The two native arithmetic windows have 13 irreducible degree-24 binary factors per update. These results direct the search toward changing the arithmetic or its schedule. [Editable decoder and native width witness](../dqi_research/EDITABLE_DECODER.md) · [Native arithmetic windows](../dqi_research/NATIVE_PENCILS.md)

The reduced-precision FeMoCo family and a separate compact seven-bit table both pass the organizer's full physics and circuit checks. The compact table makes one entire two-body angle bit separable into a bank function XOR a column function. Its current full circuit costs **295,652,707.53**, above the retained chemistry entry. [Geometry, costs and reproduction](../chemistry_research/SIX_BIT.md) · [Compact native receipt](../chemistry_research/parity_plane_official.json)

### A lower bound for every passing chemistry factorization

The public chemistry normalization **46.91053542** is within **0.266%** of a universal lower bound for FeMoCo. Holding 405 qubits and 13,108 Toffolis fixed, even the limiting normalization would move the zero-failure portfolio only to **33.43507**. Substantial gains from chemistry must change the preparation or ANGLE resource counts. [Lean theorem](NormalizationFloor.lean) · [Organizer constants and rational certificate](evidence/normalization_floor.json)

Write $g=E_{\mathrm{gap}}$, $e_j$ for the one-body eigenvalues, $W_i$ for the native identity offsets, and $w_{bi}$ for the factor weights. The mode index $i$ combines $\rho$ and $c$. Let $a_i=|W_i+\sum_b w_{bi}|+\sum_b|w_{bi}|$. The triangle inequality gives $a_i\ge |W_i|$. Subtracting the organizer’s exact SOS gap expression from twice its LCU normalization gives

$$
2\Lambda-g=(E_{\rm core}-\eta\beta_1-E_{\rm upper})
   +\sum_j (|e_j|+e_j)+\tfrac12\sum_i(a_i^2-W_i^2).
$$

Both sums are nonnegative for every factor rank, angle table and weight choice. The host fixes $E_{\rm core}-\eta\beta_1-E_{\rm upper}=559.1324731485\ldots$ and requires $g>3.914898$. Thus $\lambda_{\rm eff}=\sqrt{g(2\Lambda-g)}$ exceeds a threshold of **46.786179592526…**. The kernel proof covers the real scoring equations. The Python binding extracts the host constants as exact binary rationals and brackets their square root between consecutive trillionths. [Kernel declaration and axioms](evidence/normalization_lean.txt) · [Data binding](bind_normalization_floor.py)

To replay, run `lake env lean /absolute/path/to/leaderboard_run/NormalizationFloor.lean` from the repository’s pinned `formal/` workspace. In the host environment run `python leaderboard_run/bind_normalization_floor.py "$PUBLIC/dfthcsos/submission.npz" --output "$RUN/normalization-floor.json"`.

### Planting charged address products in angle words

For a discrete rotation word $w$ of period $P$, choose a Boolean readout $b$ with $b(w+P/2)=1-b(w)$. At each split, independently prescribe its value as any function of the address. One can satisfy all these prescriptions simultaneously while preserving the final vector up to a row sign.

To see this, assign sign bits $p,l,r$ to the amplitude before the split and to its two continuations. The transformed rotation word is
```text
w' = (-1)^(l XOR r) w + (P/2)(p XOR l)   mod P.
```
Its cosine and sine transport the specified signs on the left and right continuations. For this transformation the new readout equals $b(w)\oplus p\oplus s$, where $s=l$ if $b(-w)=b(w)$ and $s=r$ otherwise. Each prescribed bit therefore gives one equation along one child of the split. Starting with equal signs on all leaves, back substitution fixes every internal sign. Flipping every sign together sets the root input sign to positive. This argument includes the discrete angles with zero sine or cosine. [Integer construction](projective_words.py)

On the actual seven-bit chemistry family, $b(w)=w_6\oplus w_5$ exposed **35 independent-within-loader charged address products** in the words on both sides of seven loader transitions. All **91,425** readouts matched their prescriptions. **43,093** words changed; **579** vectors changed overall sign. The maximum signed-vector discrepancy was $7.8\times10^{-16}$ in floating-point decoding, and the organizer's effective normalization was identical. A newly generated family of 15 organizer-style unary QROM circuits passed all **78,016** verifier shots. It costs **18,255 ANGLE Toffolis per pass**, against **3,304** for the public compiler. This is an end-to-end control for the representation. The next compiler must exploit the planted products in both directions while bringing down that cost. [Source-bound products and Hamiltonian checks](evidence/projective_control_build.json) · [Official chemistry control](evidence/projective_control_host.json)

## Qubit cost of a reciprocal-series block

A 17-word quantum register can be multiplied in place by a series $1+u_1 T+\cdots+u_{16}T^{16}$ modulo $T^{17}$ over the organizer's field. Both operands can be in superposition. The emitted Kickmix uses **2,268 CCX**, 396,404 CNOT and exactly the **396 operand qubits**, with no measurements. The inverse has the same counts. On 40,077 inputs per direction the organizer simulator agreed with independent carryless arithmetic and restored the input and phase on reversal. This prices one part of the candidate decoder's quotient Frobenius. The public continued-fraction source already uses this recursive interpolation method in its Hankel kernel. This implementation is an independent, full-field check and an integration reference. [Native receipt](evidence/unit_series.json) · [Generator](unit_series.py) · [Upstream triangular kernel](https://github.com/Acceleratorer/quantum-circuit-compilation-clean/blob/7b6b08bfeeb708cfb3e30a913ddb6d8186a5fd44/src/dqi/pro_q2_897/exp/convert/kernels.py)

To see the connection, write a monic locator as $B(X)=E(X^2)+X O(X^2)$, with $\deg B=35$ and $O$ monic of degree 17. For $z(X)=\sum z_iX^i$, put $S(T)=\sum z_i^2T^i$ and $D(T)=E(T)^2+T O(T)^2$. If $Q=\operatorname{quot}(S O,D)$ and $G=\operatorname{quot}(QE,O)$, then
$$
z(X)^2\bmod B(X)=f_e(X^2)+X f_o(X^2),\qquad
f_o=QE\bmod O,\qquad f_e=S+T OQ+E G.
$$
Indeed $S O+QD$ has degree at most 34. Substituting $Q E=O G+f_o$ gives $S O+Q D=O f_e+E f_o$. Since $\deg f_o<17$, the monic leading term of $O$ forces $\deg f_e\le17$. Multiplying $f_e(X^2)+X f_o(X^2)$ out also gives $z(X)^2+B(X)(G(X^2)+XQ(X^2))$. These are polynomial identities, including when $B$ has repeated roots. Invertibility of the full Frobenius requires a squarefree locator. Reading high coefficients in reverse order, the 17 high words of $S$ map to $Q$ by two unit-series multipliers, one run backwards. The remaining maps still have their own resource cost. [Decoder and measured scope](../dqi_research/RESIDUE_OBSERVER.md)

For a split of a length-$n$ bank into $a+b=n$, transform the high block first. Add the middle $b$ coefficients contributed by the original low block, then transform the low block. This cross update transposes ordinary interpolation of a product of lengths $a$ and $b$. It uses $n-1$ field products. Recursing on near-equal halves gives 54 field products at length 17. Each uses seven evaluations over the eight-element subfield and six binary products per evaluation. All linear forms are exposed by CNOTs on existing operands. Generating the two circuits and replaying them uses the following commands in the organizer environment.

```sh
python leaderboard_run/unit_series.py --length 17 --kmx "$RUN/unit-forward.kmx"
python leaderboard_run/unit_series.py --length 17 --inverse --kmx "$RUN/unit-inverse.kmx"
python leaderboard_run/check_unit_series.py "$RUN/unit-forward.kmx" "$RUN/unit-inverse.kmx"
```

The measured version uses five temporary words where the containing circuit has space. An $m$-word leaf interpolates the product of the nonconstant unit tail and the $m-1$ low data words in $2m-3$ field products. It copies only the original interior words with indices 2 through $m-2$. Every Lagrange term except the zero-node term has zero constant coefficient, so the first data update can wait until the end. When a copied word is erased by an X-basis measurement, its value is recoverable from its current output and bilinear products of the coefficients and still-live lower words, including the pending zero-node contribution. Erasing copies in descending index order therefore repairs every possible sign with conditionally applied Z and CZ gates. Dynamic programming chooses where to use this interpolation and where to split a larger block.

| Truncation length | Forward without helpers | Forward with 60 temporary qubits | Savings | Native trajectories in each direction |
| ---: | ---: | ---: | ---: | ---: |
| 17 words | 2,268 CCX | 2,058 CCX | 210 (9.26%) | 40,077 |
| 34 words | 5,922 CCX | 5,334 CCX | 588 (9.93%) | 162,885 |

Both measured forward blocks passed all tested values, input phases and workspace checks. Each was reversed with the helper-free inverse. The 34-word block is the size of the public short-Hankel operation. A matching boundary and enough clean wires in the current 900-qubit circuit are needed for a complete submission to earn these savings. Use `--clean-words 5` when generating the forward file; set `--length 34` on both generators and the checker for the second row. [17-word replay](evidence/unit_series_17_measured.json) · [34-word replay](evidence/unit_series_34_measured.json)

The native forward files also have an algebraic certificate for every binary input and every measurement record. It propagates the independent unit bits, data bits and their bilinear monomials through the emitted instructions, compares each output to carryless convolution, and verifies an identically zero sign residual after every measurement. The 34-word proof covers 804 independent input bits and 228 measurement outcomes. Removing one conditional Z or one CCX from a five-word control circuit makes the certificate fail. [Checker](certify_unit_series.py) · [17-word certificate](evidence/unit_series_17_exact.json) · [34-word certificate](evidence/unit_series_34_exact.json)

```sh
python leaderboard_run/certify_unit_series.py "$RUN/unit-forward.kmx" --length 17
```

Interpolating more than one coefficient at zero reduces the 17-word forward cost further to **1,806 CCX** and the 34-word cost to **4,998 CCX**, both with 60 temporary qubits. An order-$h$ zero jet makes every simple-point cardinal polynomial divisible by $T^h$. The first $h+1$ data words therefore retain their original values during those evaluations. A fixed linear change on the high output words lifts a recursively evaluated low jet back into the complete result. Measured copies are repaired before the recursive call, which reuses the same workspace. At length 34 this reduces the charged count by 15.60% from the helper-free computation and increases the native instruction count to 2,929,430. The complete zero-sign polynomial check and organizer simulator both passed. Use `--hermite --clean-words 5` on the forward generator. [Full field certificates and native gate counts](evidence/unit_series_hermite.json)

## What normalization does to the inverse phase

On the $2^{20}$ odd inputs $x=2u+1$ with $0\le u<2^{20}$, **1,048,319** different nonconstant Walsh characters are necessary after allowing arbitrary eighth-turn corrections. A circuit whose finer rotations all read affine input parities needs at least that many such rotations on this cube. The public circuit obtains its 33 fine rotations from nonlinear arithmetic. On the contiguous interval $2^{20}\le x<2^{21}$, the same necessary-character test detects **385**. Fixing six more high bits and taking the first resulting interval reduces that count to **30**. This explains the large change in the arithmetic task when the exponent and segment become explicit. These counts bound affine-phase representations. [Organizer-bound certificate](evidence/phase_spectrum.json) · [Exact integer computation](phase_spectrum.py)

Let $s(u)\in\{-1,1\}$ be a Walsh character and let $f(u)$ be the official target in turns. If a model $g$ passes the pointwise tolerance $\tau$, then
$$
 \operatorname{dist}\!\left(\sum_u s(u)f(u),\tfrac18\mathbb Z\right)
 \le \sum_u\tau(u)+2^{-64}2^{20}
$$
whenever $\sum_u s(u)g(u)\in\tfrac18\mathbb Z$. The extra unit per input covers phase readout rounding. A fine rotation controlled by an affine parity contributes zero to every nonconstant Walsh sum except its own mask. Translation by a vector that flips the test character and preserves the control pairs canceling terms. Every pointwise eighth-turn term contributes an eighth-turn multiple to every signed sum, regardless of which nonlinear Boolean feature it reads. The calculation takes the full signed transform of the host's integer targets modulo $2^{64}$. It measures the exact distance to multiples of $2^{61}$ in those units. With only full-turn winding allowed, every one of the 1,048,575 nonconstant masks on the odd cube crosses the bound. The two general implications about signed sums compiled in Lean. [Kernel-checked lemmas](PhaseSpectrum.lean) · [Axioms](evidence/phase_spectrum_lean.txt)

```sh
python leaderboard_run/phase_spectrum.py --data "$DATA"
```

### Two-bit mantissa rounding on the actual inverse circuit

Set $n=4^k x$ with $2^{20}\le n<2^{22}$. The two low bits of $n$ can be nonzero only at $k=0$. A 38-qubit circuit saves those bits, rounds $n$ down to a multiple of four and executes the public arithmetic at the rounded input. Nine of the original CCX gates then reduce to affine updates. A 78-interval dyadic table supplies a local slope $K$ and subtracts $(n\bmod4)K2^{-40}$ turns. Each recorded slope is the midpoint of the common integer correction interval over the inputs in that prefix. The saved bits and table are reversibly cleared.

The exact verifier accepted all 3,133,452 inputs and every assignment to 1,853 padded measurement outcomes. A separate run of the organizer verifier accepted 200,540,928 trajectories on the same binary. The circuit uses 51 fine rotations and averages 1,708.7505 Toffolis at 38 qubits. Its component cost is **79,131.08** against **60,145.78** for the 36-qubit parent. The lookup and its 18 extra rotations outweigh the nine eliminated gates. [Bound builder](rounded_inverse.py) · [Dyadic slopes and original gate bindings](evidence/rounded_inverse_recipe.json) · [Full-domain and host receipts](evidence/rounded_inverse_verification.json)

A different arithmetic target uses $d=8\lfloor\sqrt n/8\rfloor+4$ and the rational function $R=(n+3d^2)/(d(3n+d^2))$. With $s=\sqrt n/d$, the relative error is exactly $(s-1)^3/(3s^2+1)$. Its derivative is $3(s-1)^2(s+1)^2/(3s^2+1)^2$, so checking the two endpoints of each root bin covers the entire bin. The stride-eight target uses at most **24.8541%** of the relative tolerance over the normalized domain. At stride sixteen the first bin already exceeds it. The resource cost of realizing this rational phase remains open. [Endpoint measurements](evidence/rounded_inverse_verification.json)

```sh
python leaderboard_run/rounded_inverse.py structure_transport/outputs/invsqrt_dead_guard_cleanup.kmb "$RUN/rounded-inverse.kmb"
python contextual_compilation/certify_invsqrt.py "$RUN/rounded-inverse.kmb" --output "$RUN/round-exact.json"
```

## Reproduce

Run from the event directory in a Linux environment compatible with the downloaded organizer binary, with Python, pandas, NumPy and SciPy. Set `DATA` to the downloaded host directory, `PUBLIC` to the extracted public portfolio and `RUN` to an existing working directory. Keep the organizer files and large generated submissions in the ignored data/run directories.

```sh
export PYTHONPATH="$DATA/kickmix:$DATA/verifiers"
python structure_transport/verify_package.py
python structure_transport/run_official.py --host-data "$DATA" --workers 8 \
    --output "$RUN/published-components.json"
python leaderboard_run/test_projective_encoding.py "$PUBLIC/dfthcsos" \
    --output "$RUN/encoding.json" --build-control "$RUN/projective-control"
python "$DATA/verifiers/dfthcsos/verify.py" "$RUN/projective-control"
python leaderboard_run/assemble_portfolio.py \
    --inverse structure_transport/outputs/invsqrt_dead_guard_cleanup.kmb \
    --dqi "$PUBLIC/dqi.kmb" --chemistry structure_transport/outputs/chemistry_candidate.zip \
    --notice "$RUN/license/NOTICE" --notice structure_transport/NOTICE.md \
    --notice structure_transport/LICENSE --output "$RUN/portfolio.zip"
python leaderboard_run/replay_portfolio.py "$RUN/portfolio.zip" \
    --data "$DATA" --metric "$RUN/host-metric/google-quantum-ai-metric.ipynb"
```

The assembler carries the original credits, license and changes in the archive. The DQI dataset supplies the upstream `NOTICE`. The replayer executes the downloaded organizer metric notebook as Python and records the hashes of the input files. The two locally recorded geometric means above follow different, explicitly named salt settings. [DQI source and NOTICE](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi)
