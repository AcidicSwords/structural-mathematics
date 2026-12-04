# A pre-division numerator in the public 900-qubit decoder

At canonical KMX line 93,045,000 the decoder carries a monic degree-35 locator \(D\) and a degree-at-most-34 numerator \(N\) on two disjoint 420-wire banks. At line 99,790,899 a second bank holds the polynomial \(V\) used in the phase scan. Across 4,608 sampled native trajectories these polynomials satisfy

\[
D_{\rm early}=D_{\rm scan},\qquad
D'(X)V(X)\equiv P_{30}(X)N(X)\pmod{D(X)}.
\]

The early binary-to-field map was fitted on 960 full-weight inputs. The remaining 576 full-weight inputs, 1,536 independent organizer-distribution inputs, and 1,536 separate sparse inputs all passed both polynomial checks. The maps use the organizer's GF(4096) basis and increasing polynomial degree. [Early map](native_numerator_binding.npz) · [Late evaluator map](native_evaluator_binding.npz) · [Locator map](native_locator_binding.npz) · [Verification](native_numerator_verification.json)

## The charged operations between the two interfaces

| Canonical KMX interval | CCX | CCZ | Conditional CCX/CCZ |
| --- | ---: | ---: | ---: |
| 93,045,001 through 99,790,899, including the amplitude conversion | 40,359 | 2 | 10 / 2 |
| 99,790,900 through the end of the last cell at 104,769,441 | 40,260 | 4,026 | 40,260 / 4,026 |
| Total static instructions of these two types | 80,619 | 4,028 | 40,270 / 4,028 |

The first interval also contains 4,046 HMR operations. These counts cover the native forward conversion and the scan. A replacement must account for its own charge, workspace, sign, and restoration, including the native return. No new complete lower-cost circuit has been benchmarked from this interface.

On the full-weight sample, the other sixty native wires all held zero at the early cut. On both mixed-weight samples one of those sixty, q438, was live. The exported \(D,N\) maps use none of the sixty. These observed constants are measurements on the supplied witnesses.

## What the evaluator measures

Each enabled root cell transforms twelve underlying bits into the one wire feeding its terminal CCZ. The initial cell uses 55 conditional CNOTs. The other 4,025 use 44 CNOT equivalents each. The final cell serializes eleven conditional swaps directly. The export records every native line, the two local wire indexes, the classical control ID and the execution guard for each cell.

The unmasked 12-bit local coordinates change with the site. Their 4,026 subspaces form a generalized Reed–Solomon evaluation code of dimension 35. A systematic interpolation frame on the first 35 sites and a degree-12 field cross-ratio recover the per-site basis changes. The verifier checks all 3,623,400 native source-direction entries, all 4,026 affine constants and the disjoint physical supports of \(V\) and \(D\). [Source reconstruction](native_evaluator.py) · [Field-frame receipt](native_evaluator_verification.json)

At an actual occupied location \(\beta\), experiments give \(V(\beta)=W(\beta)e_\beta\). Here \(W(X)=X^3H(X)^2\), with \(\deg H=48\), and \(W\) vanishes only at field element zero. A fit on 160 sites matched all 46,686 scanned occupied events from the organizer sample. A fresh set of 1,536 weight-35 inputs covered every one of the 4,095 nonzero positions at least thirteen times, including the 69 unscanned positions. All 53,760 root and amplitude values agreed. [Physical calibration and coefficients of H](native_evaluator_physical_verification.json) · [Physical checker](check_native_evaluator.py)

For a given cell, native_evaluator.effective_mask evaluates the local source CNOTs with their actual gate-time enable bits and converts the resulting binary functional into its physical trace multiplier \(\mu_\beta\). The cell sign at a root is \((-1)^{\operatorname{Tr}(\mu_\beta V(\beta))}\). On 1,536 shots under one deterministic classical mask and zero HMR outcomes, the calculated field characters matched all 6,171,648 enabled phase-wire values and all 6,183,936 emitted leaf signs, including 23,293 negative signs. [Mask replay](check_native_masks.py) · [Mask receipt](native_mask_verification.json)

## Recovering the earlier numerator

Pulling both output banks through the native value operations to line 97,695,214 gives an exact bilinear part on 427 left and 411 right physical wires. Seven left directions disappear upon passage to the 420 binary coefficients of \(D\). Testing the other eleven binary basis directions of every field coefficient against scalar multiplication checks 5,538,225 matrix entries exactly. If \(T_k\) denotes the bilinear operation on the locator monomial \(X^k\), the defect \(T_{k+1}-XT_k\) vanishes for each even \(k\). For each odd \(k\), its image is the same two-dimensional space \(P_{30}\operatorname{span}(1,X)\). This determines the monic public modulus \(P_{30}\). Its coefficients are listed in the receipt. [Modulus derivation](derive_native_modulus.py) · [Source-level certificate](native_modulus_verification.json)

Factorization of the public weight gives \(W/P_{30}=X C_{34}^2\), where \(C_{34}\) is fixed and has degree 34. On the 1,536 full-weight and 1,536 organizer-distribution inputs, the earlier bank independently matches

\[
N(X)=\sum_{\beta\ {\rm occupied}}
     e_\beta\,\beta C_{34}(\beta)^2\,\frac{D(X)}{X+\beta}.
\]

The full-weight samples have 35 distinct supplied roots, which determine \(D\) directly. The mixed sample includes 23 through 35 errors. On the separate sparse challenge there are 64 shots of each weight from zero through 23. The measured polynomial congruence held even where the original native locator missed a true position or the original decoder failed to restore its input. The sparse check establishes a relation between the two native stages. It does not establish physical decoding correctness across those weights. [Numerator construction and checks](native_numerator.py)

At a simple nonzero native root, this relation gives \(V(\beta)=P_{30}(\beta)N(\beta)/D'(\beta)\). This is a physically bound interface for a receiver that computes the phase directly from \(D,N\). A coefficient or quotient-algebra replacement must also implement the original classical mask action and account for padding and any repeated roots within its claimed domain.

## Width of the masked root scan

For the fixed native classical mask and zero HMR tape used by the [phase-wire replay](native_mask_verification.json), the phase and the value action have different information requirements. Across canonical lines 99,790,900 through 104,769,441 the value action alone is affine of rank **890** on the 900 incoming bits. The source executes 40,180 CCX and 4,018 CCZ on this tape. To check the value claim, replace each CCX product by a separate unconstrained Boolean symbol, propagate all affine coefficients, and reset wires exactly where the file does. Every one of the 40,180 symbols disappears from all output wires. Substituting its actual nonlinear function therefore leaves exactly the recorded affine transformation. CCZ only affects the phase. Deleting the phase from the specification loses the observable required by the organizer.

For the phase, consider the polynomial interface on which a monic locator has 35 distinct roots at scanned nonzero positions, with evaluator $V$ of degree below 35 and $V(\beta)\ne0$ at each root. The phase bit is the sum over roots of $\mathrm{Tr}(\mu_\beta V(\beta))$, where the native frame fixes the multipliers $\mu_\beta$. The question is how many bits must describe $V$ if a receiver knows 34 roots now and may choose the last root later. On this interface a deterministic fixed-width summary needs **exactly 420 bits**, even with a nonlinear encoder and decoder.

Fix the first 34 scanned sites as the common roots. For each additional site $j$, the phase is one binary linear functional on the 420 coefficient bits of $V$. Elimination on the actual native site masks gives 420 independent such functionals. Their indices and a digest of the selected matrix appear in the receipt. Direct polynomial evaluation independently checked 6,720 signs. Together these 420 contexts involve only $34+420=454$ distinct nonzero sites.

The same family of evaluators must be legal for every context used to distinguish it. At each site evaluation onto the field is surjective by the constant coefficient, so exactly $1/4096$ of the $2^{420}$ coefficient vectors vanish there. At least $(3642/4096)2^{420}>2^{419}$ vectors are nonzero at **all** 454 sites. The 420 independent phase probes distinguish every pair among them. Hence a 419-bit summary has too few values. The 420 raw coefficient bits attain the bound. This conclusion applies to the specified algebraic interface with arbitrary nonzero amplitudes. The physical binding and the tests above describe the native circuit. Reachability of every such polynomial pair from its upstream stages is a separate claim. A joint summary with the last root already known can directly return the one phase bit.

To reproduce both certificates, give the checker the canonical public KMX and a fresh output path. The default command regenerates the gate-time event trace from the native file using the organizer's Linux runtime. An existing trace can be passed through the digest-checked optional events argument. [Checker](scan_width.py) · [Affine and information-width certificates](scan_width.json)

~~~sh
python scan_width.py public-900.kmx fresh-scan-width.json
~~~


A single enabled cell has an exact price under an independent-input contract. At a fixed scanned site with nonzero multiplier, its phase is $[D(\beta)=0]\operatorname{Tr}(\mu_\beta V(\beta))$. Varying the constant coefficients independently makes the 12 locator bits and the evaluator bit independent affine coordinates. The sign polynomial has degree 13. The [fixed-transcript degree bound](MAJORITY_CHART.md#why-62-charged-operations-are-necessary) forces at least 11 charged gates. Ten CCX operations accumulate eleven of the literals, one CCZ applies the phase with the remaining two, and HMR with free phase repairs erases the accumulators. This realizes 11, matching the native per-enabled-site count. Sharing work across sites or restricting their joint input changes the optimization problem.

## Reproduction

Use the competition's Linux Kickmix runtime and make its official verifier package importable. Export the public file with SHA-256 beginning 3fb3bafb43fe to canonical KMX. The following commands work from this directory. The runtime may need several gigabytes of temporary disk and memory for the 900-qubit text and its fixed-transcript projections. The output of each step is also supplied beside the source. [Public circuit](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi)

~~~sh
python -c "import kickmix; kickmix.Circuit.from_file('dqi.kmb').to_file('public-900.kmx')"
python extract_locator_forms.py public-900.kmx root-scan-forms.json
python native_locator.py root-scan-forms.json locator.npz --receipt locator.json
python native_evaluator.py public-900.kmx locator.npz evaluator.npz --receipt evaluator.json
python check_native_evaluator.py locator.npz evaluator.npz --parent-kmx public-900.kmx --receipt amplitude.json
python native_numerator.py locator.npz evaluator.npz amplitude.json numerator.npz --parent-kmx public-900.kmx --receipt numerator.json
python check_native_masks.py locator.npz evaluator.npz --parent-kmx public-900.kmx --receipt masks.json
python trace_native_locator.py public-900.kmx locator.npz --evaluator evaluator.npz --quadratic-map joint.npz
python derive_native_modulus.py joint.npz --receipt modulus.json
~~~
