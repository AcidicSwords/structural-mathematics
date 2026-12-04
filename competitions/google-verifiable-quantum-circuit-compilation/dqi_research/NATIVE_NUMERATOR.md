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

## Which root values does the early boundary determine?

Write \(B=P_{30}N\). Suppose \(D'V=B\pmod D\) over a field of characteristic two, and let \(\beta\) be a root of multiplicity \(h\). Use \(P^{[i]}(\beta)\) for the coefficient of \(u^i\) in \(P(\beta+u)\). Then

* If \(h\) is odd, the early boundary determines \(V(\beta)=B^{[h-1]}(\beta)/D^{[h]}(\beta)\).
* If \(h\) is even, every field value of \(V(\beta)\) occurs in the same congruence fibre, provided the fibre is nonempty. The ambiguity is independent across distinct even-multiplicity roots.

Indeed, in the local ring \(k[u]/u^h\) write \(D(\beta+u)=u^h U(u)\) with \(U(0)\ne0\). For odd \(h\), the derivative equals \(u^{h-1}U(0)\) in this ring. For even \(h\) it is zero there. The Chinese remainder theorem extends every allowed choice at this root to a global polynomial of degree below \(\deg D\) with the other local residues fixed. More generally, multiplication by \(u^r\) times a unit records exactly the first \(h-r\) local coefficients if \(0\le r<h\), and records none if \(r\ge h\). These are conclusions about the polynomial congruence. Additional upstream restrictions may select a particular member of its fibre.

## An exact derivative quotient with one fewer modular shift

Let \(q\) be a power of two, and let \(D=X^{t-w}\prod_{j=1}^w(X-\beta_j)\) with distinct nonzero \(\beta_j\in\mathbb F_q\). Choose an odd \(m\ge t\), set \(e=(q-1+m)/2\), and compute \(G=X^e\bmod D\). Then \(H=(G^2+X^m)/D\) is an exact polynomial quotient. To see this, reduce the dividend modulo \(D\). It equals \(X^m(X^{q-1}+1)\), which contains the entire zero-padding factor and vanishes at every nonzero root. Differentiation at each such root gives \(D'(\beta)H(\beta)=\beta^{m-1}\). Hence the root can return \(B(\beta)H(\beta)\beta^{1-m}\), with the last multiplier fixed by the public site. This includes zero weight and every admissible amount of zero padding. The derivative-quotient construction with \(m=35\) was published in Jack's decoder packet. [DQI Dual Moment Decoder](https://www.kaggle.com/datasets/jackvd/dqi-dual-moment-decoder)

For \(q=4096,t=35\), the final dividend has degree at most 68 for all odd \(35\le m\le67\). Starting at \(X^{32}\), six squarings compute either exponent. The shifts for \(m=35\) are `010001`; those for \(m=65\) are `100000`. Indeed the six trailing bits encode \((m-1)/2\), an integer between 17 and 33. Only 32 has Hamming weight one. Thus 65 uniquely minimizes the shifts in this fixed schedule and degree range. In dense descending monic division every extra shift adds one high coefficient row of 35 field products. The full-field comparison saves one such row in preparation and its reverse on unitary cleanup. These counts refer to the regular arithmetic construction.

The finite experiment uses \(q=64,t=7\). Its two native tapes compute the entire masked phase from the locator and numerator, and return those inputs and the work qubits. Switching \(m=7\) to \(9\) changes the shifts from `011` to `100`. It reduces the exact CCX count from 22,764 to 22,050 and width from 443 to 437. The organizer's Kickmix runtime agreed with direct field division on 152 planted inputs, 19 at each weight from zero through seven, with independently generated public masks. Both seeds restored data, masks and scratch. Omitting \(\beta^{1-m}\) produced 64 wrong phases on each replay. [Native circuit and tests](derivative_shift.py) · [Counts and negative control](derivative_shift.json)

For an arbitrary monic \(D\), divide with remainder \(G^2+X^m=DH+R\). At any nonzero root of a native pair satisfying the boundary congruence, the candidate's returned field value obeys the exact identity

\[
 B(\beta)H(\beta)\beta^{1-m}
 =V(\beta)\bigl(1+\beta^{1-m}R'(\beta)\bigr).
\]

The first test is therefore \(R'(\beta)=0\). A nonzero multiplier on the right allows recovery by division. If the multiplier vanishes, the local multiplicity test above identifies which coefficient of \(B\) can still recover the value. Each alternative follows by differentiating the division identity and substituting \(B(\beta)=D'(\beta)V(\beta)\). Computing these alternatives inside a full decoder would require its own circuit and resource accounting. The reduced tape implements the padded-locator case.

### What the physical padding obeys

For the fresh native experiment, each weight from 0 through 35 contributed four planted syndromes. Both physical cuts ran in Kickmix under the same fixed public mask and zero HMR transcript. Across 589,680 site/trajectory pairs, the native locators had 2,347 nonzero roots, all simple. Both exponents recovered the correct inverse derivative at all 2,520 planted roots when given the canonical zero-padded locator. On the actual early bank, only the eight weight-34 and weight-35 locators had zero remainder. The raw \(m=65\) response disagreed at 2,067 roots. All 2,347 discrepancy multipliers were invertible, with 1,637 distinct values, and dividing by them recovered every late amplitude. [Physical boundary checker](derivative_cuts.py) · [Field and native receipts](derivative_cuts.json) · [Formal root identity](DerivativeShift.lean)

A second annihilating polynomial handles a larger class of native locators. Put \(A=X^q+X\). If \(D\mid A(A+1)\), its roots may lie in the base field or satisfy \(\gamma^q=\gamma+1\). Compute \(G=(X^q+X^{q/2}+X)\bmod D\). Since \(G^2+X\equiv A(A+1)\pmod D\), its quotient \(H\) satisfies \(D'(\beta)H(\beta)=1\) at every root, by differentiation. The fixed site multiplier disappears. The computation uses seven modular squarings starting at \(X^{32}\), with coefficient XORs and one quotient.

For repeated padding with \(D\mid A(A+1)^2\), first divide \(G^2+X=DH+R\). Let \(U=(A+1)\bmod D\) and divide \(RU=DK+S\). The new hypothesis makes \(S=0\). At a simple base-field root \(\beta\), \(R(\beta)=0\) and \(U(\beta)=1\), hence \((RU)'(\beta)=R'(\beta)\). Differentiating both divisions and adding now gives \(D'(\beta)(H+K)(\beta)=1\). The two zero-remainder tests accepted 116 and 124 of the 144 native locators. Their raw amplitude disagreements across all roots fell to 130 and 31 respectively, with zero disagreements on either certified subset. The remaining 20 locators occurred at weights 6, 8, 10, 12 and 16. They missed every planted root in those cases. Recovering the physical phase on those inputs requires information reaching beyond a scan of the native locator's roots.

A smaller coherent test uses the fixed irreducible quadratic \(p=X^2+X+3633\) in the organizer's field basis. Monic division by this public polynomial sends the 35 variable words of \(D\) to the 33 variable quotient words and two remainder words by an invertible affine map. When the remainder is zero the physical base-field roots are precisely those of the degree-33 quotient \(C\), and \(D'(\beta)=p(\beta)C'(\beta)\) there. The generator computes the 24 affine remainder bits on the actual native locator wires using CNOT and X gates. It computes their simultaneous zero flag, phases it, erases it with HMR and Clifford corrections, then reverses the coordinate changes. With 23 clean borrowed wires disjoint from both polynomial banks, the emitted native KMB uses 23 CCX, 23 HMR and 10,230 total instructions. On the 144-state panel it recognized the factor on 124 inputs, returned all 900 physical wires and produced the correct phase on two measurement histories. This flag tests one divisor. The two-class annihilator tests above certify different conditions. [Native compiler and replay](padding_probe.py)

The register and gate costs determine where this substitution can help. In the regular field multiplier used for the reduced benchmark, the twelve-bit version emits 363 CCX per field product in the organizer's basis. One high coefficient row costs \(35\cdot363\) CCX. The first shifted square for \(m=65\) has 31 such rows, followed by five squares with 34 rows and a final quotient with 34. Preparing \(H\) this way costs **2,985,675 CCX** before the scan or return, compared with 40,359 CCX and two CCZ in the observed forward conversion interval. A factor test alone also leaves the independent 12-bit final site comparator in place. These costs exclude this direct composition as a cheaper complete tape. A candidate using the quadratic factor must supply a cheaper degree-33 conversion and account for the coherent action on the complementary branch.

The borrowed wires also admit an all-input certificate. Starting from unknown syndrome and mask bits and initialized workspace, the checker propagates the three abstract values zero, one and unknown through the entire prefix. It joins the executed and skipped values for an unknown guard and permits either HMR outcome. Each transfer contains every concrete result on the represented basis inputs. Diagonal gates preserve the tracked values. At line 93,045,000 the condition stack is empty and 59 qubits have abstract value zero, including all 23 used by the marker. A qubit supported only on the zero basis value is clean on superpositions as well.

Run the two checks with the organizer's Kickmix runtime. The second rebuilds the value prefixes from the pinned Q900 text and reads the three source-bound coefficient maps in this directory.

~~~sh
python derivative_shift.py fresh-small.json
python derivative_cuts.py public-900.kmx fresh-native.json
~~~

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
