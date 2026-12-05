# DQI phase selection on the 900-qubit public decoder

The follow-up computes the unrestricted optimum of the two gauge words for any fixed mask and implements a full-merit comparison in the native decoder. [Exact profile and finite-sample bound](../../CONDITIONAL_OPTIMA.md) · [Build and replay](../../COMPETITION_REPLAY.md)

A seventh anchor makes the public DQI circuit cheaper to execute. On the same 102,400 organizer shots, the new circuit skipped 6,368 additional root-scan cells. Both circuits restored the input and the workspace and passed every relative-phase check.

| Organizer measurement | Public parent | Seventh anchor |
| --- | ---: | ---: |
| Mean executed CCX + CCZ | 316,112.0783496094 | 316,111.3942871094 |
| Qubits | 900 | 900 |
| Classical bits | 691,866 | 692,061 |
| Instructions | 132,046,043 | 147,255,924 |
| DQI cost, lower is better | 305,023,175,323.722 | 305,022,515,257.4666 |
| Value / phase errors | 0 / 0 | 0 / 0 |

The reduction is 63,680 CCX and 6,368 CCZ in total. At a portfolio score of 33.40544, this ratio alone would add about 0.0000241. This is a paired local estimate. The organizer normally derives independent test seeds from each file hash. The comparison used a common seed of 137362, chosen before measuring the candidate. A smaller 4,096-shot run with that seed also improved. See [verification.json](verification.json).

[The residue-phase experiment](RESIDUE_OBSERVER.md) removes the converter and scan algebraically on an editable synthesis chart. Its GF(8) native circuit passes the entire input domain; the costed full-field implementation needs more workspace than the competition candidate.

The current native decoder also exposes a monic locator, a masked amplitude polynomial, and an earlier pre-division numerator. The early and late banks obey the same polynomial congruence on 4,608 trajectories. The measured forward interval and root scan together contain 84,647 static CCX or CCZ operations. [Physical locator](NATIVE_LOCATOR.md) · [Numerator, phase and reproduction](NATIVE_NUMERATOR.md)

The three-translation construction sends the full sparse ball into a high-weight shell. It corrects the directed donor failures on the tested benchmark inputs when two computed labels are available. A complete small-field circuit computes those labels from its raw input. [Shell transfer and native receipts](SHELL_TRANSLATION.md)

The fixed 900-qubit scan gives a measured upper limit on the benefit from changing isolated field multipliers. A complete orbit search constructs small-field multipliers and excludes 39 products in the tested GF(4096) families. [Bilinear cost and orbit certificate](MULTIPLIER_PRICE.md)

## Which observations survive a change of gauge?

DQI promises a weight-at-most-35 error vector over a Reed–Solomon code. The input gives 70 syndrome words and a classical mask with 4,095 field elements. The circuit's output is the phase of the mask paired with the decoded error. Adding any syndrome row to the mask changes that pairing by a known linear function of the syndrome, which the native circuit applies as a compensating phase. This freedom lets different gauges represent the same physical transformation. A change that merely preserves the decoded error string would miss the observable the organizer actually tests.

After the public decoder normalizes the mask it holds 4,024 residuals, each a twelve-bit word. Its two final gauge choices replace residual $r_i$ by $r_i+\lambda+A_i\mu$, where each $A_i$ is a binary matrix. Every zero lets the root scan skip ten CCX and one CCZ. Two special coordinates contribute a skip for $\lambda=0$ and $\mu=0$ respectively. The public decoder already tries six anchors and other choices.

Fix the additional zero-based residual index $k=11$ and choose $\lambda=r_k+A_k\mu$. Entry $k$ now vanishes. Each other entry vanishes exactly when

$$
\mu=(A_i+A_k)^{-1}(r_i+r_k).
$$

All 4,023 difference matrices are invertible. Among those 4,023 votes, plus one vote for $\mu=0$ and one for $\mu=A_k^{-1}r_k$, a most frequent word maximizes the savings subject to the anchor. A fixed odd-even sorting network finds that word, breaking ties toward the smaller word. The new selector compares the winning vote count to the incumbent's low four score bits and overwrites its gauge only on a strict increase. On 64 independent probes these native bits equalled the incumbent merit minus one. Every possible choice still receives the native gauge application, phase repair and restoration. The source-level proof below covers the map at the selector entry. The organizer runs separately check the complete circuit on sampled shots.

## Reproduce

Use Python 3.13, the competition's Linux x86-64 Kickmix 0.1 extension, a C++17 compiler and about 8 GB of temporary disk space. The scripts check the native parent, its canonical text, the public map, the seventh-anchor matrices, the resulting text and the final KMB by SHA-256. They also reject an existing output path.

1. Extract `dqi.kmb` from the 33.40544 public portfolio. Its SHA-256 begins `3fb3bafb43fe`. [Public portfolio](https://www.kaggle.com/code/goodpjw2008/qcc-shorter-chemistry-loaders-lb-33-40544)
2. Obtain `dqi/selector/residual_maps.tsv` from Tony Li's published generator. Its SHA-256 begins `5206f9d23477`. [Published generator data](https://www.kaggle.com/datasets/tonylica/quantum-ai-32-85306-task-generators)
3. Run the following from this directory. Adjust the two source locations and the organizer paths to your extraction.

```sh
export PYTHONPATH=/path/to/official/kickmix:/path/to/official/verifiers
python build_selector.py /path/to/parent/dqi.kmb /path/to/residual_maps.tsv candidate.kmb
python bound_gauge.py /path/to/residual_maps.tsv
python /path/to/official/verifiers/dqi/verify_submission_dqi.py /path/to/parent/dqi.kmb --seed 137362 --num-shots 102400 --max-workers 4
python /path/to/official/verifiers/dqi/verify_submission_dqi.py candidate.kmb --seed 137362 --num-shots 102400 --max-workers 4
```

The candidate SHA-256 is `aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d`. The native file is 1,140,163,257 bytes. For a local DQI-only portfolio, replace the parent archive's `dqi.kmb` and preserve its other 17 entries.

The build's proof first takes the backward slice of the native prefix ending at line 1,822,800. It checks that this slice is affine and evaluates all 2,372,872,320 binary coefficients and 48,288 constant terms against the public residual maps. The second insertion follows line 82,065,720, after the native selector. The code emits only classical instructions into previously unused or cleared scratch. The native quantum instruction stream and the application of the selected phase remain intact.

## Limit of a larger search over these same two gauges

Every residual has exactly one private input word with a full-rank coefficient, in addition to the same 71 shared input words. Conditioning on those shared words leaves the 4,024 residuals independent and uniform under the organizer's uniform mask distribution. With $N=4024$ and $q=4096$, write $U(j)=\binom Nj q^{-j}$ for $j\ge1$ and $U(j)=1$ otherwise. For the best choice of both gauge words, the probability of at least $j$ skipped sites is bounded above by

$$
\min\!\left(1,(q-1)^2 U(j)+2(q-1)U(j-1)+U(j-2)\right).
$$

Summing the tail gives an expectation below **10.374 skipped sites**. This limits even exhaustive two-word selection to **114.105 mean CCX + CCZ below a circuit that skips no sites**. The existing circuit already captures most of those savings. A substantial reduction in the DQI score needs a different operation family, such as a lower-cost product or a reusable intermediate across the reversible decoder's field-arithmetic stages. `bound_gauge.py` checks every private block and computes the bound using exact rational arithmetic.

The two-gauge selector draws on work by Syed Asad Ali, Tony Li, goodpjw2008, Evgen Dvorkin, ozertuu and The Loose Goose (konradbhopenottaken). [Public light-mu selector](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi) · [Competition](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation)
