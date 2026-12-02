# Changing the DQI scan polynomial at a locator root

The complete decoder needs the scan value at roots of the locator. Adding a multiple of that locator can change all the stored coefficients while preserving the observed phase. The mixed-coordinate implementation uses that freedom to move two derivatives out of finite-field arithmetic and into a short triangular product. Across the forward and reverse post-deflation circuit it saves **252 unconditional Toffolis** at the same 889-qubit width. The first complete implementation also uses a projectively normalized key, which raises its peak to 901 qubits. [Native block receipts](evidence/native_quotient_chart.json) · [Source and interface of the editable decoder](../dqi_research/EDITABLE_DECODER.md)

## From the published converter to the observable

Use the organizer's field of 4,096 elements. Write the unaltered locator as $D(X)=b(X)^2+X a(X)^2$. If $\beta$ is a physical root, its unique square root $s$ satisfies $d(s)=0$ for $d(S)=b(S^2)+S a(S^2)$. The public conversion supplies two interpolated polynomials $\xi,\eta$ of degree below 16 and three border words $\tau_1,\tau_0,H$. Put $Z(S)=\xi(S^2)+S\eta(S^2)$ and $p(S)=P(S^2)$, where $P$ is the source product of eight irreducible quadratics. In the square-root coefficient basis the original output is

$$
F=(dZ\bmod p)+pB.
$$

Here $B_2=\tau_1$, $B_1=\tau_0+(b_{17}/a_{17})\tau_1$, and $B_0=H+(b_{17}/a_{17})\tau_0+[X^{15}](a\eta\bmod P)$. Squaring each coefficient of $F$ reproduces the published scan polynomial. The independent calculation checks this relation against the original source, including nonmonic examples. [Source-bound calculation](quotient_chart.py) · [Polynomials, field data and hashes](evidence/mixed_quotient_chart.json)

Choose a monic divisor $Q$ of $p$ and write $J=p/Q$ and $Z=QT+L$ by Euclidean division. In characteristic two define

$$
G=(dT\bmod J)+J\bigl(B+\operatorname{quo}_p(dL)\bigr).
$$

Then $F=QG+dL$ as polynomials. Indeed $(QdT)\bmod (QJ)=Q(dT\bmod J)$ and $dL=(dL\bmod p)+p\operatorname{quo}_p(dL)$. Thus $F(s)=Q(s)G(s)$ at every physical root. The public factors have no zeros among the 4,096 field elements. The classical mask can supply $Q(s)^2$ when the host scans the coefficientwise square. The proof allows shared factors between $Q$ and $J$. Lean verifies the polynomial identity and its specialization to a root over any field, using subtraction in the general formula. [Lean proof](QuotientChart.lean) · [Kernel axioms](evidence/quotient_chart_lean.txt)

On input drawn through the public source model at every weight from 18 to 35, the calculation checked 72 accepted boundaries, 36 of them monic, and all 1,224 identities over 17 divisor choices. All 1,152 deliberately perturbed candidate polynomials violated the tested congruence. The monic reversed-series formula passed 612 additional checks. [Complete counts](evidence/mixed_quotient_chart.json)

## Native gate cost

In the monic case, choose one factor $S^2+S+\sqrt{\delta_i}$ at each of the first $j$ places. Each displacement leaves a simple quadratic field at that site. The other sites retain both the value and derivative of the source's repeated quadratic. At infinity the short quotient takes its inputs from the $2j$ highest coefficients of $dL$ and contributes to the three border words. The reversal of $p$ has constant coefficient one and all other coefficients through degree 15 vanish. This lets the short jet use ordinary triangular multiplication and transposed interpolation with the organizer's rank-42 field product. [Generator and full-decoder hook](native_quotient_chart.py) · [Series arithmetic](unit_series.py)

| Displaced places | Forward unconditional | Reverse unconditional | Reverse guarded | Unconditional saving |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 3,132 | 6,540 | 216 | 0 |
| 1 | 3,144 | 6,360 | 216 | 168 |
| 2 | 3,198 | 6,222 | 216 | 252 |
| 3 | 3,336 | 6,168 | 216 | 168 |

The native comparison uses the same 1,024 root-constrained inputs at each setting, random payloads, thirteen occupied qubits initialized independently, and two measurement seeds. Each circuit returned every data bit, classical mask and scratch bit and matched the phase computed from the original $F$. Muting the mask removed the nonzero observations. Forward and reverse together use 2,222,961 instructions in the two-place chart, versus 2,184,927 in the original-coordinate control. [Native independent oracle and negative control](check_native_quotient_chart.py) · [Circuit digests and measurements](evidence/native_quotient_chart.json)

On the conservative normalized-key source the original complete circuit uses 339,171 static Toffolis. The two-place complete circuit uses **338,631**. The extra saving beyond 252 comes from specializing the border division to a monic leading coefficient. The first matched run of 2,048 organizer trajectories gave mean Toffoli counts of 338,462.28 and 337,921.38. Both circuits returned the correct phase and restored their data and workspace on every shot. This 901-qubit construction costs more than the portfolio's 900-qubit decoder. [Complete-circuit measurements](evidence/mixed_quotient_full.json)

The narrower native keys also accept the two-place chart. At 903 qubits the mean falls from 333,954.65 to 333,413.42. At 901 qubits the mean falls from 333,953.73 to **333,413.87**, with 333,713 static Toffolis. Both comparisons use the same 2,048 organizer shots at seed 681516 and return zero value or phase errors. The paired 901-qubit saving is 539.86 mean Toffolis. [Per-circuit hashes and measurements](evidence/mixed_quotient_narrow.json)

## Reproduce

Run with the host's Kickmix 0.1 and the pinned 889-qubit generator sources. `BUILD` is the completed kit's build directory. `SRC` is the extracted `dqi_source/src` tree used by its driver.

```sh
python leaderboard_run/quotient_chart.py "$BUILD/fixed_input" --output "$RUN/chart.json"
python leaderboard_run/check_native_quotient_chart.py "$BUILD" "$SRC" \
    --shots 1024 --places 0 1 2 3 --output "$RUN/native-chart.json"
```

For a full build the projective-key driver installs the chart before the source constructs its conversion and public scan multiplier. The complete organizer verifier includes trajectories that leave the regular chart.

```sh
python dqi_research/projective_key.py "$BUILD" "$HOST" "$RUN/monic-mixed" \
    --mode narrow901 --mixed-places 2
python "$HOST/verifiers/dqi/verify_submission_dqi.py" "$RUN/monic-mixed/full.kmb" \
    --seed 681516 --num-shots 2048 --max-workers 1
```
