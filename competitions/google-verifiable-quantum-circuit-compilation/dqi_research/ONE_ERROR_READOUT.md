# Read every later mask from a single-error syndrome

The physical compiler evaluates an arbitrary one of the $2^{49140}$ classical masks supplied after the 70 quantum syndrome words. On the promise of zero or one error, its lowest measured price is **313,966,945.448382** for **886 physical qubits and 134 CCX gates**. All 840 prescribed quantum inputs are included. The full competition also asks for weights up to 35. A two-error input below separates these tasks.

## How much must the address distinguish?

Write $S_i=ax^i$ for $1\le i\le n$, where $a,x\in F^\times$, $F=\mathbb F_{2^d}$, and $x$ ranges over $m$ distinct sites. Include the all-zero syndrome. By nondegeneracy of the field trace, any binary mask on the amplitude at each site specifies one field value $W(x)$. Its desired sign exponent is $\operatorname{Tr}(aW(x))$.

Fix a site partition, independently of the later mask. Permit one binary-linear function of the $nd$ syndrome bits on each cell. **Every mask admits these readouts if and only if each cell contains at most $n$ sites.** Thus the exact minimum number of cells is $\lceil m/n\rceil$.

*Construction.* For a cell containing $r\le n$ sites, solve the $r$ equations $\sum_{i=1}^r c_i x^i=W(x)$. Their matrix is a Vandermonde matrix multiplied by a diagonal of nonzero sites. Then $\operatorname{Tr}(\sum c_iS_i)$ is the required linear readout. The zero input has exponent zero on every cell.

*Failure certificate.* For $n+1$ distinct sites in one cell, the $n\times(n+1)$ moment matrix has a nonzero kernel vector $v$. Every coordinate of $v$ is nonzero because each square submatrix on $n$ columns is invertible. The sum of the $n+1$ legal single-site syndromes of amplitudes $v_j$ vanishes. Pick a mask at just one of these sites with binary inner product one against its $v_j$. Its desired exponents sum to one. Every linear readout sums to zero on those same states.

For 4,095 sites and 70 words, 58 cells cover at most 4,060 sites. Taking 58 consecutive groups of 70 sites and a last group of 35 attains **59**. Even a fixed label allowed to depend on amplitude needs at least 59 cells for universal binary-linear readout. A readout family on $g$ labels has at most $2^{840g}$ parameter settings, whereas the unit amplitudes at each site already distinguish $2^{49140}$ masks. The number of cells and the physical cost of computing their label are different optimization objectives. [Lean bounds, interpolation and Fourier readout](LinearReadout.lean)

## Why the circuit chooses 63 cells

Write $F=\mathbb F_{4096}$, $K=\mathbb F_{64}$, and let $\alpha$ generate $F^\times$. The norm $u=x^{65}\in K^\times$ has 63 possible values, each with 65 sites. For $y$ in the selected cell, form

$$
V_y=\sum_{k=1}^{65}S_k y^{-k}
    =a\sum_{k=1}^{65}(x/y)^k.
$$

If $y=x$, 65 copies of $a$ add to $a$. Otherwise the geometric sum is zero since $x/y\ne1$ but $(x/y)^{65}=1$. One linear change of basis on 65 syndrome words therefore supplies all 65 possible amplitude readouts. A bank of classically controlled CZ gates reads the bitwise masks in the organizer's polynomial basis. Its inverse restores every input word.

To obtain the cell label, write $S_1=A+Bz$ in a fixed $K$-basis of $F$. The already supplied $S_{66}=uS_1$ has coordinates $(uA,uB)$. Use $uA/A$ if $A\ne0$ and $uB/B$ otherwise. For a nonzero error at least one denominator is nonzero. The zero input produces zero by totalized division. Multiplication in $K$ uses five evaluations of cubic-extension operands represented by polynomials of degree at most two over $\mathbb F_4$. Their product has degree at most four. Four finite values and the leading coefficient determine it, at three binary products per evaluation. The generator checks the resulting multiplication tensor on a complete basis. The 65-point transform factors into lengths 13 and five, followed by blocked binary elimination for the CNOT networks. [Compiler](one_error_fibers.py) · [Polynomial interpolation multiplication](https://arxiv.org/abs/2007.16082) · [Cooley and Tukey](https://research.ibm.com/publications/an-algorithm-for-the-machine-calculation-of-complex-fourier-series) · [Patel, Markov and Hayes](https://arxiv.org/abs/quant-ph/0302002)

## Measured implementations

Each row used the organizer's unmodified scorer on 4,096 supplied shots with independent dense masks, covering every nonzero location and amplitude across the sweep, plus the zero input. The prize distribution includes higher weights. Prices are conditional on these supplied shots.

| Arbitrary-mask implementation | Physical qubits | Scratch qubits | CCX | CNOT | Conditional price |
|---|---:|---:|---:|---:|---:|
| Full site address from $S_2/S_1$, two-bank lookup | 1,072 | 232 | 851 | 28,201 | 2,918,977,964.3013353 |
| Norm fibers, all equality flags held | 939 | 99 | **129** | 6,425,892 | 339,494,373.07611316 |
| Norm fibers, depth-first equality flags | **886** | **46** | 134 | 6,427,113 | **313,966,945.448382** |

The streamed layout improves this measured price by a factor of 9.30 over the two-bank lookup, at a larger CNOT count. On **each** norm-fiber layout, the independent native simulator checked all 589,680 on-site coordinate pairs and 589,680 neighboring-site zero responses. These sweeps preserved phase, public syndromes, all tested mask registers and clean quantum workspace. The implementation writes only to one private classical measurement bit. The interpolation proof covers arbitrary distant-site combinations. [Full-address implementation and receipt](one_error_lookup.py) · [Full-address results](one_error_lookup.json) · [Both norm-fiber results and circuit hashes](one_error_fibers.json)

With errors of amplitude one at both sites 0 and 1, set only the first bit of the mask at site 0. The required exponent is one. The physical norm-fiber circuits return zero, verified on 64 native trajectories per layout. For the complementary fixed-mask question, a dense mask of exact Boolean degree seven has a 60-active-wire implementation with 160 CCX, and every mask in the four-element two-word problem has a four-wire zero-CCX implementation. [Exact degree criterion](ONE_ERROR_DEGREE.md) · [Fixed-mask programs](one_error_quadratic.py) · [Exhaustive fixed-mask results](one_error_quadratic.json)

## Reproduce

Use the organizer's Linux Python environment with `kickmix`, NumPy and its DQI verifier on the module path. Run these commands from this directory.

```shell
python one_error_lookup.py
python one_error_fibers.py --basis-pulses
python one_error_fibers.py --all-flags --basis-pulses
python one_error_quadratic.py --full-field --degree-seven-all --karatsuba --adjacent
```
