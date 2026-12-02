# An existing NetworkX bottleneck, solved by exact energy cancellation

This application changes the current `networkx.laplacian_centrality` implementation to calculate all undirected-node scores from its sparse Laplacian. The previous implementation creates a dense matrix, deletes a row and column for every requested node, and sums the squares of the remaining entries each time. The patch cancels the unchanged terms algebraically before evaluating the difference.

The problem predates this repository. In [NetworkX PR #7793](https://github.com/networkx/networkx/pull/7793), the author replaced eigenvalue calculations with sums of squares and explicitly [left this further optimization for later](https://github.com/networkx/networkx/pull/7793#issuecomment-2591776977). We inspected and patched upstream commit `5320de00bb3516920819ad8285e97df8d76c0a3d`, whose implementation still contains the dense per-node deletion loop. [Official implementation](https://networkx.org/documentation/stable/_modules/networkx/algorithms/centrality/laplacian.html)

There is an actual consumer: [CVS Health UQLM](https://github.com/cvs-health/uqlm/blob/f54f0c26fd6f5ec88039670c28e4692bae0b8c1d/uqlm/longform/graph/graph_scorer.py) calls this API on weighted claim-response graphs. We have measured the graph API, not UQLM model inference or its complete scoring pipeline.

## Measured result

<!-- measured-results-start -->
Five alternating repetitions on Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. All times below are measured in this environment; speed is not a cross-machine guarantee.

| Complete recorded network | Original API median | Patched API median | API speedup | Known local Python reference |
| --- | ---: | ---: | ---: | ---: |
| Karate club, 34 nodes | 1.193 ms | 0.710 ms | 1.68× | 0.176 ms |
| Les Misérables, 77 nodes | 3.320 ms | 0.931 ms | 3.57× | 0.469 ms |
| NetScience, 1,589 nodes | 11.778 s | 6.168 ms | 1,909.39× | 7.797 ms |

For the complete NetScience workload:

| Additional cost boundary | Original | Patched | Ratio |
| --- | ---: | ---: | ---: |
| File loading + graph construction + API, median | 11.808 s | 13.651 ms | 864.98× |
| Fresh benchmark-process wall time, one run each | 11.603 s | 0.452 s | 25.68× |
| Peak tracked API allocations, separate memory run | 81.097 MB | 1.047 MB | 77.45× less |

All 1,589 NetScience scores were compared on every timed sample. The maximum absolute normalized-score difference was `2.40692882291782e-16`; maximum relative difference on nonzero baseline scores was `4.036687806155972e-13`. Of these, 817 values matched bit for bit. All 34 karate-club and all 77 Les Misérables normalized values matched bit for bit. Floating differences remain visible in the report.

[Raw repetitions, correctness summaries, process measurements and source bindings](evidence/benchmark.json)
<!-- measured-results-end -->

The timed inputs are independent recorded data:

| Input | Origin | Preserved information |
| --- | --- | --- |
| Zachary karate club | NetworkX's recorded social network | All 34 nodes, 78 edges, and original integer weights |
| Les Misérables | NetworkX's recorded character co-occurrence network | All 77 nodes, 254 edges, and original integer weights |
| NetScience | Newman's 2006 network-science coauthorship data, downloaded from Network Repository | Full 1,589-node matrix, all 2,742 weighted edges, and isolated vertices |

No timing graph is generated, padded, rescaled, restricted to a convenient component, or converted to unit weights. [NetScience source and citation](https://networkrepository.com/netscience.php) · [Pinned source/data digests](provenance.json)

The baseline is the current pinned function, including its previous sum-of-squares optimization. It is not the older eigensolver implementation. Both API routes explicitly select the NetworkX backend. The baseline's function body is unchanged; only its dispatch registry name changes so both versions can coexist in the same process.

Each timed sample loads a fresh complete graph and computes every normalized node score. Five samples per route alternate execution order. API time and file/graph loading time are measured separately; their actual sum is also reported. Fresh-process measurements include interpreter and dependency startup, source validation, graph loading, the API, and serialization. They are benchmark-process wall times, not bare import latency. Reproduction setup is separate: fetching the pinned checkout and applying the patch took 6.30 seconds; downloading and verifying the original data took 3.92 seconds. Those one-time costs are recorded in [evidence/acquisition.json](evidence/acquisition.json) and are excluded from cached-file execution timings.

The memory numbers use `tracemalloc` during a separate complete API call with the graph and dependencies already loaded. They describe peak tracked temporary allocations, including NumPy allocations visible to that tracer, not total process RSS. Instrumented memory-run durations are excluded from speedup claims.

## The mathematical translation

The existing consumer asks for the energy lost after the source algorithm's node-removal update. Its observation is

\[
E(M)=\sum_{j,k}M_{jk}^2.
\]

For a requested index \(i\), the source removes row and column \(i\), then updates each surviving diagonal to \(M_{jj}-|M_{ji}|\). Thus the exact smaller matrix is

\[
M^{(-i)}_{jk}=\begin{cases}
M_{jj}-|M_{ji}|,&j=k,\\
M_{jk},&j\ne k,
\end{cases}\qquad j,k\ne i.
\]

For every surviving row \(j\), its change in energy is

\[
M_{ji}^2+M_{jj}^2-(M_{jj}-|M_{ji}|)^2
=2M_{jj}|M_{ji}|.
\]

Adding the removed row gives the identity actually used by the implementation:

\[
\boxed{E(M)-E(M^{(-i)})=\sum_jM_{ij}^2+
2\sum_{j\ne i}M_{jj}|M_{ji}|.}
\]

It holds for every finite **real** matrix, with no symmetry or positivity premise. The one-node case is included: the empty smaller matrix has energy zero.

For the undirected Laplacian, write \(d_i=L_{ii}\) and let \(w_{ij}\) be the aggregated weight between distinct nodes. Then

\[
\Delta_i=d_i^2+\sum_{j\ne i}w_{ij}^2+
2\sum_{j\ne i}d_j|w_{ij}|.
\]

The absolute value preserves the current NetworkX algorithm's signed-weight behavior. For nonnegative weights it is the usual weighted-node-removal formula. For signed weights, the source's absolute-value update need not be the Laplacian of the graph obtained by deleting a vertex; this application preserves that existing convention.

Once the existing sparse Laplacian has been constructed, all scores require row sums of squares and one sparse matrix-vector product: \(O(n+\operatorname{nnz}(L))\) arithmetic and storage. This removes the old \(O(kn^2)\) dense deletion/energy work for \(k\) requested nodes, which is cubic when all nodes are requested. The NetworkX graph-to-sparse conversion remains part of the implementation and measured time; its implementation is not certified by Lean.

This is the useful connection to the repository's observation and interaction discipline: specify the actual output and the actual correlated edit, then derive exactly which contributions can survive that edit. It is a new application of that discipline, with a separate formal contract. The older matrix-word contextual-degree theorem is not silently substituted for this graph theorem. No low-rank or finite-state quotient hypothesis is imposed on the data.

## Exact proof, implementation checks, and their limits

`APP.LAPLACIAN.01` is formalized as

```text
SpectralCertificates.Applications.LaplacianEnergy.energy_drop
```

[Lean source](../../formal/SpectralCertificates/Applications/LaplacianEnergy.lean) defines both full energy and the literal double sum over the remaining matrix entries. The theorem does not assume the decomposition it needs to prove. [The audit](../../formal/AuditLaplacianEnergy.lean) reconstructs all seven project declarations in a fresh kernel environment over the pinned Mathlib and rejects axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

The independent Python oracle builds rational adjacency directly from original edge records, constructs a dense rational Laplacian, literally deletes rows and columns, and recomputes every remaining squared entry. It does not use the optimized formula or NetworkX's sparse constructor. The [101 independent tests](tests/test_exact_oracle.py) cover the real integer-weight networks and explicit semantic boundaries. The upstream patch also passes 75 scoped existing and added centrality tests. Constructed boundary cases are correctness tests only; they do not contribute any performance figures.

The implementation keeps the original source's preprocessing and exceptional branches. Parallel weights are summed before squaring. Self-loops cancel through the existing Laplacian. A `nodelist` selects outputs while the entire graph still determines degrees and full energy. Normalization divides by full energy; it is not a new rescaling to make scores sum to one. Directed graphs retain the existing Chung-Laplacian calculation. Complex and nonfinite inputs, signed floating overflow risk, and subnormal-square risk use the existing dense path.

**The Lean theorem proves real-arithmetic equality, not universal floating-point equality or a verified Python compiler.** Reordering arithmetic changes rounding. For example, on two disconnected edges with weights 1 and \(10^{100}\), the original subtraction loses the weak component's raw score and returns 0. The local calculation and independent rational oracle return its exact score, 4. That regression is retained explicitly. The dataset comparison reports the actual floating discrepancies, rather than treating a tolerance check as a bitwise proof. Integer-overflow regressions preserve the original fixed-width behavior; they are not claims of arbitrary-precision integer correctness.

The energy is quadratic in additive edge-weight perturbations. This does not imply that arbitrary vertex-deletion switches have degree two, or that normalized centrality, a ratio, has a degree-two cutoff. The theorem avoids those stronger claims by addressing the fixed-matrix deletion map directly.

## Established method and stronger baseline

The local centrality formula is established mathematics. See Qi, Fuller, Wu, Wu, and Zhang, *Information Sciences* 194 (2012), 240–253, [DOI 10.1016/j.ins.2011.12.027](https://doi.org/10.1016/j.ins.2011.12.027); [Andrew Wheeler's 2015 NetworkX implementation](https://andrewpwheeler.com/2015/07/29/laplacian-centrality-in-networkx-python/); and the [current graph-tool implementation and linear-time formula](https://graph-tool.skewed.de/static/docs/stable/autosummary/graph_tool.centrality.laplacian_centrality.html).

The benchmark includes a precomputed-degree Python implementation of that established local method. It has a narrower positive, simple-graph interface, but is a suitable stronger algorithmic reference for these recorded inputs. Its timing is reported alongside the patched API. The result is a substantial improvement to a currently inefficient NetworkX path, not a new fastest-known centrality algorithm. Graph-tool itself was not installed or timed, and its directed convention differs from NetworkX's.

## Reproduce and use the implementation

From the repository root, with Python 3.12 and Git:

```sh
python -m pip install -r applications/networkx_laplacian/requirements.txt
python applications/networkx_laplacian/prepare.py
python -m pip install --no-deps -e /tmp/structural-networkx-laplacian/networkx
python tools/check_networkx_laplacian.py --lean
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python applications/networkx_laplacian/benchmark.py
```

`prepare.py` downloads the pinned source and original dataset, verifies hashes, and applies [the dependency patch](networkx-laplacian.patch). Its default workspace is the operating system's temporary directory plus `structural-networkx-laplacian`; supply the same `--workspace /chosen/path` to preparation, verification, and benchmarking to use another location. The editable-install path must match that choice. Existing checkouts with unexpected revisions or modified target files are refused instead of overwritten.

After installing that prepared dependency, the existing call uses the implementation directly:

```python
import networkx as nx

graph = nx.les_miserables_graph()
scores = nx.laplacian_centrality(graph, weight="weight", normalized=True)
```

The `--lean` gate additionally needs elan and the repository's pinned Lean/Mathlib dependencies. Omitting `--lean` runs the source and Python checks and explicitly records `kernel_checked: false`. The [dedicated workflow](../../.github/workflows/networkx-laplacian.yml) installs those requirements and runs the proof gate without a timing gate. [Contract and content bindings](contract.json) · [Canonical verification](../../verification/networkx-laplacian/result.json)

The patch is maintained here as a local dependency application. No NetworkX issue, comment, or pull request was submitted; upstream's automated-contribution policy requires personal review before a contribution. The BSD copyright and license are retained in [NOTICE_NETWORKX.txt](NOTICE_NETWORKX.txt). Dataset bytes are fetched from their public source by the preparation command, rather than republished in this repository.
