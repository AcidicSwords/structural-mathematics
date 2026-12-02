# Chemistry: exact nonlinear interfaces on the actual loaders

This investigation found **no new priced gate reduction**. It did establish a
precise boundary that the previous live-wire linearization scan did not test:
every source CCX adds a new Boolean function even after every earlier function
has been retained, and every initial feature-cache prefix already uses the
minimum number of ANDs for its actual full interface.

The inputs are the fifteen acquired `angle_k_*.kmb` circuits and their actual
`submission.npz`; this is not a generated benchmark or an arbitrary-target XOR
oracle. The table digest is
`33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec`.
Every circuit and the audit script are bound in `nonlinear_interfaces.json`.

## Results

| Exact check | Result |
| --- | --- |
| Actual loader transitions | All 15 loaders, all 1,219 addresses in both old/new word contexts: 36,570 trajectories |
| Physical contract | Five seven-bit outputs, unchanged address, clean scratch: pass |
| Measurement phases | All 1,543 distinct HMR record versions have identically zero residual phase coefficients on their complete domains |
| Source CCX products | 3,304 |
| Products in the span of **all** earlier products and initial functions | 0 |
| Initial cache prefixes | 11 prefixes need and use 82 ANDs; four need and use 81 ANDs |
| Total AND count forced by those fixed prefix interfaces | 1,226, attained by the source |
| First phase-free quadratic blocks | No repeated factor modulo constants and Boolean-square identities; no two-to-one same-output reduction |
| New priced gate saving | 0 |

The full loader CCX counts are
`[245, 240, 213, 212, 212, 240, 213, 240, 205, 212, 212, 240, 209, 206, 205]`.
The four 81-AND prefixes belong to batches 1, 5, 7, and 11. The others use 82.
The initial affine function-space dimension is 47 for every loader. The
82-AND prefix ends with dimension 129, and the 81-AND prefix with dimension 128.
The script checks the dimension of the union with the input functions, so the
bound does not assume that the original functions remain linearly recoverable.

The first phase-free block can be only an early portion of a loader with a
sliding cache. In particular, batches 0, 1, 5, 7, and 11 expose 27 products
before their first measurement. The screen does **not** silently treat the rest
of those circuits as a fixed-cache quadratic map. The ten other first blocks
contain 123–131 products. Batch 4 has one pair with the same output mask; its
polarization rank is four, so that pair requires two products in the formal
quadratic model. This is not a claim about arbitrary reachable-domain
resynthesis of that pair using different cached functions.

## The exact lower-bound argument

Let \(D\) be the finite set of promised input states and regard each live bit
as a function \(D\to\mathbb F_2\). Let \(V_0\) be the span of the constant
function and all input bit functions. Follow an XOR/AND program, retaining the
span \(H\) of every function it has ever computed.

* X, CNOT, SWAP, zero initialization, and reset add no new dimension to \(H\).
* A CCX changes a target from \(t\) to \(t+ab\). Both controls and the old
  target belong to \(H\), so this can enlarge \(H\) by at most one dimension.

Consequently, for any specified output or intermediate interface \(I\),

\[
\#\operatorname{AND}\ \ge
\dim\operatorname{span}(V_0\cup I)-\dim V_0.
\]

This elementary finite-function argument gives the attained 81/82 lower
bounds at the actual cache interfaces. It allows additional clean ancillas
and arbitrary affine changes of basis. It does not assume a particular
factorization of the source cache functions.

For the stronger historical observation, take \(I\) to contain every source
CCX product. The audit finds dimension increase 3,304 across the fifteen
separate loaders. Thus an implementation that insists on computing all of
those source product functions cannot beat their total count merely by
retaining historical values or rearranging affine operations.

**These are interface-dependent bounds.** The external contract does not
require the source's cache or its full history. A new algorithm may use a
different nonlinear feature space, avoid the current cache interface, use a
different mixture of products, or leave the XOR/AND model. No global quantum
optimality is inferred. The JSON separately reports the much weaker rank
lower bound obtained from only each loader's final physical interface:
35 for batch 0 and 30 for each other batch, totaling 455. Thus this rank
argument leaves a large gap between the external task and the current
3,304-CCX implementation.

The quadratic screen uses a different, explicitly stronger observation model:
the wires at the beginning of the phase-free block are formal independent
Boolean variables. A product \(u v\) has polarization
\(u v^T+v u^T\), of rank at most two. Constants and diagonal squares only alter
the affine remainder. Hence a same-output pair whose summed polarization has
rank four cannot become one product in that model. The complete actual
reachable-domain audit remains separate from this algebraic screen.

## Why the measurement check covers every branch

All admitted classical data mutations are independent of measurement records.
An HMR of a computational bit function \(f(x)\), with fresh record \(b\),
contributes the phase \((-1)^{b f(x)}\) and resets that wire. A later Z, CZ,
or CCZ conditioned on that record contributes another Boolean function to
its coefficient. Reusing the textual name `b0` creates a fresh version; the
audit retains all previous versions rather than overwriting their phases.

The accumulated phase therefore has the exact form

\[
p_0(x)+\sum_j b_j p_j(x)\pmod 2.
\]

The script checks \(p_0=0\) and every \(p_j=0\) as packed truth tables on
the entire promised domain. Thus it proves the same branch amplitudes and
phases for arbitrary superpositions of the admitted computational inputs,
with the usual uniform HMR outcome factors. It does not infer coherence from
classical output agreement. Conditional data gates and more complicated
record expressions are refused rather than approximated.

## What transfers from the repository mathematics

The useful translation is to acquire the actual observation interface, prove
what a proposed quotient preserves, and determine the cost of that interface.
The following source readings informed this implementation. They are not
claims that a pre-existing Lean theorem already verifies this Python program.

| Repository source read | Exact relevant content | Lawful transfer and boundary |
| --- | --- | --- |
| `formal/SpectralCertificates/Robust.lean` | Rank-one product factorization, path potentials, scalar gap stability | A potential or rank certificate must be built from actual source functions; no imported asymptotic exponent becomes a gate-count bound. |
| `formal/SpectralCertificates/RankOneGraph.lean` | Graph simplification and short attained costs; `actual_lower_iff`, `actual_epigraph`, `source_bounded_iff` | Preserve source acquisition, parent/context labels, and genuinely attainable edges. Independent uncertainty in the theorem is not permission to decorrelate a loader's persistent words. |
| `formal/SpectralCertificates/Interfaces.lean` | `return_factor`, `port_trace`, `probe_postcompose` | An intermediate replacement can compose only when the shared actual probe agrees. Here that probe includes all physical bits and later phase observations. |
| `formal/SpectralCertificates/ProbeModules.lean` | Shared-probe image equality, sum/product congruence, `direct_context_of_words` | Receptor-dependent representation is precise only after the receptor and correlated operator are fixed; rowwise independent witnesses do not define one coherent quantum circuit. |
| `formal/SpectralCertificates/ValuedSeparation.lean` | Scalar-image separation and matrix trace representation | A failed membership can have a concrete separating functional. Exact GF(2) elimination provides the finite Boolean analogue used here; the valued-lattice theorem is not directly instantiated. |
| `formal/SpectralCertificates/HomogeneousOracle.lean` | Explicit rational grid gap, perturbation margin, `homogeneous_oracle` | Numerical near-equality cannot replace an exact discrete separation; source-derived bounds and actual active witnesses matter. This code uses exact GF(2), not floating rank thresholds. |
| `applications/networkx_laplacian/README.md` and `formal/SpectralCertificates/Applications/LaplacianEnergy.lean` | The exact protected energy difference cancels unchanged terms before evaluation | That application succeeds because its consumer observes an energy difference. Chemistry observes words and coherent phases; discarding a product is legitimate only if every protected observation survives. |
| `research/singular_structure_final_v3/THEORY.md` | Positive representations, Schur elimination, involution identities, representation-specific breakers | Search for a different nonlinear representation instead of assuming a local compiler failure is a problem lower bound. Positive/tropical arguments do not automatically transfer to signed complex amplitudes or Boolean cancellation. |
| `research/singular_structure_audit/README.md` | Exact path-surgery admission failure, representation-specific breaker factorization, same-sign-only involution cancellation | Preserve exact admissibility and do not promote heuristic failure to impossibility. These corrections restrict the original monograph's broader statements. |
| `research/singular_structure_final_v3/lean4/SingularStructure/GTH.lean`, `InvolutionCancel.lean`, `MonomialSchur.lean` | One-step protected-response identity, same-sign involution annihilation, determinant factorization with pivot multiplier | A protected quantity may be compressed without retaining all hidden state, but the retained quantity must be the actual consumer's quantity and every prefactor must be accounted for. |
| `math/COMPRESSION.md`, OC.01–07 | Shared probes, provenance, and direct closure conditions | A small module/image does not by itself supply a cheaper coherent implementation. The full source loader must remain the acceptance test. |
| `docs/CONTRACTS.md`, RS/OR/FI entries | Current distinction between principal checked statements, partial results, and source-only claims | Historical file headers and a source monograph are not substitutes for the active proof ledger. No new Lean/kernel build was run in this task. |

Read coverage is explicit: `Robust`, `Interfaces`, `ProbeModules`, the
Laplacian Lean file, the three listed singular Lean files, both singular
documents, and the NetworkX README were read in full. `RankOneGraph` was read
through `path_attained` and through the actual-source lower-bound/epigraph
section, with its remaining declaration inventory inspected.
`ValuedSeparation` was read through the beginning of the probe-image bridge;
`HomogeneousOracle` through `homogeneous_oracle`, with the later declaration
inventory inspected. This is a scoped partition audit, not a claim to have
read every repository file.

## The remaining concrete search target

The source feature caches are already optimal when their exposed state is
fixed. A profitable next search must co-design the cache and the quadratic
output map, or exploit a richer context-dependent map without preserving the
current cache. Its acceptance boundary is clear: preserve both old/new word
contexts, every seven-bit output, clean ancillas, and all record phases.
An apparent cache reduction that merely shifts nonlinear work into the
output stage must be priced over the complete loader.

The rank audit provides an inexpensive rejection test for proposals that
only reuse the original nonlinear vocabulary. It also supplies exact source
cuts and a quadratic extraction screen for a future synthesis search. It
does not produce a candidate circuit, a competition submission, or a new
leaderboard score.

## Reproduce

From the repository root, using the existing competition environment:

```sh
/workspace/scratch/281fe25db30b/kaggle-projects/google-circuits/.venv/bin/python \
  competitions/google-verifiable-quantum-circuit-compilation/latent_structure/chemistry/audit_nonlinear_interfaces.py \
  /workspace/scratch/281fe25db30b/quantum-sota-research/phase/public_cache/dfthcsos \
  --output competitions/google-verifiable-quantum-circuit-compilation/latent_structure/chemistry/nonlinear_interfaces.json
```

Dependencies are NumPy and the installed official Kickmix reader. The report
records their versions, Python, all source digests, the script digest, exact
pivots, output checks, phase checks, and measured audit time. It uses neither
the previous live-wire scanner nor the public monomial-only recovery code.
`math_sources.json` binds the inspected repository sources and records the
explicit full or partial reading coverage separately from execution evidence.
