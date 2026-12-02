# DQI transfer: inspected mathematics and exact scope

This is the FI/OC/operator/Hankel partition of the repository review. It records what was used to find the concrete 32/62T component. It does not claim that every theorem in the whole repository was reread by this agent, or that reading a Lean file constitutes a new kernel replay. The parent task independently handles the remaining theorem families and formal replay.

The current status catalog `docs/CONTRACTS.md` was read for FI.01–FI.08 and OC.01–OC.07. Some older research manuscripts still describe their Lean starters as uncompiled; the current contract catalog and actual declarations distinguish those historical statements from checked components.

## Interface and compression families

| Sources inspected | Exact declarations or mathematical contract | Hypotheses and transfer boundary |
|---|---|---|
| `math/INTERFACES.md`; `formal/SpectralCertificates/Interfaces.lean` | `return_factor`, `port_trace`, `probe_postcompose` | Compatible finite matrices over a commutative ring; multiplication association and cyclic trace. Preserving a probe permits postcomposition, but does not permit changing a correlated nonlinear input arbitrarily. |
| `formal/SpectralCertificates/MarkedReturns.lean` | `exactSet_succ`, `marked_word_module`, `all_word_module` | Actual tagged words, common factor `B`, whole matrices `C_j`, commutative scalar ring. Positive marked count factors through the return operator space. It preserves additive spans of actual word values, not individual words with fabricated independent rows. |
| `formal/SpectralCertificates/OperatorProduct.lean` | `spanProduct_map₂`, `spanProduct_span`, `spanProduct_assoc`, `spanProduct_iSup_*`, `spanProduct_square` | Submodule products are linear spans of actual matrix products. This legitimizes algebraic span composition only under the stated independent choices. |
| `formal/SpectralCertificates/Compression.lean` | `ProbeEquiv`, `product_forward`, `product_equiv`, `nonzero_convolution` | For every probe `X`, the two operator sets have equal attainable `XA` images; witness `A` is a single whole operator. Product equivalence concerns independent choices per occurrence. It is not pointwise equality of a fixed nonlinear map. |
| `formal/SpectralCertificates/ProbeModules.lean` | `ModuleProbeEquiv`, `probeEquiv_iff_map_eq`, `probeEquiv_spanProduct`, `probeHull`, `probeHull_equiv`, `direct_context_of_words` | Candidate spans and all relevant transition images must be inside the observational hull. A single output coincidence does not imply future closure. This motivated checking every measurement debt, not only final requested phase. |
| `formal/SpectralCertificates/MatrixRankTests.lean` | `rank_le_iff_factor`, `zero_probe_rank_test`, `mem_probeHull_iff_rank_trace`, `probeEquiv_iff_rank_trace_images` | Field factorization for rank bounds; PID/fraction-field and finite-generation hypotheses for integral source lattices. Rank-bounded trace tests describe observational equivalence; they do not bound the nonlinear multiplication count of an arbitrary arithmetic circuit. |
| `math/COMPRESSION.md`; `formal/SpectralCertificates/NormalizedDirections.lean` | `probeEquiv_iff_avoids`, `lift_subspace`, `generator_budget_iff`, `inside_optimum`, `ambient_residue_counterexample` | Finite free coefficient module over a PID valuation ring. Optimality is the number of generators among equivalent modules with the stated probes, not the least number of Toffoli gates. Intrinsic normalized residues must be retained; ambient reduction can lose valuation information. |
| `formal/SpectralCertificates/FiniteFieldProbes.lean` | `zero_of_vanish`, `moore_bijective`, `shared_interpolation`, `dimension_lower`, `optimal_alphabet` | Finite field; extension degree and `0<k≤min(a,b)` for the optimal alphabet; dimension `k*max(a,b)`. Shared interpolation gives a coefficient choice fitting a specified joint probe. The coefficient may depend on that probe, so it cannot silently replace one fixed quantum function on all inputs. |
| `formal/SpectralCertificates/ResidueLifting.lean` | `rank_specialization_le_fraction`, `lift_rank_test`, `normalize_rank_test`, `probeEquiv_full_iff_residue`, `one_witness_all_precisions` | Surjective reduction, field/fraction-field maps, PID valuation ring where required. Lifting actual rectangular factors preserves a true rank bound. Vanishing determinants over a residue ring alone is insufficient; the `2I` modulo4 breaker was retained as a boundary. |
| `formal/SpectralCertificates/StressAlphabet.lean` | `generator_lower`, `rejects_larger_probe`, `optimal_lifted_alphabet`, `affine_probe`, `word_probe`, `language_spans`, `word_rank_trace`, `tagged_stress_minimum` | Finite residue field for optimal construction; independent occurrence-by-occurrence source choices; normalized parent tags; one common matrix witness for all probe rows. A smaller single-probe alphabet need not serve a larger simultaneous probe. |
| `formal/ReplayCompression.lean` | `fixture_bases`, `fixture_directions`, `fixture_minimum`, `fixture_hull` | Reads one concrete binary anisotropic fixture, checks its actual factor tests and finite minimum. This is an exact small-source demonstration, not a general efficient optimizer for arbitrary rank-deficient lattices. |

OC.04–05's full-rank sandwich `pi^e V ⊆ M ⊆ V` and finite factor enumeration were read. Their resource cap is not a mathematical negative result. OC.06's valued-field decidability is not a practical circuit optimizer. OC.07's anti-diagonal rank-one construction and all-prime determinantal obstruction concern uniform stress alphabets, not a new field-multiplication circuit rank theorem. None is used as an unproved shortcut in the DQI adapter.

## Hankel, reconstruction and spectral families

| Sources inspected | Exact declarations or content | Relevance and non-transfer |
|---|---|---|
| `formal/SpectralCertificates/HankelRealization.lean` | `reachable_image`, `canonical_exact`, `canonical_generated`, `universal_quotient`, `minimal_dimension`, `pairing_realizes_rows`, `rational_hankel_rank`, `integer_matrix_rank`, `global_horizon`, `smith_modular_count`, `modular_hankel_count` | The intrinsic state is complete suffix behavior of reachable additive states. A generated linear realization maps onto the Hankel row space; observability makes the map injective. Field minimality is linear dimension, not minimal nonlinear machine or quantum gate count. Integer modular image cardinality counts additive states, not necessarily the actual word orbit. The unreachable-observable and `2e1,3e1,e2` basis counterexamples were read. |
| `formal/SpectralCertificates/BoundedOrbitLattice.lean` | `invariant`, `clearing_scalar`, `finite_free`, `exists_short_basis`, `short_pairing_minimum`, `bounded_iff_finite`, `identity_seed_rank`, `bounded_iff_short_closure` | Additive valuation, bounded actual chronological row orbit, positive-valued field unit, PID valuation ring, finite seeds/letters where stated. Short actual-word generation follows from those hypotheses. No claim that a finite handful of quantum input samples implies all-input circuit correctness. |
| `research/relational_reconstruction/math/THEORY.md`, RR.01–RR.09 | Reachable-observable integral image; contextual defect ideals; finite Boolean interaction degree; all-precision collapse; exact valuation slopes; finite-residue affine periodicity; nilpotent aggregate permutation charts; joint rate region | The useful discipline is to identify exactly which observations make two states equivalent, then verify closure under legal suffixes. The signed-cancellation, word-orbit versus module, explicit-input versus succinct-circuit, and real-magnitude versus valuation boundaries were read. The DQI change uses a reachable annihilator identity, not a claim that RR polynomial acquisition applies to arbitrary inverse circuits. |
| `research/spectral_certificates/math/THEORY.md`, especially SC.01–SC.04 and SC.07–SC.10 | Finite lattice horizon; critical spectral certificate; actual attaining words; trace failure in small characteristic; minimal observable rate; lasso witness; certified perturbation transfer | A checked certificate can be independent of the acquisition heuristic. Small-characteristic trace blindness is a direct warning against an incomplete receptor. HMR record phases are additional protected observations and must remain in the verification contract. |
| `examples/compiler/shared_probe.json` | Two-dimensional actual compiler example with one shared output probe and coupled uncertainty rows | Concrete source-shaped demonstration of the simultaneous-probe contract. It supplies no numerical Toffoli bound. |
| `research/relational_reconstruction/evidence/benchmark.json`; `research/spectral_certificates/evidence/benchmark.json` | Existing exact arithmetic timings and demonstrations | Read as measurements of their stated workloads, including conditional gains and slower small cases. None is transplanted as a predicted quantum speedup. |

## The completed transfer

For this DQI component, fix each reachable input `x` and its norm `D=N(x)`. The final arithmetic consumer is the GF(2)-linear map in the intermediate scalar

\[
C_x(y)=((a+b)+bt)y.
\]

The change of intermediate value is

\[
\delta(x)=c\,[N(x)=0],\qquad c=1+u^2+u^4+u^5\in\mathbf F_{64}.
\]

The actual reachability law is `N(x)=0 iff x=0`. Therefore `C_x(delta(x))=0` on the whole source domain. Applying any classical or quantum coefficient parity to the equal consumer values preserves the desired phase. The phase map itself is exponentiation into complex signs; no claim that that exponentiation is a linear map is needed.

The circuit realization closes the second obligation: HMR cleanup is regenerated from the changed scalar expressions. Both original scalar value and changed scalar value are evaluated independently at all 64 inputs; the final serialized channel is verified for all 4096 inputs, all 4096 quantum coefficient values, and all measurement records. This is the measurable manifestation of the repository's observational quotient idea.

No FI/OC theorem is claimed to directly imply optimality or the count32. The achieved count comes from the explicit public18-AND DAG, one exact zero-indicator elimination, and exact circuit resource accounting.

## Concrete next research direction

The contextual consumer is indifferent to **every** choice of the scalar inverse's value at zero, not just the discovered bitmask53. The admissible scalar completion family is

\[
h_c(D)=\operatorname{inv0}(D)+c[D=0],\qquad c\in\mathbf F_{64}.
\]

There are exactly 64 complete truth-table targets. Search nonlinear straight-line programs jointly over these 64 targets, allowing a changed DAG and its cheap HMR cleanup, rather than attempting only single-gate deletion from the old fixed inverse representation. A candidate below 17 ANDs for this complete family would improve the current 32T outer phase. It must still fit the live-prefix workspace and make every retired predicate's measurement phase computable at the claimed cost. This is a finite, source-bound synthesis problem with the exact consumer relation already established; no improvement below 32 is asserted here.
