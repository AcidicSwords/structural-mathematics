# Continuing the actual competition search

The Gemini proposal has now been checked against the current artifact hashes.
Read `README.md` and the per-component notes before reusing a quoted gain.
No component was promoted as a better scored submission in this package.

## Inputs and commands

| Task | Actual pinned source | New reusable entry point |
| --- | --- | --- |
| Inverse | `../structure_transport/reference_inputs/invsqrt.kmb`, SHA `4c903fac…`, 36 qubits | `invsqrt/certify_rotation_obstructions.py`; witnesses in `rotation_witnesses.json` |
| DQI component | `../structure_transport/portfolio/dqi_inverse_phase34.kmx`, SHA `ec330a55…` | `dqi/scan_nonlinear_deletion.py`; 34 exact separating witnesses |
| Chemistry | `../structure_transport/reference_inputs/chemistry_source.zip`, NPZ SHA `33cf4f88…` | `chemistry/covariance_certificate.py`; `gauge/certify_pair_gauge.py` |
| Actual loader context | Same source ZIP, all 15 KMBs | `chemistry/audit_loader_context.py`, explicit seven-bit adapter to pinned public source |

Full hashes and source bindings are in the receipts. All supplied algebra
checkers fail on a mismatched pinned source instead of transferring old
evidence implicitly.

For a compact independent inverse replay, run
`python invsqrt/independent_rotation_audit.py --output /tmp/inverse_audit.json`.
It uses a separate scalar interpreter, checks all 133 witness inputs and all
33 relations, and does not need the large discovery cache or SciPy.

## The next experiments that are still open

1. **Inverse: change the Boolean phase representation.** The current 33-site
   observation language cannot lose a site, or replace it by a Clifford/T
   angle, by retuning the surviving angles.
   A new computation, shared feature, phase location or complete arithmetic
   schedule is needed. Use the corrected quadratic bias formula and relative
   acceptance intervals when deriving it. Run the existing full-domain,
   all-record certificate on an actual emitted circuit before pricing it.
2. **DQI: synthesize a new nonlinear DAG jointly with the character.** The
   tower/trace identity is exact, but the current source multiplication and
   inverse-phase baselines are stronger than Gemini's. One-AND deletion plus
   all forward Z/CZ readout fails for each gate of the retained 34-Toffoli
   component. A replacement must leave this tested family: change products,
   exploit an actual caller promise, or use a different coupled phase schedule.
   Include measurement repair and live-space accounting. The current compiled
   900-qubit decoder is not the same source as this older component.
3. **Chemistry: preserve full chained-word contexts in the nonlinear planner.**
   The public recovery grammar fails on every current loader because its
   product controls retain additional incoming-word atoms. Enlarge that
   grammar to the actual two promised transitions, with exact source/candidate
   phase and output checks on both. The previous package supplies those
   native workload checks. Do not replace the actual interface by a generic
   arbitrary-target XOR table.
4. **Chemistry normalization: search beyond one column pair.** Every single
   pair rotation at this source saves at most 2^-40 in Lambda. Multi-column
   changes or constrained refits remain possible. The serialized coefficient
   covariance checker gives exact equality or rational outward perturbation
   bounds; it does not replace raw-integral or eigenvector-matching checks.
   The host's raw target integrals and official verifiers are already in the
   other agent's workspace, not this checkout.

The discrete angle-word and continuous weight searches can be coupled, but
their two interfaces must be rechecked together. Existing top-bit patterns
are not all harmless gauges: the attempted canonicalization changes 760
physical projectors. The valid low-address cached monomials are observed
relations, not permission to erase arbitrary word information.

## Do not transfer these claims beyond their scope

- A finite field identity is not a clean reversible resource count.
- A forward multiplication count is not an arbitrary-target oracle count.
- A source-specific nonmembership witness is not a universal Toffoli bound.
- A two-body NNLS optimum need not meet the one-body and SOS-gap constraints.
- A tolerance ball is not a transitive equivalence relation.
- A callback/planner refusing an unsupported context is not a proof of
  optimality for that context.
- A changed artifact hash can change sampled verifier outcomes. Do not
  attribute such a change to a systematic algorithmic improvement.

The user wants a competitive accepted circuit. Preserve these certificates as
search constraints, and assess the next emitted candidate by complete priced
resources and the organizer's unchanged verifier.
