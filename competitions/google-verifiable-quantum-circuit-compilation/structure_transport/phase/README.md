# Current inverse-square-root phase transport research

## Concrete outcome

The current public inverse-square-root circuit was downloaded, identified by
its full hash, and checked on every legal input and every measurement outcome.
One accepted cleanup deletes **707 inactive instructions** and shrinks the
binary from **301,473 to 295,862 bytes**. It preserves 36 qubits and the exact
expected executed gate counts: **1,433.75 Toffoli-like gates, 4.5 T-like gates,
and 33 arbitrary Z rotations**.

This is a code-size improvement. **No quantum resource reduction, official
score improvement, or match to the current top leaderboard is established.**
The phase-transport searches below retain their negative results and concrete
counterexamples rather than treating sampled fits as valid optimizations.

Accepted output:

`../outputs/invsqrt_dead_guard_cleanup.kmb` in the integrated repository.

SHA-256:

`a0e515a0c407ee16a6138b18d79d415cf47b1cad6fcf3e6a7b8816a94184bed7`

The accompanying JSON includes the complete functional certificate, all removed
source indices, operation counts, and exact expected-cost comparison. The
certificate covers all 3,133,452 inputs and all 2^1560 padded record assignments
of the resulting circuit. The 49 removed HMR sites were inactive, so eliminating
their unused padding variables does not remove any physical measurement branch.

## Actual source, not the notebook title

The supplied Apex notebook copies its inverse-square-root circuit from the
public `ozertuu/quantum-sim-linalg-cache` dataset. It contains no generator or
embedded circuit. Its executable cells verify chemistry; inverse-square-root
and DQI costs are Markdown claims. It checks the inverse-square-root file only
by the eight-character prefix `4c903fac`.

The public dataset's ordinary file-list and file-download APIs returned HTTP
200. Only the inverse-square-root file and sixteen chemistry members were
downloaded; the approximately 1 GB DQI file was not downloaded. Dataset metadata
identifies version 79, updated on December 2, 2026. Full download hashes and
metadata responses are retained.

Actual baseline:

`../reference_inputs/invsqrt.kmb` in the integrated repository (original
download location: `public_cache/invsqrt.kmb`).

SHA-256:

`4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09`

The binary has **36 qubits**, despite the supplied notebook's stale 37-qubit
description. Its metadata correctly calls it 36 qubits. It has 35,503 canonical
lines, 1,764 static Toffoli-like instructions, 1,609 syntactic HMR sites and
2,125 classical bits. The immutable baseline certificate passes all 3,133,452
inputs and all 2^1609 padded raw outcome assignments in 11.41 seconds on this
machine. The worst error/tolerance diagnostic is 0.9988234117627144 at x=484;
acceptance uses exact integer inequalities, not that floating diagnostic.

The requested Elias deferred-phase notebook could not be obtained: its ordinary
public page returned 404 and the normal anonymous kernel-pull API returned 403
with `kernels.get` denied. No alternate-account or access-control workaround was
attempted. No claim here describes its unavailable source code.

## Mathematical mechanism and tested extension

An X-basis measurement and reset of a computed bit f(x) has branch action

    |x>|f(x)>  ->  2^(-1/2) (-1)^(m f(x)) |x>|0>.

Thus erasing the quantum value leaves a record-weighted phase obligation. If a
later circuit cut naturally exposes the same Boolean function, a phase gate
there can discharge the obligation. The original classical record must remain
available; the correction cannot be moved before that record exists.

More generally, let q_t(x,r) be the actual live quantum-bit functions at time t.
A lawful temporal replacement asks whether the debt can be expressed as a sum
of inexpensive observations g_j(q_tj(x,r)), at their actual times of availability,
with the required recorded guards. Equality is required on the entire reachable
input/record domain. A sum of functions from different cuts need not be cheaply
expressible in the independent variables of one cut. This is the concrete
representation change tested here.

Deferred repair itself is established prior art. Relevant primary sources are
the public design-pattern discussion at
<https://almond.org/writing/quantum-circuit-design-patterns-1>, the public
`manwithacat/vqcc-tools` phase/measure-first tools, and the relational
phase-folding work linked by the sibling mathematical analysis. No novelty
claim is made for the general principle.

### Region discovery and temporal observations

`discover_balanced_repairs.py` finds balanced regions in the actual 36-qubit
circuit. A proposal requires identical quantum polynomials at entry and exit
on sampled actual inputs, for every measurement record; sign-only recorded
phase change; factorization through a saved guard; and dead or dominatingly
overwritten classical outputs. Deterministic phase is not supplied by this
proposal trace, so final complete phase verification remains mandatory.

On 2,048 actual inputs, the discovery pass produced 264 region proposals from
496 conditional CCX starts. Some regions contain two, three, or four paid gates.
The regions overlap and nest; their count cannot be added as independent savings.

`scan_balanced_temporal.py` checked 27,324 later single-wire and 733,007 later
pair-product observations. It allows record-dependent observations that already
encode the whole phase debt, as well as deterministic observations under the
saved original guard. Five single-CZ proposals were found near the final
normalization cleanup. **Every one failed the complete-domain certificate at
the legal input x=2**, with a nonzero measurement-record phase coefficient.
The failing edits and exact refusal receipts are retained; their binary outputs
are reproducible from the emitter and are omitted from the package.

### Collective cancellation

`collective_phase_cancellation.py` constructs the actual sampled record-phase
coefficient columns modulo record-only phase constants. There are 264 columns,
rank 149, and a 115-dimensional kernel. A bounded search through 20,000
combinations of up to three kernel generators found no relation whose selected
source intervals are disjoint. The observed relations involve overlapping or
nested regions. This is not an exhaustion of the full kernel and does not rule
out a different temporal or Clifford representation.

### Extracting classical quantum controls

`extract_classical_controls.py` tests whether a quantum control, under its actual
classical guard, is independent of the data input. It then solves for that
function as an XOR of currently live classical bits, modulo the original guard.
Such a control can lawfully turn CCX into classically controlled CX, CCZ into
classically controlled CZ, or CSWAP into classically controlled SWAP.

The trace used 6,216 actual inputs, including every x from 1 through 4,096 and
normalization boundaries. Among 1,764 paid instructions, it found 48 removable
ones, all with identically false classical guards. No active gate had the
required classical-control property on that input set. The 48-gate cleanup
passed complete verification, but saved no expected executed Toffolis.

`prune_false_guards.py` extends that accepted cleanup to every opcode with a
provably false classical guard, then removes empty condition scopes. It deletes
707 canonical lines: 47 CCX, one CCZ, 140 CX, 55 CZ, 51 Z, two X, 49 HMR,
74 classical inversions, and 144 matching pairs of condition markers. The final
artifact passes complete verification and exact expected-cost equality.

## Reproduction and portability

Use the Python 3.12 environment and hashed requirements of the frozen verifier
package. This directory depends on that package and the sibling `math/` trace
module. When relocated into a repository, set:

```bash
export VQCC_RESEARCH_ROOT=/absolute/path/to/frozen/quantum-research
export VQCC_TRACE_ROOT=/absolute/path/to/structure_transport/math
```

The first directory must contain `certify_invsqrt.py`, `math_bridge/`, and
`invsqrt/`. The second must contain `record_trace.py`. Defaults detect the
integrated sibling `contextual_compilation/` or the original workspace layout.
The commands below write fresh reproduction files and preserve frozen receipts.
Run them from the integrated `structure_transport/phase/` directory:

```bash
mkdir -p reproduced
python discover_balanced_repairs.py ../reference_inputs/invsqrt.kmb --output reproduced/regions.json
python scan_balanced_temporal.py ../reference_inputs/invsqrt.kmb reproduced/regions.json --output reproduced/proposals.json
python emit_single_feature_candidate.py ../reference_inputs/invsqrt.kmb reproduced/proposals.json --number 0 --output-prefix reproduced/rejected_single_00
python collective_phase_cancellation.py reproduced/regions.json --output reproduced/collective.json
python extract_classical_controls.py ../reference_inputs/invsqrt.kmb --output-directory reproduced/classical_control --rounds 3
python exact_record_gate_cost.py ../reference_inputs/invsqrt.kmb --output reproduced/gate_cost.json
python prune_false_guards.py ../reference_inputs/invsqrt.kmb --output-prefix reproduced/invsqrt_dead_guard_cleanup
```

For the original scratch layout, substitute `public_cache/invsqrt.kmb` as the
input. Source snapshots preserve the exact versions used for earlier receipts
before the portability-only import refactor.

The exact gate counter evaluates correlated classical guards over independent
padded HMR outcomes. It reports rational expected counts, not Monte Carlo means.
Its largest guard support for this circuit is four record variables. It does
not compute rotation-synthesis cost or an official competition score.

The integrated-path reproduction was executed without environment overrides:

```bash
python prune_false_guards.py ../reference_inputs/invsqrt.kmb --output-prefix evidence/relocated_cleanup
```

It regenerated the accepted binary byte for byte and passed the full certificate
in 11.49 seconds; the pass including both exact expected-cost calculations took
13.72 seconds. The receipt is `evidence/relocated_cleanup.json`. Its duplicate
binary and text export are omitted: the identical accepted binary is already
present in `../outputs/`. `evidence/portable_runtime_check.json` records this
binding, and `phase_package_manifest.json` binds the final phase sources,
documentation, evidence and accepted output by SHA-256. Reproduction times are
measurements of this local run, not a promised runtime on other hardware.

## Package boundaries

Keep the current source binary, full baseline certificate, source metadata and
lineage notice; the accepted cleanup and its receipt; the new source scripts;
proposal/counterexample JSON; and the exact executed-source snapshots. The
sixteen chemistry files are separate inputs for the root agent's chemistry
work. Do not include old 44-qubit exploratory inputs, caches, the public-source
download directory, or bulky superseded/rejected circuit binaries. The original
shared project and the frozen verifier sources were not modified.
