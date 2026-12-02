# Handoff: receiver-aware DQI phase adapters

## Ready to use

The new source and evidence live entirely in `competitions/google-verifiable-quantum-circuit-compilation/latent_structure/`. Core Lean, original releases, and the `structure_transport` and `gemini_translation` packages are unchanged. The new standalone Lean lemmas and their formal contract ledger are application evidence.

The useful entry point is `dqi/phase32.py::phase_inverse12`. It requires the source-pinned public builder and arithmetic under `src/dqi/pro_q2_897/` at commit `884620713e9a074503f90b4435500b4d941f7817` of [Acceleratorer/quantum-circuit-compilation-clean](https://github.com/Acceleratorer/quantum-circuit-compilation-clean). The loader checks all 67 retained Python/JSON source files in `dqi/upstream_binding.json` before importing them. Upstream files are not patched.

```python
from phase32 import phase_inverse12
phase_inverse12(builder, x12, coefficient12, zero_mask=optional_classical_bit)
```

Contract: the 12 input qubits `x12` and all coefficient bits/wires are restored; private state is clean; the phase is `L · inv0(x)` in the exact public external basis (modulus `0x1053`), plus `zero_mask * [x=0]` when requested. Coefficients are either 12 classical bits or 12 quantum wires. The optional zero-mask coefficient is classical. The classical variant uses 32 Toffoli-like gates and 21 private qubits; the quantum variant uses 62 and the same private width. Both produce 21 raw HMR outcomes. Do not transplant the internal six-bit output as a general inverse: its value at zero is intentionally changed.

The old 34/64 interfaces and the new 32/62 interfaces are checked on the complete field domain and all measurement records. The independent checker also verifies arbitrary unclamped classical coefficients and the optional zero bit, including restoration.

| Snapshot | SHA-256 |
|---|---|
| `dqi/evidence/phase32.kmx` | `dfaa58785e166505d516e6f76b8fdad3767d57cfbfecb95015bbc1f5bac45821` |
| `dqi/evidence/phase62_quantum.kmx` | `c2df368710b251cbe841e4884ae6c7afa7649473782dd88a7f77a9b9aa1fe96d` |
| `dqi/evidence/phase32_classical_inputs.kmx` | `4295d48a4fe9943d575ec7f009e3acddb0bd213c448bd0ebc3fbadd5786bba2e` |
| `dqi/evidence/phase32_classical_inputs_zero.kmx` | `fb719ff8b48f04bc5cc81b9151fff7bcd94160c8569e80bd462acbfa5b8653e3` |

## Complete 897Q source integration already run

`dqi/integrate_897.py` builds the pinned baseline or injects the adapter into the older phase interface in the current Python process. Baseline reproduction is byte-for-byte identical to the public binary. There are 38 classical calls, including 36 optional-zero calls and no quantum64 calls. Existing held-zero-flag17 kernels remain as they were.

| Build | Qubits | Static Toffoli-like count | Binary SHA-256 |
|---|---:|---:|---|
| Reproduced baseline | 897 | 454477 | `b3354f60e459dcebe67910363e96498f8bb0aa7f699bc016ef962015c3732fd6` |
| Adapted | 897 | 454401 | `67c2b2caffee1fea233c47453c7661fa9d92c03cffd574fbd6e459d4465ca979` |

The adapted build adds 9,318 instructions. Four valid syndrome/error cases of weights 0, 1, 2 and 31 passed in both binaries. See the two `decoder897_*.build.json` receipts and `decoder_integration_check.json`. The large binary outputs are ignored because the driver regenerates them; do not add them to Git. These builds do not establish a mean-executed-cost change or an official score.

Reproduce with the competition environment, from `latent_structure/dqi`, and output paths that do not already exist:

```bash
python integrate_897.py --mode baseline --output evidence/decoder897_baseline.kmb --upstream-root /path/to/pro_q2_897
python integrate_897.py --mode adapted --output evidence/decoder897_phase32.kmb --upstream-root /path/to/pro_q2_897
python check_decoder_integration.py
```

## First unresolved integration step

Use the already downloaded organizer data and the current team/source artifacts in the other workspace. Establish whether the actual current 900Q decoder exposes any same-contract 34/64 calls. A count of zero means there is no direct gain from this adapter on that artifact. A compiled binary cannot be assumed to contain the same source blocks. Preserve source licenses and attribution when acquiring source.

For actual compatible calls, regenerate both baseline and candidate under one source revision, check the full boundary contract and run the official verifier with the same settings. Retain circuit hash, verifier revision, salts, shots, failure confidence bound, mean Toffolis, qubits and resulting cost. Only then does this become a competition candidate. No new download or Kaggle login is required to use the artifacts already held by the other agent.

## Where to spend the next search budget

1. **DQI:** synthesize the inverse *through its receiver*. The scalar zero-completion family has 64 possibilities; cost includes the coupled phase repair. The existing 18-AND DAG and zero relation are upstream prior work. The present adapter supplies a complete successful certificate for one completion. Direct inversionless/projective decoding is already present in the public source, so merely proposing it is not a new algorithm.
2. **Chemistry:** co-design nonlinear cache features and their output map. The same cache interfaces already attain the AND-rank lower bound. The exact covariance floor leaves at most 0.00714% two-body normalization reduction under fixed covariance, even allowing arbitrary column counts. Meaningful normalization improvement needs a valid broader refit; meaningful gate improvement needs a changed internal representation.
3. **Inverse square root:** change several nonlinear features or the approximation/phase representation together. All 1,716 active paid instructions have exact witnesses against the audited local free grammars; this does not rule out broader synthesis. Reuse the all-domain and all-record checker as the acceptance boundary.

The retained failures are specific predicates, not claims that the wider problems are solved. Their purpose is to prevent another agent from repeating the same closed subproblem and to state the exact freedom a new candidate must exploit.

## Evidence entry points

- `verify_package.py`: file inventory and receipt/source coherence; run before experiments if checking frozen evidence.
- `independent/check_phase_adapter.py`: standard-library exact checker for nine serialized components, including five refusal controls.
- `LatentCompilation.lean`, `formal_contract.json`, `formal_evidence/`: universal mathematical bridge and executed kernel evidence.
- `gauge/covariance_floor.py`: exact dyadic arithmetic on the actual retained coefficient file.
- `chemistry/nonlinear_interfaces.json`: all 15 actual loader interfaces and rank witnesses.
- `invsqrt/record_branch.witnesses.json` and its checker: all 1,716 local countercertificates.
- `INDEPENDENT_REVIEW.md`: separate reviewer assessment and integration addendum.

The three subdirectory reading maps give exact repository source bindings and read scopes. Current core status is in `docs/CONTRACTS.md`; older prose labeling CO.04 or IG.10 unformalized is stale relative to that index. IG.05–IG.08 remain source-only in the current catalog. The application must not promote a source-only statement or confuse a reviewed supporting Lean lemma with the full principal theorem.
