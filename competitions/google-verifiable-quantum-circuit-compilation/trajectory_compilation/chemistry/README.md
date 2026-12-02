# Chemistry trajectory and nonlinear-basis compilation

## Result

The complete candidate in this directory **passes all 78,016 organizer shots but does not lower the chemistry price**. Its six changed loaders use a genuinely different nonlinear product basis. The resulting resource count remains **405 qubits and 12,872 Toffolis**, including **3,225 forward ANGLE Toffolis**, and the full chemistry cost remains **244,313,545.68935588**. The retained v6 component remains the submission baseline. [Build receipt](interface_build.json) · [Unmodified official verifier result](exchanged_official.json)

The emitted family has 503,927 operations, compared with 465,523 for the retained source, because the new affine emitter has not been optimized for Clifford count. It is a checked substrate for changed-basis experiments, not a performance improvement.

## Source and receiver

These computations use the **actual decoded 1,219-by-75 integer word table**, not the stale word array in the public parameter archive. Its recovered NPZ SHA-256 is `c44af2a777e75f3b282d1308f89c96e23cb7b7ff053491a6f6fe18c4ab85746a`; the little-endian int64 word array has SHA-256 `54ba0f233dcad63ec8da95f476bd675a96157f04b768b5f5b6a28562462f7205`. The complete v6 factorization archive is unchanged, SHA-256 `1e31f586e825a5b489ff681e4a1f1e54de24d98b9a11bc1cb78b102f8ad16adc`.

The receiver has 11 selection wires, five disjoint seven-bit word registers, and a 128-qubit ANGLE cap. Each warm loader must transform the previous five words into the current five words and must implement the reverse transition on its second incoming context. Selection is unchanged, all scratch returns to zero, and all measurement phases must cancel. These conditions are checked independently of the organizer's sampled measurement records. The source geometry is **R=9, B=127, C=45**, and its priced heuristic contribution is 6,422 Toffolis.

Reproduction uses official Python 3.13 and Kickmix 0.1, whose binary SHA-256 is `c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e`. The full host invocation is:

```sh
PYTHONPATH=/host/kickmix:/host/verifiers OPENBLAS_NUM_THREADS=1 \
  python3.13 /host/verifiers/dfthcsos/verify.py exchanged \
  --salt trajectory-chemistry-product-quotient-2026-12-02
```

## Exact representation and changed-product compiler

For a fixed warm loader, let `F` be the span of the actual stable functions available on the wire interface before terminal output products. On the ten fixed-interface loaders it has dimension **99**: 17 free directions (constant, address, and carried Gray-cache functions) plus 82 generated independent directions. This proves that generating this particular interface requires at least 82 paid directions in an XOR–AND circuit. It does **not** lower-bound a compiler with another interface or another nonlinear trajectory. [Exact inventory](trajectory_inventory.json) · [Inspector](inspect_trajectories.py)

The terminal words have the form

```text
output_delta(a) = affine(F(a)) XOR sum_i output_mask_i * (left_i(F(a)) AND right_i(F(a))).
```

The complete output masks are extracted by propagating every product through the rest of the actual circuit. A new product is admissible in the tested quotient when its truth table on every address differs from a combination of old products by an available affine function. The two-product search checks all 35 rank-two wedges in the span of each pair's four old controls. Across the ten loaders it checks **71,562 product pairs and 2,504,670 wedges**. Six loaders admit a changed factorization of their last product pair; all six pairs have different complete output masks, and no connected zero-output dependency deletes a paid product. [Search and exact identities](product_quotient.py) · [Audit](product_quotient_audit.json)

This finite search is not exhaustive over all factors in the 99-dimensional interface, and does not exclude decompositions containing new intermediate functions outside the old product span.

`compile_interface.py` consumes the changed factorization, solves all 30 lower binary output planes in its new basis, emits the actual CNOT/CCX network, and regenerates measurement cleanup from the prefix. Each erased AND target is checked exactly to equal the product of its two surviving controls on **both** incoming word contexts. Consequently the HMR kickback and its conditioned CZ correction cancel for every measurement outcome. The emitter then verifies all outputs, selection, and scratch on both full 1,219-address trajectories. The full official verification also passes. [Compiler](compile_interface.py)

Reproduction, using the paths corresponding to the retained source:

```sh
python3.13 product_quotient.py --source rebuilt-v6/dfthcsos \
  --actual recovered_source.npz --runtime /host/kickmix --output product_quotient_audit.json
python3.13 compile_interface.py --source rebuilt-v6/dfthcsos \
  --actual recovered_source.npz --runtime /host/kickmix --verifiers /host/verifiers \
  --exchange-audit product_quotient_audit.json --destination exchanged \
  --receipt interface_build.json
```

## Two further structural tests

### Using the incoming words as information

The retained source's paid controls are identical between its forward and reverse incoming contexts. It does not use the 30 lower, context-dependent incoming word bits as nonlinear information. We therefore measured the quadratic closure of all live input functions on the **2,438-point two-context domain**. For actual batch 2, all 30 target update planes enter that closure after 35 source-generated predicates, compared with 75 in the address/cache-only model.

This is an information result, not a cheap synthesis. The straightforward independent-plane quadratic factorization uses **1,013 terminal products**, compared with 123 in the retained loader, before solving its liveness and cleanup costs. We did not compile or claim a saving from this representation. [Probe](context_quadratic.py) · [Exact ranks and upper bounds](context_quadratic_audit.json)

### Coupled multioutput phase decomposition

We also translated the actual batch-2 terminal block to its commutative quadratic tensor

```text
sum_i (a_i wedge b_i) tensor output_mask_i.
```

This retains coupling between all outputs, allows nonlinear factors to change together, and drops only free affine/square terms. We used the authors' published **Polytof COMM** optimizer, pinned to tree `0dcac107d15adc34dc646242d222f21ae7d32699`, with 98 nonconstant interface coordinates and 35 final output bits. The complete input tensor has 71,337 nonzero coefficients; its source decomposition has 123 products.

Two bounded source-seeded runs each performed 3,200,000 flips with plus transitions enabled, at most 32 completed walks of 100,000 flips each. Both retained **123 products**. The second run binds the final adapter after a reporting-only edit. The optimizer's attempt counter reports 33 because its stopping counter advances once past the completed-work limit. Independent Python code checks the formal tensor equality and verifies the affine correction on every actual address. This is a bounded heuristic result, not an optimality certificate. [Adapter](coupled_phase.py) · [Receipt](coupled_phase_audit.json) · [Final optimizer log](coupled_phase_optimizer.log) · [First optimizer log](coupled_phase_initial_optimizer.log) · [Pinned source manifest](polytof_source_manifest.json)

Polytof and its algorithms are prior work by Khoruzhii, Gelß, and Pokutta: [paper](https://arxiv.org/abs/2602.15285), [authors' implementation](https://github.com/ZIB-IOL/polytof). The local adapter and source-bound workload checks are this experiment's contribution. The optimizer is downloaded outside the repository; its 29 required files are bound to exact upstream Git blob hashes and local SHA-256 values in the manifest. No new tensor-rank algorithm is claimed.

## Cost boundary for another interface

With the retained factorization and seven-bit rotations, changing the batch size `J` gives modeled whole-chemistry width `370 + 7J` while the preparation temporary width continues to dominate. Therefore merely reducing the number of loaders is insufficient: the paid cost of generating and clearing a new interface matters.

| Batch J | Whole priced qubits | Maximum forward ANGLE Toffolis to improve retained price |
| --- | ---: | ---: |
| 5 | 405 | 3,224 |
| 6 | 412 | 3,115 |
| 8 | 426 | 2,907 |
| 10 | 440 | 2,713 |
| 15 | 475 | 2,276 |

The strict thresholds use `Q * (6422 + 2 * forward_ANGLE)` at unchanged physical normalization; a new family must also meet the 128-qubit cap, word/phase contracts, and full Hamiltonian accuracy checks. None of the experiments here establishes a cheaper complete family or a global lower bound.
