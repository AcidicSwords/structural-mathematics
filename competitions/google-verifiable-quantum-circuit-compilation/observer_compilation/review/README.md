# Independent bounded review of the Cartier phase compiler

The production phase primitive passed a separate plain-bit exhaustive check:
**2,048 phase blocks and 131,072 basis-state cases**, with no phase or input
restoration errors. This review uses ordinary integer bit operations rather
than Kickmix or the production compiler's affine-form certificate.

The checked phase is

\[
(-1)^{a(N)b(D)(c(D)+\epsilon)}.
\]

The bounded domain includes every linear form on two N bits, every pair of
linear forms on four D bits, both constants, and every assignment of all six
input bits. Thus it explicitly includes overlapping, identical, independent
and zero D covectors, plus zero N covectors. It exercises the same production
`cubic_phase` function used by the 840-input Cartier compiler.

Two additional checks were retained from the independent review:

- The finite-plus-infinity interpolation card equals the separately
  constructed monic polynomial with roots at all 34 finite interpolation
  points. This verifies the infinity correction used by first branch one.
- The shifted exponent-weight-eleven index set has exactly **239** members.

[check_phase_blocks.py](check_phase_blocks.py) contains the independent
simulator and checks. [phase_blocks_audit.json](phase_blocks_audit.json)
records their results and the hashes of the reviewed production code and
mathematical contract.

Run from the repository root:

```bash
/usr/bin/python3.13 competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/review/check_phase_blocks.py
```

This is an independent **bounded compiler review**. It does not replace the
production all-input algebraic argument, rerun the native decoder, establish a
new field theorem, emit a full arbitrary-mask observer, or demonstrate a
portfolio gain. The precise production contracts and their broader source
checks are in [the DQI guide](../dqi/README.md). No DQI-owned file or earlier
receipt was changed by this review.
