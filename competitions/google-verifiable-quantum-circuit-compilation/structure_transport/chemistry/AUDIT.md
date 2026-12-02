# Independent audit and measured simulator result

The rewrite passes operate on actual published chemistry loader circuits. Their
correctness arguments hold for arbitrary quantum inputs, including inputs
entangled with an external reference. The loader table contract is a separate,
narrower condition used by the benchmark.

## Exact rewrite conditions

`cancel_commuting_xor.py` removes two identical X or CX gates only when every
intervening surviving instruction commutes with that gate. XOR gates commute
when neither writes a control used by the other. A diagonal gate commutes when
the XOR target is absent from its phase support. Measurements, resets, and
permutations cross only on disjoint quantum support. Condition-stack changes
and classical mutations are barriers. Disjoint-support identities hold for
each individual measurement Kraus operator, so the claim includes branch
probabilities, conditional output states, and relative phase.

`resynthesize_affine_blocks.py` represents each uninterrupted X/CX block by its
entire affine map over GF(2), including the constant term. A replacement must
have exactly the same map. Modified-row coordinate changes and borrowed
spectator parities are restored. The exact map comparison does not assume
clean target or spectator bits. Phases, measurements, and condition changes
end an affine block.

The source-bound independent audits exercise these conditions using a separate
dense operator/Kraus evaluator and scalar affine evaluation:

| Audit | Checks | Result |
|---|---:|---|
| Accepted commutation descriptors | 1,093 | PASS |
| Individual operator/Kraus comparisons | 1,469 | PASS |
| Adaptive cancellation branches | 80 | PASS |
| Forged cancellation transcripts | 7 | All refused |
| Random affine blocks | 360 | PASS |
| Scalar affine point comparisons | 15,248 | PASS |
| Adaptive affine operator/Kraus fixtures | 28 | PASS |

The matrix comparisons use floating point tolerance 1e-12. They are independent
implementation checks alongside the exact algebraic argument, not a proof
assistant verification. The random affine blocks test the implementation;
they are not the workload used to report the optimization benefit.

## Actual workload and measured improvement

The 15 source loaders contain 515,158 CX gates. The two passes leave 397,817,
removing 117,341, or **22.77767209%**. Counts of 3,304 CCX, 32,292 CZ, and
1,543 HMR instructions are unchanged. This is a Clifford gate reduction with
unchanged priced resource counts. No systematic competition-score improvement
is claimed; changed circuit hashes or salts can still change sampled results.

The benchmark uses all 1,219 published table addresses, 16 measurement shots
per address, and three counterbalanced repetitions. Each timed pair performs
the promised previous-word to current-word transition and its return. An
additional differential run supplies arbitrary target words to both original
and optimized circuits. It checks that their data and phase agree without
asserting an arbitrary-target XOR-table contract that these context-dependent
loaders do not satisfy. There are **4,680,960 shot-passes** in total.

The recorded sum of per-loader median paired execution times gives
**1.2133002708× speed**, or **17.58017170% less execution time**, for the optimized
circuits. Timing covers `Simulator.do` only, excluding input setup and result
checks. All words, selection bits, scratch bits, and phases passed their
applicable checks. This is a host-specific observation in public Kickmix,
not a quantum-hardware timing or official competition result.

## Reproduce from this directory's parent

The package requirements include Kickmix and NumPy. Run these commands from
`structure_transport/` with the configured Python environment:

```sh
python chemistry/audit_commuting_xor.py
python chemistry/audit_affine_resynthesis.py
python chemistry/verify_benchmark_transfer.py
```

The first two commands regenerate source-bound audit receipts. The third
checks that the packaged source circuits are byte-identical to those used in
the recorded benchmark and that all packaged candidate KMB files canonicalize
to exactly the measured KMX programs. It also verifies the original benchmark
script snapshot. It preserves the historical measurements and explicitly
records `benchmark_rerun: false`.

To run a fresh timing experiment and create a separate receipt:

```sh
python chemistry/benchmark_loaders.py --output chemistry/benchmark_rerun.json
```

By default the script reads the allowlisted members of
`reference_inputs/chemistry_source.zip` and candidates under `outputs/dfthcsos`.
External paths are supported:

```sh
python chemistry/benchmark_loaders.py \
  --source-dir /path/to/original/dfthcsos \
  --candidate-dir /path/to/candidate/dfthcsos \
  --output chemistry/benchmark_external.json
```

The original measurement receipt is `chemistry_differential_benchmark.json`;
its exact executed script is `provenance/benchmark_source_snapshot.py`.
That snapshot records the original environment paths and is retained for
provenance. Use the portable `benchmark_loaders.py` for new runs.

The benchmark does not replace the official chemistry verifier, which also
requires the host dataset. This package contains no new official verifier
receipt or leaderboard submission.
