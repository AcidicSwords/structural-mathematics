# Reproduce the notebook audit and DQI component screen

Run from `structure_transport/` with the package's configured Python environment:

```sh
python portfolio/audit_notebook_portfolios.py
python portfolio/screen_dqi_inverse_phase.py
```

## Notebook ledger

The first command parses the two supplied files in `notebooks/`. It uses JSON
and `ast.literal_eval` to read literal asset pins and recorded verifier output;
it never executes a notebook cell. `component_ledger.json` records full source
hashes, all 18 Konrad asset pins, executable-versus-prose distinctions,
component arithmetic, and the scope of reported negative results.

The recorded official results belong to those notebook outputs. This audit
does not rerun an official verifier or claim to reproduce a leaderboard score.

## Exact DQI component replay

The second command replays the included `dqi_inverse_phase34.kmx`, requiring
no upstream checkout. It uses polynomial-basis arithmetic with field modulus
0x1053 to check the fixed inversion character on all 4,096 field elements,
then checks the 4,095 nonzero classical character normalizations through
49,140 basis-pair tests. The sibling project's exact record-polynomial checker
proves independence of all 2^21 padded measurement records for this component.

The screen asks whether the target phase lies in the GF(2) span of available
linear and quadratic observations before the existing nonlinear computation
finishes. It checks both each individual nonlinear prefix and the accumulated
observations from all earlier times. Neither contains the target before
the 34th nonlinear operation. The accumulated span first containing it has
rank 532. This is a restricted negative result about this existing computation,
not a lower bound on arbitrary circuit implementations or on caller-specific
promises.

The script writes `dqi_inverse_phase_screen.json` with source hashes and exact
check results. `dqi_inverse_phase_reference.json` preserves the earlier
upstream-generation receipt. The included KMX is a 33-qubit, 34-Toffoli component
from an older source-available 897-qubit decoder. It is not the current
separately compiled 900-qubit decoder.

For optional regeneration, obtain the public repository at the pinned commit
`884620713e9a074503f90b4435500b4d941f7817` and supply its component directory:

```sh
python portfolio/screen_dqi_inverse_phase.py \
  --upstream-root /path/to/quantum-circuit-compilation-clean/src/dqi/pro_q2_897 \
  --output portfolio/dqi_inverse_phase_regenerated.json
```

`--checker` can select the sibling record-polynomial checker explicitly, and
`--circuit` can select a different kernel file. Receipt source hashes identify
the actual code and circuit examined. Upstream licensing and attribution are
retained in `DQI_COMPONENT_LICENSE` and `DQI_COMPONENT_NOTICE`.

See [REPORT.md](REPORT.md) for interpretation and
[the chemistry audit](../chemistry/AUDIT.md) for the real-workload optimization
and its independent execution benchmark.
