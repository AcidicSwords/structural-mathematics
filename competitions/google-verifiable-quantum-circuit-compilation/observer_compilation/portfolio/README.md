# Reconstructed v6 portfolio with fresh component evidence

This directory assembles the already rebuilt components without repeating the
chemistry refit. It requires the three fresh full-budget replay receipts,
checks their source digests, salt and shot counts, checks every scored file,
then uses the unchanged portfolio assembler. Every contributor notice is
preserved. The resulting archive must match **all 23 member hashes and the
complete retained v6 ZIP hash**:

`7a49accf40c8a8ffda4c5f36ae6a987edda360b4f06589e5d68d1757ea12c69d`.

[reconstruction.json](reconstruction.json) binds the three fresh receipts,
their raw host results and the exact archive. It recomputes the geometric mean
from the retained organizer reference costs. This is a reconstructed existing
portfolio, not a new optimization or Kaggle submission.

The DQI receipt explicitly replaces the native final `reaction_depth()`
diagnostic with the independently checked streaming implementation. Its
simulator, complete 102,400-shot schedule, acceptance checks and price formula
are unchanged. The inverse and chemistry use their original native diagnostic
calls. Earlier failed DQI attempts and their resource diagnosis remain in the
[DQI replay directory](../baseline_dqi/README.md).

## Reproduce after the three component replays

Run from the repository root, using new output and receipt paths:

```sh
python competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/portfolio/reconstruct.py \
  --inverse /path/to/flouro/extracted/invsqrt.kmb \
  --dqi /path/to/rebuilt-v6/dqi.kmb \
  --chemistry /path/to/rebuilt-v6/dfthcsos \
  --flouro-notice /path/to/flouro/NOTICE.txt \
  --output /path/to/rebuilt-v6/submission.zip \
  --receipt /path/to/reconstruction.json
```

This step checks saved host evidence and assembled bytes. It is not another
host simulation and does not turn sampled evidence into universal quantum
correctness. In particular, the retained DQI sparse-input counterexamples
remain applicable to the identical reconstructed bytes.
