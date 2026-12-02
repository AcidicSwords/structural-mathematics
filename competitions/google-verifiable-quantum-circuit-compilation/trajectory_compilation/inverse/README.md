# Inverse compilation through actual trajectories

## Result

There is **no demonstrated improvement in the charged inverse cost** from
these experiments. The selected baseline remains Flouro's 36-qubit circuit
`19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1`.
Its fresh organizer replay and cost of **60,127.75587098981** are retained in
`../../observer_compilation/inverse/baseline_replay.json`.

This directory does contain complete, executable changes to that real circuit:
23 universal measured-layer contractions and one contraction that is valid on
the exact reachable input chart. Their composition passes the unchanged
whole-input, all-record, exact phase checker. It still needs 36 physical
qubits and has the same expected charged gate counts. It is a verified
compiler result, not a leaderboard improvement or an optimality certificate.

`retained_receipts.json` binds the retained receipts and the source versions
used below. All instruction indices in the inverse research code are
**zero-based indices in the native canonical text, including register
declarations**. The packing compiler reports its own line convention; use
the stated instruction and source binding when translating between them.

## Completed work and its limits

| Construction or search | Actual result | Retained evidence |
|---|---|---|
| Universal one-product layer contraction | 23 complete layers replaced, 23 HMR sites removed, no Toffolis saved | `receipts/universal_contractions.json` |
| Reachable quotient at canonical cut 341 | The actual nonlinear update has a one-product representative on an invariant quotient; its scratch lifetime is removed with no added Toffoli | `receipts/contextual_341.json` |
| Composition and exact zero-lifetime packing | 24 replacements, 36 qubits, complete exact certificate; candidate SHA-256 `b9759f176ccb41affb00c4928b970374544659475fb036c47d6b514ccbd26d2b` | `receipts/combined_current.json` |
| Temporal phase observations after each repair | 261 discovered regions; 229 sampled fits in each of three rounds; zero fit survived the complete input-domain check | `receipts/temporal_span.json` |
| Entry-chart phase representatives | No paid saving among the 261 tested repair regions, using quadratic observations or the stated one-cubic proposal languages | `receipts/entry_phase.json`, `receipts/entry_affine_cubic.json` |
| Earlier observations after the guard is available | 260 guards acquired without guessing outcomes, 699,298 single/pair observation checks, zero matching replacement | `receipts/past_phase.json` |
| Preserved-history extension at canonical cut 6138 | 34 invertible affine completions all give the same update direction; no quadratic quotient representative on the tested exact input subset | `receipts/history_6138.json` |
| Shared receiver for four actual fine-phase features | Exact simultaneous availability with one temporary AND and measurement cleanup, on every legal input and record | `fine_receiver_chart.json` |

For the composed circuit, the exact expectations over padded raw measurement
records are:

| Charged class | Exact expectation |
|---|---:|
| CCX | 5503/4 |
| CCZ | 7/2 |
| CSWAP | 54 |
| Total Toffoli-like | 5733/4 = 1433.25 |
| T-like | 9/2 |
| Fine Z rotations | 33 |

The official baseline's sampled mean, 1433.249755481335 Toffoli-like gates,
is close to this exact expectation. An apparent change between a sampled
mean and a rational expectation is not an optimization. No full organizer
run was spent on the new composition because it has no charged-resource
improvement. Its complete exact ideal-gate check is a separate result from
official acceptance.

## The useful structural transformation

`contract_and_layers.py` examines an entire real interval beginning with a
clean-target CCX and ending after its HMR and phase cleanup. It verifies both
measurement outcomes, exact residual phase, the quantum output map, and
classical-record deadness. For the applicable layers the retained value map
has the form

\[
F(x)=Ax+c+v\,a(x)b(x),\qquad A\in\mathrm{GL}_n(\mathbb F_2).
\]

Writing \(w=A^{-1}v\), a product invariant under translation by \(w\)
can be performed directly on the direction \(w\), followed by the affine
output frame. This removes the temporary product wire's lifetime. The
complete layer, rather than the CCX in isolation, supplies the replacement
contract.

`contextual_layer.py` extends the method when the ambient-cube product is
not invariant. It searches for a quadratic function on
\(\mathbb F_2^n/\langle w\rangle\) that agrees with the required product on
the actual reachable chart. Discovery uses explicit inputs; acceptance
compares complete truth tables for all **3,133,452 legal inputs**. A function
on this quotient gives a reversible ambient extension, while agreement on
the chart connects that extension to the original trajectory. Source
measurement phases and live records remain independent obligations.

At cut 341 this produces one product, with quotient-update direction
`0x480000150`, pivot q4, and the two linear factors retained in the receipt.
The full circuit checks input restoration, clean final scratch,
outcome-independent phase, and the required inverse-square-root phase
interval. No new Lean declaration is claimed. The general written proof and
the instrument contract are in `../THEORY.md`.

### The first remaining obstruction

After the 24 replacements, the first remaining 36-wire peak comes from the
original instruction at cut 6138, `CCX q23 q25 q35`. The next HMR erases the
previous carry q24 into **live** record b260. That record is used much later
by the deferred phase repair and cannot be dropped.

`history_layer.py` implements a lawful proposed alternative: obtain a fair
measurement record on a clean zero earlier, retain it classically, apply
the exact branch phase at the transition, and replace the quantum value map
by a reversible extension. It preserves the original classical destination
and downstream consumers. This only works when the extension and its phase
are actually synthesized; pre-sampling a record by itself does not erase a
coherent bit.

For this particular carry, the tested affine completions all have direction
`0x1800000`, and the required quotient function does not fit the quadratic
language on the exact sampled chart. The result is a concrete boundary of
this synthesis method, not a lower bound on quantum circuits. A productive
next construction would change the encoding of the whole carry trajectory,
including the modified operands and its return phase, instead of requiring
the same local endpoint coordinates after each carry transition.

## A concrete receiver across separated phase sites

The four smallest selected fine features occur at different source cuts.
`fine_receiver_chart.py` proves the following identities at cut 10983,
immediately before its actual Z rotation. Define the live Boolean values

\[
A=q_{25},\quad B=1\oplus q_{31},\quad U=q_0,\quad V=q_1,
\quad C=q_{32},\quad T=C(U\oplus V).
\]

Then the four actual rotation-bit functions are

\[
g_{16}=A,\quad g_{27}=B,\quad
g_{10}=A\oplus U\oplus T,\quad g_0=B\oplus V\oplus T.
\]

The identity is proved on every legal input and symbolic measurement record;
q18 and q19 are clean at this cut. The retained frame computes T into q19
with one CCX and places these four features on q25, q31, q0, q1. It leaves
q18 available for a Boolean phase receiver. After such an inserted diagonal
operation, the reverse frame plus HMR and two record-controlled CZ gates
restores all data and scratch. A separate exhaustive 64-case check verifies
the five abstract input bits and both cleanup outcomes.

This exposes a real low-cost physical language for replacing separated
rotations. It does not prove that fewer rotations can meet the required
accuracy. The phase-fitting experiments and their failures are maintained
separately in `../phases/`.

## Reproduction

Use Python 3.13 and the pinned official native module whose SHA-256 is
`c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e`.
The composite verifier also reads Python distribution metadata. The recovered
standalone module reports version `0.1` but contains no `.dist-info`; this
session supplied a metadata-only `kickmix-0.1.dist-info/METADATA` declaring
that observed version. No native binary, gate interpreter, proof checker,
or verifier source was replaced. Reproduce this metadata if using the same
standalone module rather than an installed distribution.

From this directory, with `kickmix` on `PYTHONPATH`:

```bash
python3.13 contract_and_layers.py --circuit "$INVERSE_BASELINE" --work "$RUN_DIR/universal"
python3.13 contextual_layer.py --circuit "$INVERSE_BASELINE" --cut 341 --work "$RUN_DIR/contextual"
python3.13 assemble_candidate.py --source "$INVERSE_BASELINE" \
  --manifest "$RUN_DIR/universal/contraction_receipt.json" \
  --manifest "$RUN_DIR/contextual/contextual_layer.json" \
  --work "$RUN_DIR/composed"
python3.13 fine_receiver_chart.py --circuit "$INVERSE_BASELINE" --output "$RUN_DIR/receiver.json"
```

The remaining searches are reproduced by `trajectory_span.py`,
`entry_phase.py`, `entry_affine_cubic.py`, `past_phase.py`, and
`history_layer.py --cut 6138`, with the same baseline and their documented
`--work` argument. Retained losses prevent repeating the same proposal
languages as if they were unexplored. Sample fits are never accepted as
whole-domain identities.

The latest composition was regenerated after the packing source changed and
again produced the exact same KMB digest. Its receipt binds the current
packing source. The original source circuit and all independent checkers
were left unchanged.
