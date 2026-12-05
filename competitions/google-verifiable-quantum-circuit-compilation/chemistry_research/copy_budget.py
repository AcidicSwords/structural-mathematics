"""Reconstruct an integer-word rank-44 trial and price its copy-count change."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np

from rank_bounds import inputs


SOURCE = "be0f82deb0c3131bdb04a9d38ae5a921af337fbb59a1382ea9e2249cc6d53d4c"


def replay(data, source, witness):
    with source.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    if digest != SOURCE:
        raise ValueError(f"Expected the projective chemistry source {SOURCE}")
    model, target, original_projectors = inputs(data, source)
    from dfthcsos.scoreinfra.costs_prepare import SpinFreeData_V1
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors

    with np.load(source, allow_pickle=False) as a:
        edges, words = a["tree_edges"], a["angle_words"].copy()
    with np.load(witness, allow_pickle=False) as a:
        w = a["new_coefficients"].astype(np.float64)
        w0 = a["old_coefficients"].astype(np.float64)
        rows, cols, values = a["row"], a["rotation"], a["value"]
    assert w.shape == w0.shape == (9, 127, 44)
    assert ((76 <= rows) & (rows < len(words))).all() and ((0 <= cols) & (cols < 75)).all()
    assert (values < 128).all() and (words[rows, cols] != values).all()
    assert len(np.unique(rows.astype(np.int64) * 75 + cols)) == len(rows)
    words[rows, cols] = values
    u = reconstruct_u_vectors(words / 64, edges)[76:]
    u /= np.linalg.norm(u, axis=1, keepdims=True)
    i, j = np.tril_indices(76)
    p = u[:, i] * u[:, j] * np.where(i == j, 1, np.sqrt(2.0))

    def error(weights, projectors):
        f = (weights.transpose(0, 2, 1) @ projectors.reshape(9, 127, -1)).reshape(396, -1)
        return float(np.linalg.norm(f.T @ f - target))

    resources = {}
    for copies in (45, 44):
        cost = SpinFreeData_V1(R=9, B=127, C=copies, N=76, chi=10, beta=7)
        outer = cost.outer_state_prep_qubit_cost()
        inner = cost.inner_state_prep_qubit_cost()
        resources[copies] = dict(
            outer_gates=cost.outer_state_prep(),
            inner_gates=cost.inner_state_prep(),
            givens_gates=cost.givens_rotations(),
            outer_persistent=outer["persistent"],
            outer_temporary=outer["temporary"],
            inner_persistent=inner["persistent"],
            inner_temporary=inner["temporary"],
        )
    fields = ("outer_gates", "inner_gates", "givens_gates")
    saving = sum(resources[45][k] - resources[44][k] for k in fields)
    assert all(resources[44][k] == resources[45][k] for k in resources[45] if k not in fields)
    start, end = error(w0, original_projectors), error(w, p)
    assert end < start and end > .020
    return dict(
        source_sha256=digest,
        trial_payload_sha256=hashlib.sha256(witness.read_bytes()).hexdigest(),
        changed_words=len(rows),
        changed_two_body_addresses=len(np.unique(rows)),
        h2_with_original_words=start,
        h2_with_changed_words=end,
        h2_acceptance=0.020,
        physical_two_body_test_passed=end <= .020,
        fixed_resources_by_copy_count=resources,
        fixed_gates_saved=saving,
        additional_average_angle_gates_per_traversal_at_price_break_even=saving / 2,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", required=True, type=Path)
    cli.add_argument("source", type=Path)
    cli.add_argument("--witness", type=Path, default=Path(__file__).with_name("copy_budget_trial.npz"))
    args = cli.parse_args()
    print(json.dumps(replay(args.data.resolve(), args.source.resolve(), args.witness), indent=2))
