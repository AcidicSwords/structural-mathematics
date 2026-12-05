"""Measure what still moves the chemistry price once the factorization is at its limits.

Four measurements on one chemistry component (submission.npz plus angle_k_*.kmb):

1. Fixed-atom rank curve. Keep every decoded atom (so all ANGLE loaders stay
   byte-identical) and measure the error achieved by a local refit
   when every group keeps at most C' squares. Block-coordinate descent over PSD
   group Gram matrices in the 2,926-dimensional orbital-pair space.
2. Parent amplitudes. For every Givens word, the amplitude it rotates, which
   bounds how far a word change can move its atom.
3. Loader anatomy. Symbolic execution of each loader over the valid addresses:
   charged gates, products that add a new function, output rank, workspace.
4. Batch map. For every batch size J: the 128-qubit cap, the counting floor on
   ANDs per loader, the public-compiler model, and the ANGLE budget that would
   by itself bring chemistry to the leaderboard leader.

Only NumPy and the organizer's numpy-only modules (reference, costs_prepare)
are imported, so this runs without the Linux Kickmix runtime or SciPy.
"""
import argparse
import hashlib
import json
import math
import sys
import time
from pathlib import Path

import numpy as np

import kmb_reader

HERE = Path(__file__).resolve().parent
EVENT = HERE.parent

# Historical v6 forecast only (not the later full-merit portfolio).
V6 = dict(lambda_eff=46.86477025246795, angles=6450.0, heuristic_toffoli=6422,
          heuristic_qubits=370, qubits=405, cost=244313545.68935582)
SCORE_NOW, SCORE_LEADER = 33.62268064917154, 35.16799
CAP, BROT, SELECTION, ANGLES_PER_ROW = 128, 7, 11, 75


def modules(data):
    sys.path.insert(0, str(data / "verifiers"))
    from dfthcsos.scoreinfra import reference
    from dfthcsos.scoreinfra.costs_prepare import SpinFreeData_V1
    return reference, SpinFreeData_V1


def decode(words, edges):
    """The verifier's Givens decoding, also returning the amplitude each word rotates."""
    vectors = np.zeros((len(words), len(edges) + 1))
    vectors[:, 0] = 1.0
    amplitude = np.zeros(words.shape)
    for i, (parent, child) in enumerate(edges):
        p, c = vectors[:, parent].copy(), vectors[:, child].copy()
        amplitude[:, i] = np.hypot(p, c)
        theta = np.pi * words[:, i] / 2 ** (BROT - 1)
        vectors[:, parent] = np.cos(theta) * p - np.sin(theta) * c
        vectors[:, child] = np.sin(theta) * p + np.cos(theta) * c
    return vectors / np.linalg.norm(vectors, axis=1, keepdims=True), amplitude


def pair_space(reference, component):
    params = reference.load_factorization(component / "submission.npz")
    params.update(reference.load_fixed_shifts())
    ref = reference.load_reference(reference.check_fcidump())
    n = ref["orbitals"]
    row, col = np.tril_indices(n)
    lower = np.asarray(params["Hsym_lower"], dtype=np.float32).astype(np.float64)
    S = np.zeros((n, n))
    S[row, col] = lower
    S[col, row] = lower
    with np.load(component / "submission.npz", allow_pickle=False) as values:
        words, edges = np.array(values["angle_words"]), np.array(values["tree_edges"])
    vectors, amplitude = decode(words, edges)
    weight = np.where(row == col, 1.0, np.sqrt(2.0))
    w = np.asarray(params["W"], dtype=np.float64)
    groups, atoms, squares = w.shape
    projectors = (vectors[n:, row] * vectors[n:, col]) * weight
    target = ref["tei"][row[:, None], col[:, None], row, col] * np.outer(weight, weight)
    shift = S[row, col] * weight
    identity = (row == col).astype(float)
    target += (np.outer(shift, identity) + np.outer(identity, shift)) / 2
    return dict(A=projectors.reshape(groups, atoms, -1), T=target, w=w, amplitude=amplitude, n=n)


def rank_curve(A, T, w, ranks, sweeps=60):
    """Numerical coordinate-descent trial; not a global lower-bound certificate."""
    if sweeps < 1 or any(rank < 0 for rank in ranks):
        raise ValueError("Expected at least one sweep and nonnegative rank caps")
    groups = len(A)
    frames = [np.linalg.qr(A[r].T) for r in range(groups)]
    projected = [q.T @ T @ q for q, _ in frames]
    start = [w[r] @ w[r].T for r in range(groups)]
    model = sum(A[r].T @ start[r] @ A[r] for r in range(groups))
    out = {"baseline_pair_space_error": float(np.linalg.norm(model - T))}
    for rank in ranks:
        G, M, history = [g.copy() for g in start], model.copy(), []
        for _ in range(sweeps):
            for r in range(groups):
                q, tri = frames[r]
                local = projected[r] - q.T @ M @ q + tri @ G[r] @ tri.T
                values, basis = np.linalg.eigh((local + local.T) / 2)
                keep = np.argsort(values)[::-1][:rank]
                keep = keep[values[keep] > 0]
                inverse = np.linalg.inv(tri)
                new = inverse @ ((basis[:, keep] * values[keep]) @ basis[:, keep].T) @ inverse.T
                new = (new + new.T) / 2
                M += A[r].T @ (new - G[r]) @ A[r]
                G[r] = new
            history.append(float(np.linalg.norm(M - T)))
            if len(history) > 4 and history[-2] - history[-1] < 1e-10:
                break
        achieved = float(np.linalg.norm(sum(A[r].T @ G[r] @ A[r] for r in range(groups)) - T))
        out[str(rank)] = {"achieved_error": achieved, "sweeps": len(history),
                          "two_body_trial_within_0.020": achieved <= 0.020,
                          "globally_certified_lower_bound": False}
    return out


def amplitude_report(amplitude, n):
    report = {}
    for name, block in (("one_body", amplitude[:n]), ("two_body", amplitude[n:])):
        values = block.ravel()
        report[name] = {
            "words": int(values.size),
            "quantiles": {str(q): float(np.quantile(values, q)) for q in (0.05, 0.25, 0.5, 0.75)},
            "fraction_below": {str(t): float((values < t).mean()) for t in (1e-3, 3e-3, 1e-2, 3e-2)},
        }
    return report


class Span:
    """GF(2) row space of bit-packed functions on the valid addresses."""

    def __init__(self):
        self.pivots = {}

    def add(self, x):
        while x:
            top = x.bit_length() - 1
            if top not in self.pivots:
                self.pivots[top] = x
                return True
            x ^= self.pivots[top]
        return False


def loader_anatomy(path, addresses):
    num_qubits, registers, ops = kmb_reader.read(path)
    names = dict(registers)
    selection = names["selection"]
    words = [q for name, ids in registers if name.startswith("word") for q in ids]
    everyone = (1 << addresses) - 1
    value = [0] * num_qubits
    for i, q in enumerate(selection):
        value[q] = sum(1 << a for a in range(addresses) if (a >> i) & 1)
    span = Span()
    for f in [everyone] + [value[q] for q in selection]:
        span.add(f)
    charged = conditioned = new = 0
    for t, qs, _, condition in ops:
        kind = t & 0x7F
        if t in (0x81, 0x01, 0x06):
            continue
        if kind in (0x30, 0x31, 0x32):
            charged += 1
            conditioned += condition is not None
        if condition is not None and kind in (0x11, 0x21, 0x22, 0x31, 0x50):
            raise ValueError(f"{path}: conditional value gate outside census scope")
        if kind == 0x21:
            value[qs[1]] ^= value[qs[0]]
        elif kind == 0x11:
            value[qs[0]] ^= everyone
        elif kind == 0x22:
            value[qs[0]], value[qs[1]] = value[qs[1]], value[qs[0]]
        elif kind == 0x50:
            value[qs[0]] = 0
        elif kind == 0x31:
            product = value[qs[0]] & value[qs[1]]
            new += span.add(product)
            value[qs[2]] ^= product
        elif kind in (0x30, 0x32):
            raise ValueError(f"{path}: CCZ/CSWAP not handled by this census")
    outputs = Span()
    rank = sum(outputs.add(value[q]) for q in words)
    return {"file": path.name, "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "qubits": num_qubits, "selection": len(selection), "word_bits": len(words),
            "workspace": num_qubits - len(selection) - len(words), "charged_gates": charged,
            "conditioned_charged_gates": conditioned, "products_adding_a_new_function": new,
            "loaded_table_rank": rank, "scope": "zero-initial-word value census; not phase or dirty-target verification"}


def counting_floor(inputs, outputs, addresses):
    """Least k with (inputs+k+1)(2k+outputs) >= outputs*addresses.

    Counting diagnostic for the stated abstract circuit class, not an
    input-specific lower bound. The ratio is at most 2^(exponent-output_bits).
    """
    k = 0
    while (inputs + k + 1) * (2 * k + outputs) < outputs * addresses:
        k += 1
    return k


def batch_map(rows, per_circuit_public):
    ratio = (SCORE_LEADER / SCORE_NOW) ** 3
    tie = V6["cost"] / ratio
    calibration = per_circuit_public / math.sqrt(5 * BROT * rows)
    table = []
    for J in range(1, 17):
        circuits = math.ceil(ANGLES_PER_ROW / J)
        m = J * BROT
        qubits = V6["heuristic_qubits"] + m
        workspace = CAP - SELECTION - m
        public = calibration * math.sqrt(m * rows)
        angles = 2 * circuits * public
        cost = V6["lambda_eff"] * (V6["heuristic_toffoli"] + angles) * qubits
        budget = tie / (V6["lambda_eff"] * qubits) - V6["heuristic_toffoli"]
        table.append({
            "J": J, "circuits": circuits, "word_qubits": m, "workspace_under_cap": workspace,
            "Q_total": qubits, "counting_floor_per_circuit": counting_floor(SELECTION, m, rows),
            "counting_floor_with_word_inputs": counting_floor(SELECTION + m, m, rows),
            "public_model_per_circuit": round(public, 1),
            "chemistry_cost_at_public_quality": round(cost),
            "relative_to_v6": round(cost / V6["cost"], 4),
            "per_circuit_budget_for_leader_tie": round(budget / (2 * circuits), 1) if budget > 0 else None,
        })
    return {"required_cost_product_ratio": ratio, "chemistry_alone_tie_cost": tie,
            "public_calibration_c": calibration, "rows": table}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("component", type=Path, help="dfthcsos directory with submission.npz and angle_k_*.kmb")
    parser.add_argument("--data", type=Path, default=EVENT / "data")
    parser.add_argument("--ranks", default="46,45,44,42,38,34")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    started = time.time()
    reference, _ = modules(args.data.resolve())
    space = pair_space(reference, args.component)
    rows = space["amplitude"].shape[0]
    loaders = sorted(args.component.glob("angle_k_*.kmb"), key=lambda p: int(p.stem.rsplit("_", 1)[1]))
    anatomy = [loader_anatomy(p, rows) for p in loaders]
    per_circuit = V6["angles"] / 2 / 15
    report = {
        "component": args.component.name,
        "submission_npz_sha256": hashlib.sha256((args.component / "submission.npz").read_bytes()).hexdigest(),
        "shape_R_B_C": list(space["w"].shape),
        "fixed_atom_rank_curve": rank_curve(space["A"], space["T"], space["w"],
                                            [int(r) for r in args.ranks.split(",")]),
        "parent_amplitudes": amplitude_report(space["amplitude"], space["n"]),
        "loader_anatomy": anatomy,
        "loader_totals": {"charged_gates": sum(a["charged_gates"] for a in anatomy),
                          "products_adding_a_new_function": sum(a["products_adding_a_new_function"] for a in anatomy)},
        "batch_map": batch_map(rows, per_circuit),
        "elapsed_seconds": round(time.time() - started, 1),
    }
    text = json.dumps(report, indent=2)
    if args.output:
        args.output.write_text(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
