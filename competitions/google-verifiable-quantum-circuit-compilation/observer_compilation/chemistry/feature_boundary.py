"""Exact fixed-feature deletion boundary, including all zero-amplitude words.

This is a deliberately generous linear output-recombination model of the actual
Flouro loaders. Every original paid predicate is available as a free output
feature after its generation. Liveness is relaxed. The five incoming cache
predicates keep their source values. The model therefore cannot certify a new
circuit, but failure rules out a deletion in this precisely stated compiler
class, including arbitrary coordinated changes of every inactive angle word.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import sys
import time

import numpy as np

from gray_gauge import GrayGauge, lower_gray, sha256


class XorSpace:
    def __init__(self, columns):
        self.rows = {}
        self.kernel_support = 0
        self.kernel_count = 0
        for j, value in enumerate(columns):
            label = 1 << j
            while value:
                pivot = value.bit_length() - 1
                if pivot not in self.rows:
                    self.rows[pivot] = value, label
                    break
                row, coefficient = self.rows[pivot]
                value ^= row
                label ^= coefficient
            if not value:
                self.kernel_support |= label
                self.kernel_count += 1

    def reduce(self, value):
        label, residual = 0, 0
        while value:
            pivot = value.bit_length() - 1
            if pivot not in self.rows:
                residual ^= 1 << pivot
                value ^= 1 << pivot
            else:
                row, coefficient = self.rows[pivot]
                value ^= row
                label ^= coefficient
        return residual, label


def packed(values):
    return int.from_bytes(np.packbits(values, bitorder="little").tobytes(), "little")


def trace(path: Path, words: np.ndarray, batch: int):
    import kickmix
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "structure_transport" / "chemistry"))
    from scan_reachable_linearizations import parse
    circuit = kickmix.Circuit.from_file(path, "kmb")
    out = io.BytesIO()
    circuit.to_file(out, format="kmx")
    text = out.getvalue().decode()
    registers, operations = parse(text)
    n = len(words)
    one = (1 << n) - 1
    both = (1 << (2 * n)) - 1
    current = words[:, 5 * batch:5 * batch + 5]
    previous = words[:, 5 * (batch - 1):5 * batch] if batch else np.zeros_like(current)
    incoming = np.concatenate((previous, current))
    outgoing = np.concatenate((current, previous))
    address = np.arange(n)
    nq = 1 + max(q for _, _, args in operations for q in args)
    values = [0] * nq
    symbolic = [0] * nq
    free = [one]
    for bit, q in enumerate(registers["selection"]):
        value = packed((address >> bit) & 1)
        free.append(value)
        values[q] = value | (value << n)
    word_wires = []
    for j in range(5):
        for bit, q in enumerate(registers[f"word_{j}"]):
            word_wires.append(q)
            values[q] = packed((incoming[:, j] >> bit) & 1)
        p = ((previous[:, j] >> 5) ^ (previous[:, j] >> 6)) & 1
        c = ((current[:, j] >> 5) ^ (current[:, j] >> 6)) & 1
        if np.array_equal(p, c):
            free.append(packed(p))
    original = values.copy()
    paid, later_nonlinear, output_gates, ccx_lines = [], 0, [], []
    for line, name, qs in operations:
        if name == "X":
            values[qs[0]] ^= both
        elif name == "CX":
            a, target = qs
            values[target] ^= values[a]
            symbolic[target] ^= symbolic[a]
        elif name == "SWAP":
            a, b = qs
            values[a], values[b] = values[b], values[a]
            symbolic[a], symbolic[b] = symbolic[b], symbolic[a]
        elif name == "HMR":
            values[qs[0]] = 0
            symbolic[qs[0]] = 0
        elif name == "CCX":
            a, b, target = qs
            product = values[a] & values[b]
            if product & one != product >> n:
                raise ValueError("A paid predicate differs between the two incoming word contexts")
            later_nonlinear |= symbolic[a] | symbolic[b]
            symbolic[target] ^= 1 << len(paid)
            paid.append(product & one)
            output_gates.append(target in word_wires)
            ccx_lines.append(line)
            values[target] ^= product
        elif name not in {"Z", "CZ", "CCZ"}:
            raise ValueError(name)
    for j in range(5):
        for bit, q in enumerate(registers[f"word_{j}"]):
            if values[q] != packed((outgoing[:, j] >> bit) & 1):
                raise ValueError("The source loader does not reproduce both promised outgoing words")
    if any(values[q] != original[q] for q in registers["selection"]):
        raise ValueError("A source selection bit changes")
    protected = set(registers["selection"]) | set(word_wires)
    if any(value for q, value in enumerate(values) if q not in protected):
        raise ValueError("Source scratch is not zero on both incoming contexts")
    features = free + paid
    space = XorSpace(features)
    for j in range(5):
        for bit in range(7):
            if space.reduce(packed(((current[:, j] ^ previous[:, j]) >> bit) & 1))[0]:
                raise ValueError("A native transition is missing from its own feature space")
    return {
        "features": features, "free_count": len(free), "paid": paid,
        "space": space, "later_nonlinear": later_nonlinear,
        "output_gates": output_gates, "ccx_lines": ccx_lines,
        "source_sha256": sha256(path),
        "canonical_sha256": hashlib.sha256(text.encode()).hexdigest(),
        "num_qubits": nq,
    }


def global_space(loaders, masks, n):
    columns, owners = [], []
    for batch, loader in enumerate(loaders):
        for local, feature in enumerate(loader["features"]):
            value = 0
            for later in range(batch, len(loaders)):
                value |= (feature & masks[later]) << (n * later)
            columns.append(value)
            owners.append((batch, local - loader["free_count"]))
    return XorSpace(columns), owners


def audit(source: Path, actual_words: Path) -> dict:
    started = time.perf_counter()
    model = GrayGauge.from_npz(actual_words)
    n, m = model.words.shape
    if (n, m) != (1219, 75):
        raise ValueError("This audit binds the current actual 15 by 5 chemistry loader family")
    inactive, _ = model.inactive()
    canonical, _, _ = model.apply(model.readout)
    loaders = [trace(source / f"angle_k_{k}.kmb", model.words, k) for k in range(15)]
    reports = []
    for k, loader in enumerate(loaders):
        old = canonical[:, 5 * (k - 1):5 * k] if k else np.zeros((n, 5), dtype=np.int64)
        delta = canonical[:, 5 * k:5 * k + 5] ^ old
        residuals = [loader["space"].reduce(packed((delta[:, j] >> bit) & 1))[0]
                     for j in range(5) for bit in range(7)]
        reports.append({
            "batch": k, "source_kmb_sha256": loader["source_sha256"],
            "canonical_kmx_sha256": loader["canonical_sha256"],
            "paid_ccx": len(loader["paid"]), "free_features": loader["free_count"],
            "feature_rank": len(loader["space"].rows),
            "canonical_planes_outside_current_feature_space": sum(bool(v) for v in residuals),
            "canonical_residual_dimension": len(XorSpace(residuals).rows),
            "both_incoming_contexts_output_selection_and_scratch_exact": True,
        })
    # Project the entire 15-window accumulated output on all active rotations.
    # Each transition column affects every later word at that same position.
    # Kernel-support proves whether a chosen feature coefficient can vary.
    mandatory = set()
    ranks = []
    gray = lower_gray(model.words, 7)
    for j in range(5):
        masks = [packed(~inactive[:, 5 * k + j]) for k in range(15)]
        space, owners = global_space(loaders, masks, n)
        union = 0
        for bit in range(6):
            target = 0
            for k in range(15):
                target |= (packed((gray[:, 5 * k + j] >> bit) & 1) & masks[k]) << (n * k)
            residual, label = space.reduce(target)
            if residual:
                raise ArithmeticError("The actual lower-Gray outputs do not satisfy their relaxed model")
            union |= label
        fixed = union & ~space.kernel_support
        for column, owner in enumerate(owners):
            if owner[1] >= 0 and (fixed >> column) & 1:
                mandatory.add(owner)
        ranks.append({"word_position": j, "columns": len(owners),
                      "projected_rank": len(space.rows), "kernel_dimension": space.kernel_count})
    # The cached top readout remains required on every address, including dead
    # branches, because the unchanged nonlinear source controls consume it.
    masks = [(1 << n) - 1] * 15
    space, owners = global_space(loaders, masks, n)
    union = 0
    for j in range(5):
        target = sum(packed(model.readout[:, 5 * k + j]) << (n * k) for k in range(15))
        residual, label = space.reduce(target)
        if residual:
            raise ArithmeticError("The unchanged cached readout is missing from the model")
        union |= label
    fixed = union & ~space.kernel_support
    for column, owner in enumerate(owners):
        if owner[1] >= 0 and (fixed >> column) & 1:
            mandatory.add(owner)
    terminal = {(k, i) for k, loader in enumerate(loaders) for i in range(len(loader["paid"]))
                if loader["output_gates"][i] and not (loader["later_nonlinear"] >> i) & 1}
    candidates = sorted(terminal - mandatory)
    for k, report in enumerate(reports):
        report["terminal_output_ccx"] = sum(kk == k for kk, _ in terminal)
        report["terminal_ccx_proved_needed_in_relaxation"] = sum(kk == k for kk, _ in terminal & mandatory)
        report["unexcluded_terminal_deletions"] = [i for kk, i in candidates if kk == k]
    import kickmix
    return {
        "status": "EXACT_FIXED_FEATURE_OUTPUT_RECOMBINATION_AUDIT",
        "source_npz_sha256": sha256(source / "submission.npz"),
        "actual_recovered_npz_sha256": sha256(actual_words),
        "actual_recovered_words_sha256": hashlib.sha256(model.words.astype("<i8").tobytes()).hexdigest(),
        "runtime_reported_version": kickmix.__version__,
        "runtime_binary_sha256": sha256(Path(kickmix.__file__)),
        "source_shape": [n, m], "inactive_words_allowed_to_change_arbitrarily": int(inactive.sum()),
        "forward_paid_ccx": sum(len(loader["paid"]) for loader in loaders),
        "terminal_output_ccx": len(terminal),
        "terminal_ccx_proved_needed_in_relaxation": len(terminal & mandatory),
        "unexcluded_terminal_deletions": candidates,
        "global_output_space_ranks": ranks,
        "loaders": reports,
        "coordinated_output_model": "XOR transition readouts may change freely using the original paid predicate truth tables, constant, address bits and unchanged stationary top-Gray caches. All inactive words may change, and all 15 windows are solved together. Every active source word is protected. Feature liveness is relaxed.",
        "excluded_scope": "No assertion about changing nonlinear predicate values, changing the five cached readouts, adding new products, regrouping the loader windows, or a different angle/tree representation.",
        "compiler_cost_reduction_demonstrated": False,
        "official_phase_verifier_run": False,
        "source_files": {name: sha256(Path(__file__).with_name(name)) for name in ("feature_boundary.py", "gray_gauge.py")},
        "seconds": time.perf_counter() - started,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--actual-words", type=Path, required=True,
                        help="NPZ from recover_actual.py; source NPZ words are not authoritative")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = audit(args.source, args.actual_words)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
