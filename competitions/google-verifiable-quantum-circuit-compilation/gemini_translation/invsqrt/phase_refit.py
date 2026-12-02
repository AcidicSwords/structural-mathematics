"""Source-bound angle fitting on the actual 36-qubit inverse-square-root circuit.

The floating LP is discovery only. An emitted candidate must pass the frozen
complete-domain/all-measurement-record certificate before it is accepted.
No arithmetic model, synthetic circuit, or notebook cell is substituted for
the actual source. Angle calibration is established competition prior art;
this experiment tests whether Gemini's minimax suggestion still has leverage
on the current source.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.util
import io
import json
import platform
from pathlib import Path
import sys
import time

import numpy as np
import kickmix as km

HERE = Path(__file__).resolve().parent
COMP = HERE.parents[1]
SOURCE = COMP / "structure_transport/reference_inputs/invsqrt.kmb"
SOURCE_SHA = "4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09"
CHECKER = COMP / "contextual_compilation/invsqrt/check_exact_phase.py"
CHECKER_SHA = "8df2846fe7c2e8a44e3744d14cc622d792497e47c9c48a8653aa993b1d68cbaf"
MAX_X = 3_133_452
SCALE_BITS = 50


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def source_circuit():
    if sha(SOURCE) != SOURCE_SHA:
        raise ValueError("source hash mismatch")
    return km.Circuit.from_file(io.BytesIO(SOURCE.read_bytes()))


def extract(directory):
    """Instrument only the phase accumulator of the frozen zero-record evaluator."""
    started = time.perf_counter()
    if sha(CHECKER) != CHECKER_SHA:
        raise ValueError("fixed-record evaluator hash mismatch")
    spec = importlib.util.spec_from_file_location("frozen_phase_extraction", CHECKER)
    check = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(check)
    original = check.DyadicPhase
    observations = []

    class ObservedPhase(original):
        def add(self, mask, amount):
            observations.append((mask, amount))
            return super().add(mask, amount)

    check.DyadicPhase = ObservedPhase
    circuit = source_circuit()
    text = str(circuit)
    phase, meta = check.execute_zero_record(
        text, qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
        input_qubits=[int(str(q)[1:]) for q in circuit.register_data["x"]])
    phase_lines = [(i, l) for i, l in enumerate(text.splitlines())
                   if l.split()[0] in {"Z", "CZ", "CCZ", "NEG", "Z_POW"}]
    if len(observations) != len(phase_lines):
        raise ValueError("phase observation alignment mismatch")
    columns = []
    features = np.zeros(MAX_X, dtype=np.uint64)
    for (line_number, line), (mask, _) in zip(phase_lines, observations, strict=True):
        tokens = line.split()
        if tokens[0] != "Z_POW" or Fraction(tokens[2]).denominator <= 4:
            continue
        j = len(columns)
        if j >= 64:
            raise ValueError("feature word is limited to 64 rotations")
        packed = np.frombuffer(mask.to_bytes((MAX_X + 7) // 8, "little"), dtype=np.uint8)
        bit = np.unpackbits(packed, bitorder="little")[:MAX_X].astype(np.uint64)
        features |= bit << np.uint64(j)
        signed_turns = Fraction(tokens[2]) / 2
        signed_turns -= (signed_turns + Fraction(1, 2)).numerator // (signed_turns + Fraction(1, 2)).denominator
        columns.append({"index": j, "line_number": line_number, "line": line,
                        "signed_turns": str(signed_turns),
                        "signed_turn_units50": float(signed_turns * (1 << SCALE_BITS)),
                        "mask_sha256": hashlib.sha256(packed.tobytes()).hexdigest(),
                        "active_inputs": int(bit.sum())})
    words = phase.words(MAX_X)
    turns = np.zeros(MAX_X, dtype=np.longdouble)
    for j, word in enumerate(words):
        turns += word.astype(np.longdouble) * np.longdouble(2) ** (64 * j - phase.width)
    if turns[0] < np.longdouble(0.5):
        turns[0] += 1
    xs = np.arange(1, MAX_X + 1, dtype=np.longdouble)
    target = 1 / np.sqrt(xs)
    error = np.asarray((turns - target) * (1 << SCALE_BITS), dtype=np.float64)
    tolerance = np.asarray(target * (1 << (SCALE_BITS - 24)), dtype=np.float64)
    directory.mkdir(parents=True, exist_ok=True)
    np.save(directory / "features.npy", features)
    np.save(directory / "error.npy", error)
    np.save(directory / "tolerance.npy", tolerance)
    report = {"source_sha256": SOURCE_SHA, "extractor_sha256": sha(__file__),
              "evaluator_sha256": CHECKER_SHA, "domain_count": MAX_X,
              "feature_count": len(columns), "features": columns, "metadata": meta,
              "floating_baseline": {"minimum_slack_units50": float(np.min(tolerance - np.abs(error))),
                  "worst_relative_error_over_tolerance": float(np.max(np.abs(error) / tolerance))},
              "seconds": time.perf_counter() - started,
              "scope": "Every actual legal input, zero raw measurement record; LP discovery, not acceptance."}
    (directory / "features.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k:v for k,v in report.items() if k not in {"features", "metadata"}}, indent=2))


def materialize_rows(words, indices, n):
    return np.asarray((words[indices, None] >> np.arange(n, dtype=np.uint64)) & 1, dtype=np.float64)


def full_change(words, coefficients):
    result = np.zeros(len(words), dtype=np.float64)
    for j, a in enumerate(coefficients):
        if a:
            result += np.asarray((words >> np.uint64(j)) & 1, dtype=np.float64) * a
    return result


def pairs(directory, output):
    """Search the actual full-domain feature fibers for two-input obstructions."""
    metadata = json.loads((directory / "features.json").read_text())
    if metadata["source_sha256"] != SOURCE_SHA:
        raise ValueError("cache source mismatch")
    words = np.load(directory / "features.npy")
    err = np.load(directory / "error.npy")
    tol = np.load(directory / "tolerance.npy")
    n = metadata["feature_count"]
    rows = []
    for j in range(n):
        key = words & np.uint64(((1 << n) - 1) ^ (1 << j))
        order = np.argsort(key, kind="stable")
        same = key[order[1:]] == key[order[:-1]]
        left, right = order[:-1][same], order[1:][same]
        angle = metadata["features"][j]["signed_turn_units50"]
        residual = err - angle * ((words >> np.uint64(j)) & 1)
        gap = np.abs(residual[left] - residual[right]) - tol[left] - tol[right]
        winner = int(np.argmax(gap)) if len(gap) else None
        row = {"rotation": j, "equal_remaining_feature_pairs": len(gap),
               "gap_units50": None if winner is None else float(gap[winner]),
               "pair": None if winner is None else [int(left[winner])+1, int(right[winner])+1]}
        rows.append(row)
        print(json.dumps(row), flush=True)
    output.write_text(json.dumps({"status": "DISCOVERY_ONLY", "source_sha256": SOURCE_SHA,
                                 "script_sha256": sha(__file__), "rows": rows}, indent=2) + "\n")


def fit(directory, output, drops, max_iterations=20, mode="absolute"):
    import scipy
    from scipy.optimize import linprog
    features = json.loads((directory / "features.json").read_text())
    if features["source_sha256"] != SOURCE_SHA:
        raise ValueError("cache source mismatch")
    words = np.load(directory / "features.npy", mmap_mode="r")
    err = np.load(directory / "error.npy")
    tol = np.load(directory / "tolerance.npy")
    n = features["feature_count"]
    # Discovery variables are angle changes in 2^-50 turns; a removal sets one
    # change to the negative of the original signed angle modulo one turn.
    bounds = [(None, None)] * n + [(None, None)]
    forced = np.zeros(n)
    for j in drops:
        forced[j] = -features["features"][j]["signed_turn_units50"]
        bounds[j] = (forced[j], forced[j])
    initial_slack = tol - np.abs(err + full_change(words, forced))
    active = np.unique(np.r_[np.argpartition(initial_slack, 4000)[:4000],
                             np.linspace(0, len(words)-1, 1024, dtype=np.int64)])
    history = []
    solution = None
    dual_witness = None
    started = time.perf_counter()
    for iteration in range(max_iterations):
        A = materialize_rows(words, active, n)
        weight = np.ones(len(active)) if mode == "absolute" else tol[active]
        Aub = np.r_[np.c_[A, weight], np.c_[-A, weight]]
        bub = np.r_[tol[active]-err[active], tol[active]+err[active]]
        objective = np.zeros(n + 1)
        objective[-1] = -1
        res = linprog(objective, A_ub=Aub, b_ub=bub, bounds=bounds, method="highs",
                      options={"dual_feasibility_tolerance": 1e-9,
                               "primal_feasibility_tolerance": 1e-9})
        if res.x is None:
            history.append({"iteration": iteration, "status": int(res.status), "message": res.message})
            break
        delta = res.x[:n]
        error = err + full_change(words, delta)
        slack = tol - np.abs(error)
        objective_slack = slack if mode == "absolute" else slack / tol
        worst = int(np.argmin(objective_slack))
        entry = {"iteration": iteration, "active_constraints": len(active),
                 "lp_upper_bound": float(res.x[-1]),
                 "all_input_minimum_objective": float(objective_slack[worst]),
                 "all_input_minimum_slack_units50": float(slack.min()),
                 "worst_x": worst + 1,
                 "violations": int(np.count_nonzero(slack < 0))}
        history.append(entry)
        print(json.dumps({"drops": drops, **entry}), flush=True)
        solution = delta
        if mode == "absolute":
            dual = -res.ineqlin.marginals
            rows = []
            for i, v in enumerate(dual):
                if v > 1e-10:
                    sign = 1 if i < len(active) else -1
                    index = int(active[i % len(active)])
                    f = Fraction(float(v)).limit_denominator(1 << 24)
                    rows.append({"x": index + 1, "sign": sign,
                                 "weight": str(f), "feature_word": int(words[index])})
            residual = [sum((r["sign"] * Fraction(r["weight"])
                             * ((r["feature_word"] >> j) & 1) for r in rows), Fraction())
                        for j in range(n) if j not in drops]
            dual_witness = {"rows": rows, "sum_weights": str(sum((Fraction(r["weight"]) for r in rows), Fraction())),
                            "remaining_feature_residuals": [str(v) for v in residual],
                            "exact_feature_annihilation": not any(residual)}
        if res.x[-1] < -1e-5:
            # This restricted LP's negative upper bound already precludes an
            # all-input fit within this fixed feature language (floating claim).
            break
        if np.min(objective_slack) >= res.x[-1] - 1e-5:
            break
        new = np.argpartition(objective_slack, 1500)[:1500]
        larger = np.union1d(active, new)
        if len(larger) == len(active):
            break
        active = larger
    report = {"status": "DISCOVERY_ONLY", "source_sha256": SOURCE_SHA,
              "script_sha256": sha(__file__), "domain_count": len(words),
              "mode": mode, "removed_rotations": drops,
              "retained_rotation_count": n-len(drops), "history": history,
              "delta_turn_units50": None if solution is None else solution.tolist(),
              "dual_witness": dual_witness,
              "seconds": time.perf_counter()-started,
              "official_score": None,
              "runtime": {"python": sys.version, "numpy": np.__version__,
                          "scipy": scipy.__version__, "platform": platform.platform()},
              "scope": "Cutting-plane floating LP on actual source features. Complete exact certification required for any accepted candidate; a negative LP is numerical evidence, not an exact infeasibility proof."}
    output.write_text(json.dumps(report, indent=2) + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=["extract", "fit", "pairs"])
    ap.add_argument("--cache", type=Path, default=HERE / "scratch")
    ap.add_argument("--output", type=Path, default=HERE / "phase_refit.json")
    ap.add_argument("--drop", type=int, nargs="*", default=[])
    ap.add_argument("--iterations", type=int, default=20)
    ap.add_argument("--mode", choices=["absolute", "relative"], default="absolute")
    args = ap.parse_args()
    if args.action == "extract":
        extract(args.cache)
    elif args.action == "pairs":
        pairs(args.cache, args.output)
    else:
        fit(args.cache, args.output, args.drop, args.iterations, args.mode)


if __name__ == "__main__":
    main()
