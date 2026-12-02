"""Search the actual current circuit's larger temporal Clifford phase module.

Odd Z4 columns are real single-wire S phases; even columns are initial-cut
Z/CZ/NEG and quadratic phase gradients around existing CCX gates. Every data
column is an actual Boolean function, never a vector of record-ANF coefficients.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import io
import json
from pathlib import Path
import random
import sys
import time

import kickmix as km
import record_trace
from temporal_z4 import Z4Span


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def fit(text, circuit, region, values, window, checker_directory):
    start, end = region["start_index"], region["end_index"]
    module = Z4Span()
    entry = target = previous = None
    initial_added = False
    gradients = 0

    def even(mask, descriptors):
        module.add_column((0, mask), ("EVEN", tuple(descriptors)))

    def tap(state):
        nonlocal entry, target, previous, initial_added, gradients
        if state.start_index == start:
            entry = state
        if state.start_index == end + 1:
            if entry is None or entry.quantum != state.quantum:
                raise RuntimeError("region is not quantum identity on sampled all-record states")
            delta = {}
            for monomial in entry.phase.keys() | state.phase.keys():
                before = entry.phase.get(monomial, (0, 0, 0))
                after = state.phase.get(monomial, (0, 0, 0))
                if before[:2] != after[:2]:
                    raise RuntimeError("target is outside sign-repair fragment")
                value = before[2] ^ after[2]
                if value:
                    delta[monomial] = value
            guard = entry.classical[region["condition_bit"]] - {0}
            if not guard:
                raise RuntimeError("constant guard needs a deterministic phase target")
            target = delta.get(next(iter(guard)), 0)
            if delta != ({m: target for m in guard} if target else {}):
                raise RuntimeError("target does not factor through the saved guard")
        if not end < state.start_index <= end + window or state.stack_depth:
            return
        columns = tuple(q.get(0, 0) if not any(q) else None for q in state.quantum)
        for q, column in enumerate(columns):
            if column is not None:
                module.add_column((column, 0), ("S", state.start_index, q))
        if not initial_added:
            even(state.domain, [(state.start_index, ())])
            for a, column in enumerate(columns):
                if column is None:
                    continue
                even(column, [(state.start_index, (a,))])
                for b in range(a):
                    if columns[b] is not None:
                        even(column & columns[b], [(state.start_index, (b, a))])
            initial_added = True
        if previous is not None and previous[0] + 1 == state.start_index:
            old_index, old_line, old = previous
            tokens = old_line.split()
            if len(tokens) == 4 and tokens[0] == "CCX":
                _, _, t = [int(q[1:]) for q in tokens[1:]]
                if columns[t] is not None and old[t] is not None:
                    for j in range(circuit.num_qubits):
                        if j == t or columns[j] is None or old[j] is None:
                            continue
                        pair = tuple(sorted((t, j)))
                        even((old[t] & old[j]) ^ (columns[t] & columns[j]),
                             [(old_index, pair), (state.start_index, pair)])
                        gradients += 1
        previous = state.start_index, state.line, columns

    traced = record_trace.trace_program(text, qubit_count=circuit.num_qubits,
        bit_count=circuit.num_bits, input_qubits=list(range(22)), input_values=values,
        on_cut=tap, include_phase=True, checker_directory=checker_directory, max_seconds=240)
    if target is None:
        raise RuntimeError("target region not reached")
    solution = module.solve((0, target))
    return solution, {"sample_count": len(values), "window": window,
        "odd_rank": len(module.odd), "even_rank": len(module.even),
        "independent_carry_generators": module.carry_generators,
        "features_examined": module.columns_examined,
        "distinct_features": len(module.features), "ccx_gradients": gradients,
        "sample_target_in_module": solution is not None,
        "solution_terms": len(solution) if solution is not None else None,
        "data_carrier": "Exact Boolean functions of sampled x; only all-record-independent quantum probes admitted.",
        "trace": traced}


def emit(text, circuit, region, solution):
    coefficients = defaultdict(int)
    for feature, coefficient in solution:
        if feature[0] == "S":
            _, index, qubit = feature
            coefficients[index, (qubit,)] += coefficient
        elif coefficient % 2:
            for index, qubits in feature[1]:
                coefficients[index, tuple(qubits)] += 2
    additions = defaultdict(list)
    saved = circuit.num_bits
    for (index, qubits), coefficient in sorted(coefficients.items()):
        coefficient %= 4
        if not coefficient:
            continue
        if len(qubits) == 1:
            q = qubits[0]
            gate = f"Z q{q}" if coefficient == 2 else f"Z_POW q{q} {'0.5' if coefficient == 1 else '-0.5'}"
        else:
            assert coefficient == 2
            gate = "NEG" if not qubits else f"CZ q{qubits[0]} q{qubits[1]}"
        additions[index].append(f"{gate} if b{saved}")
    lines = []
    for index, line in enumerate(text.splitlines()):
        lines.extend(additions.get(index, ()))
        if index == region["start_index"]:
            lines.extend([f"BIT_STORE0 b{saved}", f"BIT_INVERT b{saved} if b{region['condition_bit']}"])
        if not region["start_index"] <= index <= region["end_index"]:
            lines.append(line)
    return "\n".join(lines) + "\n", sum(len(gates) for gates in additions.values())


def run(args):
    started = time.perf_counter()
    sources = {path: path.read_bytes() for path in
        [Path(__file__), Path(record_trace.__file__), HERE / "temporal_z4.py"]}
    raw = args.circuit.read_bytes()
    regions_raw = args.regions.read_bytes()
    data = json.loads(regions_raw)
    if hashlib.sha256(raw).hexdigest() != data["circuit_sha256"]:
        raise RuntimeError("regions belong to a different source")
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    text = str(circuit)
    regions = sorted(data["candidates"], key=lambda c: (-c["static_toffoli_like"], c["start_index"]))
    if args.start_index is not None:
        regions = [r for r in regions if r["start_index"] == args.start_index]
    regions = regions[:args.targets]
    rng = random.Random(361609)
    values = sorted(set(range(1, args.prefix + 1)) |
                    set(rng.sample(range(args.prefix + 1, 3133453), args.samples)))
    checker = record_trace.load_checker(args.checker_directory)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    attempts = []
    accepted = []

    def save():
        report = {"status": "FOUND_VERIFIED_TEMPORAL_CLIFFORD_REWRITE" if accepted else "NO_VERIFIED_Z4_REWRITE_IN_BOUNDED_SEARCH",
            "source_circuit_sha256": hashlib.sha256(raw).hexdigest(),
            "regions_sha256": hashlib.sha256(regions_raw).hexdigest(),
            "source_bindings": {path.name: hashlib.sha256(content).hexdigest() for path, content in sources.items()},
            "attempts": attempts, "accepted": accepted,
            "seconds": time.perf_counter() - started}
        (args.output_dir / "search_result.json").write_text(json.dumps(report, indent=2) + "\n")
        return report

    for region in regions:
        solution, evidence = fit(text, circuit, region, values, args.window, args.checker_directory)
        evidence.update({"start_index": region["start_index"], "end_index": region["end_index"],
                         "removed_toffoli_like": region["static_toffoli_like"]})
        attempts.append(evidence)
        print(json.dumps({k: v for k, v in evidence.items() if k != "trace"}), flush=True)
        if solution is None:
            evidence["status"] = "OUTSIDE_TESTED_Z4_MODULE"
            save()
            continue
        replacement, count = emit(text, circuit, region, solution)
        candidate = km.Circuit(replacement)
        candidate_path = args.output_dir / f"candidate_{region['start_index']:05d}.kmb"
        candidate.to_file(candidate_path, format="kmb")
        evidence["candidate_sha256"] = hashlib.sha256(candidate_path.read_bytes()).hexdigest()
        evidence["inserted_clifford_gates"] = count
        evidence["solution"] = solution
        try:
            proof = checker.check_file(candidate_path)
        except checker.Refused as error:
            evidence.update({"status": "REJECTED_FULL_DOMAIN_RECORD_CHECK", "reason": str(error)})
            print(evidence["status"], str(error), flush=True)
            candidate_path.unlink()
            save()
            continue
        sys.path.insert(0, str(args.phase_checker_directory))
        try:
            import check_exact_phase
            try:
                phase = check_exact_phase.check_file(candidate_path)
            except check_exact_phase.Refused as error:
                evidence.update({"status": "REJECTED_FULL_DOMAIN_PHASE_CHECK", "reason": str(error)})
                candidate_path.unlink()
                save()
                continue
        finally:
            sys.path.pop(0)
        evidence.update({"status": "PASS_FULL_DOMAIN_ALL_RECORDS_AND_PHASE",
                         "all_record_proof": proof, "exact_phase_proof": phase})
        accepted.append(str(candidate_path))
        candidate_path.with_suffix(".kmx").write_text(str(candidate))
        print(evidence["status"], str(candidate_path), flush=True)
        save()
    if (any(path.read_bytes() != content for path, content in sources.items()) or
            args.circuit.read_bytes() != raw or args.regions.read_bytes() != regions_raw):
        raise RuntimeError("source changed during search")
    return save()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path, default=ROOT / "phase/public_cache/invsqrt.kmb")
    parser.add_argument("--regions", type=Path, default=ROOT / "phase/current_balanced_regions.json")
    parser.add_argument("--output-dir", type=Path, default=HERE / "current_temporal_z4")
    parser.add_argument("--samples", type=int, default=4096)
    parser.add_argument("--prefix", type=int, default=4096)
    parser.add_argument("--window", type=int, default=600)
    parser.add_argument("--targets", type=int, default=8)
    parser.add_argument("--start-index", type=int)
    parser.add_argument("--checker-directory", type=Path, default=record_trace.DEFAULT_CHECKER_DIRECTORY)
    parser.add_argument("--phase-checker-directory", type=Path, default=record_trace.DEFAULT_CHECKER_DIRECTORY.parent / "invsqrt")
    result = run(parser.parse_args())
    print(result["status"], len(result["accepted"]))
