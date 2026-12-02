"""Actual-current-source multicut phase search using existing CCX gradients.

A feature G(q_after) XOR G(q_before), G=q_target*q_probe, can be
implemented by two conditional CZs around an already existing CCX. This
structured feature class avoids arbitrary interpolation over every time slice.
All candidates still require complete-domain, all-record and phase acceptance.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import random
import re
import sys
import time

import kickmix as km
import record_trace
from fit_temporal_phase import LinearSpan, emit


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
RESEARCH = record_trace.DEFAULT_CHECKER_DIRECTORY.parent


def separating_witness(span, target, values):
    """An explicit XOR of actual evaluation rows separating target from span."""
    residual, _ = span.reduce(target)
    if not residual:
        return None
    missing_pivot = residual.bit_length() - 1
    witness = 1 << missing_pivot
    for pivot in sorted(span.rows):
        row, _ = span.rows[pivot]
        if (row & witness).bit_count() & 1:
            witness |= 1 << pivot
    # Independent certificate check uses only exact dot products, not elimination.
    if (target & witness).bit_count() % 2 != 1:
        raise AssertionError("dual witness does not separate the target")
    if any((feature & witness).bit_count() & 1 for feature in span.seen):
        raise AssertionError("dual witness does not annihilate a generated feature")
    indices = [i for i in range(len(values)) if witness >> i & 1]
    return {"actual_inputs": [values[i] for i in indices],
            "sample_indices": indices, "row_count": len(indices),
            "all_generated_feature_parities": 0, "target_parity": 1,
            "independent_dot_product_check": True}


def fit(text, circuit, region, values, window, checker_directory=record_trace.DEFAULT_CHECKER_DIRECTORY):
    start, end = region["start_index"], region["end_index"]
    span = LinearSpan()
    entry = None
    target = None
    previous = None
    base_cut = None
    gradients = 0

    def tap(state):
        nonlocal entry, target, previous, base_cut, gradients
        if state.start_index == start:
            entry = state
        if state.start_index == end + 1:
            if entry is None or entry.quantum != state.quantum:
                raise RuntimeError("proposed region does not restore sampled quantum functions")
            delta = {}
            for monomial in entry.phase.keys() | state.phase.keys():
                before = entry.phase.get(monomial, (0, 0, 0))
                after = state.phase.get(monomial, (0, 0, 0))
                if before[:2] != after[:2]:
                    raise RuntimeError("region has fractional record-phase delta")
                if before[2] ^ after[2]:
                    delta[monomial] = before[2] ^ after[2]
            guard = entry.classical[region["condition_bit"]] - {0}
            if not guard:
                raise RuntimeError("guard has no nonconstant record coefficient")
            target = delta.get(next(iter(guard)), 0)
            expected = {m: target for m in guard} if target else {}
            if delta != expected:
                raise RuntimeError("record-phase delta does not factor through original guard")
        if not end < state.start_index <= end + window or state.stack_depth:
            return
        columns = tuple(q.get(0, 0) if not any(q) else None for q in state.quantum)
        if base_cut is None:
            base_cut = state.start_index
            span.add(state.domain, ((state.start_index, ()),))
            for a, value in enumerate(columns):
                if value is None:
                    continue
                span.add(value, ((state.start_index, (a,)),))
                for b in range(a):
                    if columns[b] is not None:
                        span.add(value & columns[b], ((state.start_index, (b, a)),))
        if previous is not None and previous[0] + 1 == state.start_index:
            old_index, old_line, old_columns = previous
            tokens = old_line.split()
            if len(tokens) == 4 and tokens[0] == "CCX":
                a, b, target_q = [int(q[1:]) for q in tokens[1:]]
                if columns[target_q] is not None and old_columns[target_q] is not None:
                    for other in range(circuit.num_qubits):
                        if other == target_q or columns[other] is None or old_columns[other] is None:
                            continue
                        before = old_columns[target_q] & old_columns[other]
                        after = columns[target_q] & columns[other]
                        pair = tuple(sorted((target_q, other)))
                        span.add(before ^ after, ((old_index, pair), (state.start_index, pair)))
                        gradients += 1
        previous = state.start_index, state.line, columns

    traced = record_trace.trace_program(text, qubit_count=circuit.num_qubits,
        bit_count=circuit.num_bits, input_qubits=list(range(22)), input_values=values,
        on_cut=tap, include_phase=True, max_seconds=240, checker_directory=checker_directory)
    if target is None:
        raise RuntimeError("target boundary not reached")
    grouped = span.solve(target)
    flattened = None
    if grouped is not None:
        parity = set()
        for group in grouped:
            for feature in group:
                if feature in parity:
                    parity.remove(feature)
                else:
                    parity.add(feature)
        flattened = sorted(parity)
    return flattened, {"window": window, "sample_count": len(values),
        "sample_rank": len(span.rows), "feature_count": span.examined,
        "unique_nonzero_features": len(span.seen), "ccx_gradient_features": gradients,
        "sample_target_in_span": flattened is not None,
        "solution_clifford_gates": len(flattened) if flattened is not None else None,
        "separating_witness": separating_witness(span, target, values) if flattened is None else None,
        "trace": traced}


def run(args):
    started = time.perf_counter()
    source = Path(__file__).read_bytes()
    dependency_paths = [Path(record_trace.__file__), HERE / "fit_temporal_phase.py"]
    dependencies = {path: path.read_bytes() for path in dependency_paths}
    raw = args.circuit.read_bytes()
    regions_raw = args.regions.read_bytes()
    data = json.loads(regions_raw)
    if hashlib.sha256(raw).hexdigest() != data["circuit_sha256"]:
        raise RuntimeError("region proposals bind another circuit")
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    text = str(circuit)
    regions = sorted(data["candidates"], key=lambda c: (-c["static_toffoli_like"], c["start_index"]))
    if args.start_index is not None:
        regions = [r for r in regions if r["start_index"] == args.start_index]
    regions = regions[:args.targets]
    rng = random.Random(361609)
    values = sorted(set(range(1, 129)) | set(rng.sample(range(129, 3133453), args.samples)))
    checker = record_trace.load_checker(args.checker_directory)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    attempts = []
    accepted = []

    def save():
        result = {"status": "FOUND_VERIFIED_REWRITE" if accepted else "NO_VERIFIED_REWRITE_IN_BOUNDED_SEARCH",
            "source_circuit_sha256": hashlib.sha256(raw).hexdigest(),
            "source_code_sha256": hashlib.sha256(source).hexdigest(),
            "regions_source_sha256": hashlib.sha256(regions_raw).hexdigest(),
            "dependency_bindings": {path.name: hashlib.sha256(content).hexdigest() for path, content in dependencies.items()},
            "attempts": attempts, "accepted": accepted, "seconds": time.perf_counter() - started,
            "novelty": "Known relational phase transport applied to actual current competition source; no general novelty claim."}
        (args.output_dir / "search_result.json").write_text(json.dumps(result, indent=2) + "\n")
        return result

    for region in regions:
        features, attempt = fit(text, circuit, region, values, args.window, args.checker_directory)
        attempt.update({"region_start_index": region["start_index"],
                        "region_end_index": region["end_index"],
                        "removed_static_toffoli_like": region["static_toffoli_like"]})
        attempts.append(attempt)
        print(json.dumps({k: v for k, v in attempt.items() if k not in {"trace", "separating_witness"}}), flush=True)
        if features is None:
            attempt["status"] = "OUTSIDE_TESTED_TEMPORAL_GRADIENT_SPAN"
            save()
            continue
        candidate = km.Circuit(emit(text, circuit, region, features))
        stem = f"candidate_{region['start_index']:05d}"
        candidate_path = args.output_dir / f"{stem}.kmb"
        candidate.to_file(candidate_path, format="kmb")
        (args.output_dir / f"{stem}.kmx").write_text(str(candidate))
        attempt["features"] = [{"cut_index": i, "qubits": list(q)} for i, q in features]
        attempt["candidate_sha256"] = hashlib.sha256(candidate_path.read_bytes()).hexdigest()
        try:
            proof = checker.check_file(candidate_path)
        except checker.Refused as error:
            attempt["status"] = "REJECTED_BY_COMPLETE_DOMAIN_RECORD_CHECK"
            attempt["reason"] = str(error)
            print(attempt["status"], str(error), flush=True)
            save()
            continue
        sys.path.insert(0, str(args.phase_checker_directory))
        try:
            import check_exact_phase
            try:
                phase = check_exact_phase.check_file(candidate_path)
            except check_exact_phase.Refused as error:
                attempt["status"] = "REJECTED_BY_COMPLETE_DOMAIN_PHASE_CHECK"
                attempt["reason"] = str(error)
                save()
                continue
        finally:
            sys.path.pop(0)
        attempt["status"] = "PASS_COMPLETE_DOMAIN_RECORDS_AND_PHASE"
        attempt["all_record_proof"] = proof
        attempt["exact_phase_proof"] = phase
        accepted.append(str(candidate_path))
        print(attempt["status"], str(candidate_path), flush=True)
        save()
    if (Path(__file__).read_bytes() != source or args.circuit.read_bytes() != raw or
            args.regions.read_bytes() != regions_raw or
            any(path.read_bytes() != content for path, content in dependencies.items())):
        raise RuntimeError("source changed during search")
    return save()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path, default=ROOT / "phase/public_cache/invsqrt.kmb")
    parser.add_argument("--regions", type=Path, default=ROOT / "phase/current_balanced_regions.json")
    parser.add_argument("--output-dir", type=Path, default=HERE / "current_temporal_gradients")
    parser.add_argument("--samples", type=int, default=4096)
    parser.add_argument("--window", type=int, default=600)
    parser.add_argument("--targets", type=int, default=8)
    parser.add_argument("--start-index", type=int)
    parser.add_argument("--checker-directory", type=Path, default=record_trace.DEFAULT_CHECKER_DIRECTORY)
    parser.add_argument("--phase-checker-directory", type=Path, default=RESEARCH / "invsqrt")
    args = parser.parse_args()
    result = run(args)
    print(result["status"], "accepted", len(result["accepted"]))
