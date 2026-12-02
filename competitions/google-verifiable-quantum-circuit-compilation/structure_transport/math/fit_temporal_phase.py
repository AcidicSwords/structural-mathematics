"""Try a source-bound multicut Clifford replacement of a real repair macro.

Discovery uses explicit actual inputs and exact symbolic measurement records.
Acceptance always reruns the original complete-domain record checker and the
independent exact target-phase checker on the emitted binary artifact.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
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


HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[1]
RESEARCH = record_trace.DEFAULT_CHECKER_DIRECTORY.parent
DEFAULT_CIRCUIT = RESEARCH / "invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb"


class LinearSpan:
    def __init__(self):
        self.rows = {}
        self.features = []
        self.seen = set()
        self.examined = 0

    def reduce(self, value, expression=0):
        while value:
            pivot = value.bit_length() - 1
            if pivot not in self.rows:
                break
            row, rhs = self.rows[pivot]
            value ^= row
            expression ^= rhs
        return value, expression

    def add(self, value, feature):
        self.examined += 1
        if not value or value in self.seen:
            return
        self.seen.add(value)
        residual, previous = self.reduce(value)
        if not residual:
            return
        index = len(self.features)
        self.features.append(feature)
        self.rows[residual.bit_length() - 1] = (residual, previous ^ (1 << index))

    def solve(self, value):
        residual, expression = self.reduce(value)
        if residual:
            return None
        return [self.features[i] for i in range(len(self.features)) if expression >> i & 1]


def propose(text, circuit, macro, values):
    start, end = macro["start_index"], macro["end_index"]
    span = LinearSpan()
    target = None
    previous = None
    cuts = 0

    def tap(state):
        nonlocal target, previous, cuts
        if state.start_index == start:
            target = 0
            for monomial in macro["certificate"]["phase_ANF"]:
                term = state.domain
                for bit, qubit in enumerate(macro["local_qubits"]):
                    if monomial >> bit & 1:
                        q = state.quantum[qubit]
                        if any(q):
                            raise RuntimeError("target entry is not record-independent")
                        term &= q.get(0, 0)
                target ^= term
        if state.start_index <= end or state.stack_depth:
            return
        columns = tuple(q.get(0, 0) if not any(q) else None for q in state.quantum)
        changed = range(len(columns)) if previous is None else [i for i, value in enumerate(columns) if value != previous[i]]
        if previous is None:
            span.add(state.domain, (state.start_index, ()))
        touched = set(changed)
        for q in touched:
            if columns[q] is None:
                continue
            span.add(columns[q], (state.start_index, (q,)))
            for other in range(len(columns)):
                if other == q or columns[other] is None or other in touched and other < q:
                    continue
                pair = tuple(sorted((q, other)))
                span.add(columns[q] & columns[other], (state.start_index, pair))
        cuts += 1
        previous = columns

    traced = record_trace.trace_program(text, qubit_count=circuit.num_qubits,
                                       bit_count=circuit.num_bits, input_qubits=list(range(22)),
                                       input_values=values, on_cut=tap, max_seconds=240)
    if target is None:
        raise RuntimeError("did not encounter target macro")
    solution = span.solve(target)
    return solution, {"sample_count": len(values), "rank": len(span.rows),
                      "unique_nonzero_features": len(span.seen),
                      "features_examined": span.examined, "eligible_cuts": cuts,
                      "sample_target_in_span": solution is not None,
                      "solution_phase_gates": len(solution) if solution is not None else None,
                      "trace": traced}


def emit(text, circuit, macro, features):
    lines = text.splitlines()
    start, end = macro["start_index"], macro["end_index"]
    guard = macro["condition_bit"]
    saved = circuit.num_bits
    additions = defaultdict(list)
    for index, qubits in features:
        gate = {0: "NEG", 1: "Z", 2: "CZ"}[len(qubits)]
        operands = " ".join(f"q{q}" for q in qubits)
        additions[index].append(f"{gate}{' ' + operands if operands else ''} if b{saved}")
    emitted = []
    for index, line in enumerate(lines):
        emitted.extend(additions.get(index, ()))
        if index == start:
            emitted.extend([f"BIT_STORE0 b{saved}", f"BIT_INVERT b{saved} if b{guard}"])
        if not start <= index <= end:
            emitted.append(line)
    return "\n".join(emitted) + "\n"


def run(circuit_path, macro_path, output_dir, initial_samples=512, rounds=16):
    started = time.perf_counter()
    raw, macro_raw = circuit_path.read_bytes(), macro_path.read_bytes()
    macro = json.loads(macro_raw)
    if hashlib.sha256(raw).hexdigest() != macro["source_circuit_sha256"]:
        raise RuntimeError("macro certificate does not belong to source circuit")
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    text = str(circuit)
    if [str(q) for q in circuit.register_data["x"]] != [f"q{i}" for i in range(22)]:
        raise RuntimeError("unexpected source input register")
    if hashlib.sha256("\n".join(text.splitlines()[:macro["start_index"]]).encode()).hexdigest() != macro["source_prefix_sha256"]:
        raise RuntimeError("source prefix does not match macro certificate")
    output_dir.mkdir(parents=True, exist_ok=True)
    generator = random.Random(83375)
    values = sorted(set([1, 2, 3, 4, 7, 8, 15, 16, 3133452] + generator.sample(range(1, 3133453), initial_samples)))
    checker = record_trace.load_checker()
    attempts = []
    accepted = None
    for iteration in range(rounds):
        solution, evidence = propose(text, circuit, macro, values)
        evidence["iteration"] = iteration
        attempts.append(evidence)
        print(json.dumps({k: v for k, v in evidence.items() if k != "trace"}), flush=True)
        if solution is None:
            evidence["status"] = "TARGET_OUTSIDE_SAMPLED_FEATURE_SPAN"
            break
        candidate_text = emit(text, circuit, macro, solution)
        candidate = km.Circuit(candidate_text)
        candidate_path = output_dir / f"candidate_{iteration:02d}.kmb"
        candidate.to_file(candidate_path, format="kmb")
        (output_dir / f"candidate_{iteration:02d}.kmx").write_text(str(candidate))
        evidence["features"] = [{"cut_index": index, "qubits": list(qubits)} for index, qubits in solution]
        evidence["candidate_sha256"] = hashlib.sha256(candidate_path.read_bytes()).hexdigest()
        try:
            checked = checker.check_file(candidate_path)
        except checker.Refused as error:
            evidence["status"] = "REJECTED_FULL_DOMAIN"
            evidence["reason"] = str(error)
            print(evidence["status"], str(error), flush=True)
            found = re.search(r"x=(\d+)", str(error))
            if not found:
                break
            witness = int(found[1])
            if witness in values:
                evidence["status"] = "INTERNAL_SAMPLE_OR_EMISSION_INCONSISTENCY"
                break
            values.append(witness)
            values.sort()
            continue
        evidence["all_record_check"] = checked
        sys.path.insert(0, str(RESEARCH / "invsqrt"))
        try:
            import check_exact_phase
            phase = check_exact_phase.check_file(candidate_path)
        finally:
            sys.path.pop(0)
        evidence["phase_check"] = phase
        evidence["status"] = "PASS_FULL_DOMAIN_ALL_RECORDS_AND_PHASE"
        accepted = str(candidate_path)
        break
    report = {"status": "FOUND_VALID_TEMPORAL_REWRITE" if accepted else "NO_VALID_REWRITE_IN_BOUNDED_SEARCH",
              "accepted_circuit": accepted, "source_circuit_sha256": hashlib.sha256(raw).hexdigest(),
              "macro_certificate_sha256": hashlib.sha256(macro_raw).hexdigest(),
              "source_macro_start_index": macro["start_index"],
              "source_macro_end_index": macro["end_index"],
              "source_macro_opcounts": dict(Counter(line.split()[0] for line in text.splitlines()[macro['start_index']:macro['end_index']+1] if line.strip())),
              "attempts": attempts, "elapsed_seconds": time.perf_counter() - started,
              "source_code_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "scope": "Actual-source temporal Clifford feature search. Samples discover candidates; acceptance requires independent full-domain exact checkers. No claim of novelty for relational phase transport."}
    if circuit_path.read_bytes() != raw or macro_path.read_bytes() != macro_raw:
        raise RuntimeError("source changed during discovery")
    (output_dir / "search_result.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path, default=DEFAULT_CIRCUIT)
    parser.add_argument("--macro", type=Path, default=RESEARCH / "math_bridge/macro_domains/macro_08375.json")
    parser.add_argument("--output-dir", type=Path, default=HERE / "temporal_08375")
    parser.add_argument("--samples", type=int, default=512)
    parser.add_argument("--rounds", type=int, default=16)
    args = parser.parse_args()
    result = run(args.circuit, args.macro, args.output_dir, args.samples, args.rounds)
    print(json.dumps({k: v for k, v in result.items() if k != "attempts"}, indent=2))
