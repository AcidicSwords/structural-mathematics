"""Find and exactly check temporal Clifford representatives of real phase repairs.

Discovery may use explicit inputs; acceptance replays every legal input with
all symbolic measurement records in the retained interpreter. No sampled fit
is accepted. The original baseline and verifier sources are never modified.
"""
from __future__ import annotations

import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
import inspect
import json
from pathlib import Path
import random
import sys
import time
from types import MappingProxyType

HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parents[1]
sys.path.insert(0, str(COMPETITION / "structure_transport/phase"))
from phase_runtime import trace_program, load_checker, parse, reads_writes, Refused
from discover_balanced_repairs import dead_outputs, sign_difference
from exact_record_gate_cost import probability
from record_trace import CutState

BASELINE = "19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1"
MAXIMUM = 3133452


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class Span:
    def __init__(self):
        self.rows = {}
        self.features = []

    def reduce(self, value, expression=0):
        while value:
            pivot = value.bit_length() - 1
            row = self.rows.get(pivot)
            if row is None:
                break
            value ^= row[0]
            expression ^= row[1]
        return value, expression

    def add(self, value, feature):
        value, previous = self.reduce(value)
        if value:
            index = len(self.features)
            self.features.append(feature)
            self.rows[value.bit_length() - 1] = (value, previous ^ (1 << index))

    def solve(self, target):
        value, expression = self.reduce(target)
        if value:
            return None
        result = []
        while expression:
            low = expression & -expression
            result.append(self.features[low.bit_length() - 1])
            expression ^= low
        return result


def discover(circuit, values, max_span):
    text = str(circuit)
    lines = text.splitlines()
    pending, candidates = [], []
    rejected = Counter()
    cost = Fraction(0)
    prefix = {}
    probabilities = {}
    engine = load_checker().Engine((1 << len(values)) - 1)
    profile = {"maximum_nonzero_wires": 0, "maximum_record_free_affine_rank": 0}

    def tap(s):
        nonlocal pending, cost
        prefix[s.start_index] = cost
        op, args, cond = parse(s.line)
        if op in {"CCX", "CCZ", "CSWAP"}:
            guard = s.active
            if cond is not None:
                guard = engine.cmul(guard, s.classical[cond])
            if guard not in probabilities:
                probabilities[guard] = probability(guard)
            cost += probabilities[guard]
        profile["maximum_nonzero_wires"] = max(profile["maximum_nonzero_wires"], sum(bool(q) for q in s.quantum))
        if (profile["maximum_record_free_affine_rank"] < circuit.num_qubits
                and all(not any(q) for q in s.quantum)):
            b = Span()
            b.add(s.domain, None)
            for q in s.quantum:
                b.add(q.get(0, 0), None)
            rank = len(b.rows) - 1
            if rank > profile["maximum_record_free_affine_rank"]:
                profile.update(maximum_record_free_affine_rank=rank, affine_rank_cut=s.start_index,
                               affine_rank_witness_inputs=[values[i] for i in sorted(b.rows)])
        pending = [p for p in pending if s.start_index - p["start"] <= max_span]
        if s.stack_depth or s.active != frozenset({0}):
            return
        completed = []
        for p in pending:
            if s.start_index <= p["start"] + 1 or s.quantum != p["quantum"]:
                continue
            delta = sign_difference(p["phase"], s.phase)
            if delta is None or not delta or set(delta) != p["guard"] - {0} or len(set(delta.values())) != 1:
                continue
            start, end = p["start"], s.start_index - 1
            written = {b for line in lines[start:end+1] for b in reads_writes(line)[1]}
            changed = {b for b in written if p["classical"][b] != s.classical[b]}
            try:
                overwritten, unread = dead_outputs(lines, start, end, changed)
            except Refused:
                rejected["live_classical_outputs"] += 1
                continue
            paid = prefix[end+1] - prefix[start]
            candidates.append({"start": start, "end": end, "guard_bit": p["guard_bit"],
                               "guard": p["guard"], "target": next(iter(delta.values())),
                               "expected_paid": paid, "written": sorted(written),
                               "changed": sorted(changed), "overwritten": overwritten, "unread": unread,
                               "block_sha256": hashlib.sha256("\n".join(lines[start:end+1]).encode()).hexdigest()})
            completed.append(p)
        if completed:
            pending = [p for p in pending if p not in completed]
        if op == "CCX" and cond is not None:
            guard = s.classical[cond]
            if guard and guard != frozenset({0}):
                pending.append({"start": s.start_index, "guard_bit": cond, "guard": guard,
                                "quantum": s.quantum, "classical": s.classical, "phase": s.phase})

    traced = trace_program(text, qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                           input_qubits=list(range(22)), input_values=values,
                           on_cut=tap, include_phase=True, max_seconds=900)
    profile["expected_paid_total"] = str(cost)
    return candidates, {"trace": traced, "profile": profile, "rejected": dict(rejected)}


def observations(circuit, values, regions):
    forbidden = set()
    for r in regions:
        forbidden.update(range(r["start"] + 1, r["end"] + 1))
    latest = {}
    previous = None
    count = 0
    minimum = min(r["end"] for r in regions)

    def tap(s):
        nonlocal previous, count
        if s.start_index <= minimum or s.stack_depth or s.active != frozenset({0}) or s.start_index in forbidden:
            return
        columns = tuple(q.get(0, 0) if not any(q) else None for q in s.quantum)
        changed = range(len(columns)) if previous is None else [q for q in range(len(columns)) if columns[q] != previous[q]]
        previous = columns
        for a in changed:
            if columns[a] is None:
                continue
            for b in range(-1, len(columns)):
                if b == a or b >= 0 and columns[b] is None:
                    continue
                wires = (a,) if b < 0 else tuple(sorted((a, b)))
                value = columns[a] if b < 0 else columns[a] & columns[b]
                complement = bool(value & 1)
                if complement:
                    value ^= s.domain
                if value:
                    latest[value] = (s.start_index, wires, complement)
                count += 1
        latest[s.domain] = (s.start_index, (), False)

    traced = trace_program(str(circuit), qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                           input_qubits=list(range(22)), input_values=values, on_cut=tap, max_seconds=900)
    return latest, {"feature_evaluations": count, "unique_sample_features": len(latest), "trace": traced}


def solve(regions, latest):
    features = sorted(latest.items(), key=lambda v: v[1][0], reverse=True)
    span, position, solved = Span(), 0, []
    for region in sorted(regions, key=lambda r: r["end"], reverse=True):
        while position < len(features) and features[position][1][0] > region["end"]:
            value, feature = features[position]
            span.add(value, feature)
            position += 1
        solution = span.solve(region["target"])
        if solution is not None:
            solved.append({**region, "solution": solution})
    return solved, {"sample_span_rank": len(span.rows), "regions_solved_on_samples": len(solved)}


def trace_complete(circuit, callback):
    checker = load_checker()
    source, first = inspect.getsourcelines(checker.analyze)
    boundary, = [first + i for i, line in enumerate(source) if line.strip() == "t = line.split()"]
    if sys.gettrace() is not None:
        raise RuntimeError("Run outside another Python tracer")

    def tap(frame, event, arg):
        if frame.f_code is not checker.analyze.__code__:
            return None
        if event == "line" and frame.f_lineno == boundary:
            s = frame.f_locals
            callback(CutState(start_index=s["line_no"] - 1, line=s["line"],
                              quantum=tuple(MappingProxyType(q) for q in s["quantum"]),
                              classical=tuple(s["classical"]), active=s["active"],
                              stack_depth=len(s["stack"]), fresh_outcomes=s["outcomes"], domain=s["domain"],
                              phase=MappingProxyType(dict(s["e"].phase))))
        return tap

    sys.settrace(tap)
    try:
        return checker.analyze(str(circuit), qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                               input_qubits=list(range(22)), minimum=1, maximum=MAXIMUM, max_seconds=900)
    finally:
        sys.settrace(None)


def check_complete(circuit, proposals):
    starts, ends, features = defaultdict(list), defaultdict(list), defaultdict(list)
    states, accumulated, valid, witnesses = {}, {}, [], set()
    failures = defaultdict(list)
    for i, r in enumerate(proposals):
        starts[r["start"]].append(i)
        ends[r["end"] + 1].append(i)
        accumulated[i] = 0
        for cut, wires, complement in r["solution"]:
            features[cut].append((i, wires, complement))

    def failed(i, reason, mask=0):
        failures[i].append(reason)
        if mask:
            witnesses.add((mask & -mask).bit_length() - 1)

    def tap(s):
        for i in starts.get(s.start_index, ()):
            states[i] = (s.quantum, s.classical, s.phase)
        for i in ends.get(s.start_index, ()):
            r = proposals[i]
            q, c, phase = states.pop(i)
            for before, after in zip(q, s.quantum, strict=True):
                if before != after:
                    union = set(before) | set(after)
                    difference = 0
                    for monomial in union:
                        difference |= before.get(monomial, 0) ^ after.get(monomial, 0)
                    failed(i, "quantum boundary differs", difference)
            delta = sign_difference(phase, s.phase)
            if delta is None or set(delta) != r["guard"] - {0} or len(set(delta.values())) != 1:
                failed(i, "full-domain phase does not factor through the advertised guard")
            else:
                accumulated[i] ^= next(iter(delta.values()))
            changed = {b for b in r["written"] if c[b] != s.classical[b]}
            if not changed <= set(r["changed"]):
                failed(i, "new changed classical output")
        for i, wires, complement in features.get(s.start_index, ()):
            value = s.domain
            for q in wires:
                if any(s.quantum[q]):
                    difference = 0
                    for monomial, mask in s.quantum[q].items():
                        if monomial:
                            difference |= mask
                    failed(i, "observation is record-dependent", difference)
                value &= s.quantum[q].get(0, 0)
            accumulated[i] ^= value ^ (s.domain if complement else 0)

    trace = trace_complete(circuit, tap)
    for i, r in enumerate(proposals):
        if accumulated[i]:
            failed(i, "temporal identity fails on actual legal inputs", accumulated[i])
        if i not in failures:
            valid.append(r)
    return valid, {"full_domain_trace": trace, "proposals": len(proposals), "exact_valid_regions": len(valid),
                   "failures": {str(i): v for i, v in failures.items()}, "counterexample_inputs": sorted(witnesses)}


def choose_disjoint(regions):
    rows = sorted(regions, key=lambda r: r["end"])
    ends = [r["end"] for r in rows]
    best, choices = [Fraction(0)], [[]]
    for i, r in enumerate(rows):
        previous = bisect_left(ends, r["start"], 0, i)
        candidate = best[previous] + r["expected_paid"]
        if candidate > best[-1]:
            best.append(candidate)
            choices.append(choices[previous] + [r])
        else:
            best.append(best[-1])
            choices.append(choices[-1])
    return choices[-1], best[-1]


def emit(circuit, selected):
    additions, deleted = defaultdict(list), set()
    for i, r in enumerate(selected):
        saved = circuit.num_bits + i
        additions[r["start"]].extend([f"BIT_STORE0 b{saved}", f"BIT_INVERT b{saved} if b{r['guard_bit']}"])
        deleted.update(range(r["start"], r["end"] + 1))
        for cut, wires, complement in r["solution"]:
            opcode = ("NEG", "Z", "CZ")[len(wires)]
            additions[cut].append(opcode + "".join(f" q{q}" for q in wires) + f" if b{saved}")
            if complement:
                additions[cut].append(f"NEG if b{saved}")
    result = []
    for cut, line in enumerate(str(circuit).splitlines()):
        if cut in deleted and additions.get(cut) and cut not in {r["start"] for r in selected}:
            raise ValueError("Replacement observation lies inside a removed trajectory")
        result.extend(additions.get(cut, ()))
        if cut not in deleted:
            result.append(line)
    return "\n".join(result) + "\n"


def serial_region(r):
    return {key: (str(value) if isinstance(value, Fraction) else [hex(m) for m in sorted(value)]
                  if key == "guard" else hex(value) if key == "target" else value)
            for key, value in r.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--samples", type=int, default=4096)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--max-span", type=int, default=800)
    args = parser.parse_args()
    if sha(args.circuit) != BASELINE:
        raise ValueError("This experiment is bound to the selected Flouro baseline")
    import kickmix
    circuit = kickmix.Circuit.from_file(args.circuit)
    args.work.mkdir(parents=True, exist_ok=True)
    values = set(range(1, 1025)) | {MAXIMUM}
    values.update(random.Random(202612021).sample(range(1, MAXIMUM+1), args.samples))
    for b in range(22):
        values.update(x for x in range((1 << b)-3, (1 << b)+4) if 1 <= x <= MAXIMUM)
    history = []
    start = time.perf_counter()
    for iteration in range(args.rounds):
        inputs = sorted(values)
        regions, discovery = discover(circuit, inputs, args.max_span)
        _, potential = choose_disjoint(regions)
        print(json.dumps({"stage": "discovered", "round": iteration, "samples": len(inputs),
                          "regions": len(regions), "disjoint_paid_opportunity": str(potential), **discovery["profile"]}), flush=True)
        latest, observation = observations(circuit, inputs, regions)
        print(json.dumps({"stage": "observations", "round": iteration,
                          "unique_features": len(latest), "evaluations": observation["feature_evaluations"]}), flush=True)
        proposals, fitted = solve(regions, latest)
        print(json.dumps({"stage": "fitted", "round": iteration, **fitted}), flush=True)
        valid, exact = check_complete(circuit, proposals) if proposals else ([], {"counterexample_inputs": []})
        selected, savings = choose_disjoint(valid)
        report = {"iteration": iteration, "sample_inputs": inputs, "discovery": discovery,
                  "observation": observation, "fit": fitted, "exact": exact,
                  "selected": [serial_region(r) for r in selected], "expected_toffoli_saving": str(savings)}
        history.append(report)
        (args.work / f"round_{iteration:02d}.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({"stage": "full_domain_checked", "round": iteration, "valid_regions": len(valid),
                          "selected_regions": len(selected), "expected_saving": str(savings),
                          "new_witnesses": len(exact["counterexample_inputs"])}), flush=True)
        if selected:
            candidate = kickmix.Circuit(emit(circuit, selected))
            target = args.work / f"candidate_{iteration:02d}.kmb"
            candidate.to_file(target, format="kmb")
            candidate.to_file(args.work / f"candidate_{iteration:02d}.kmx")
            import certify_invsqrt
            certificate = certify_invsqrt.certify(target)
            report["candidate_sha256"] = sha(target)
            report["composite_certificate"] = certificate
            (args.work / f"round_{iteration:02d}.json").write_text(json.dumps(report, indent=2) + "\n")
            print(json.dumps({"stage": "accepted_complete_composite", "round": iteration,
                              "candidate": str(target), "saving": str(savings)}), flush=True)
        new = set(exact["counterexample_inputs"]) - values
        if not new:
            break
        values.update(new)
    result = {"source_sha256": BASELINE, "script_sha256": sha(__file__), "seconds": time.perf_counter()-start,
              "rounds": history, "scope": "Source-bound temporal Clifford replacements; only independently full-domain/all-record certified emitted candidates are accepted. No host cost improvement is claimed here."}
    (args.work / "search_receipt.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
