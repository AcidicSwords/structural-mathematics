"""Move deferred repair phases to an already available earlier observation.

Discovery searches actual single- and pair-wire Boolean values after a repair's
classical guard first becomes available.  A fresh classical copy preserves that
exact guard.  No raw measurement outcome is predicted, removed or resampled.
An emitted whole circuit requires the frozen full-domain/all-record certificate.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
from pathlib import Path
import random

from trajectory_span import (BASELINE, MAXIMUM, choose_disjoint, discover, sha,
                             sign_difference, trace_complete, trace_program)


def find_past(circuit, regions, values):
    forbidden = set()
    by_bit = defaultdict(list)
    targets = defaultdict(list)
    for i, r in enumerate(regions):
        forbidden.update(range(r["start"] + 1, r["end"] + 1))
        by_bit[r["guard_bit"]].append(i)
        targets[r["target"]].append((i, False))
        targets[r["target"] ^ ((1 << len(values)) - 1)].append((i, True))
    available, proposals = {}, {}
    previous = None
    counters = Counter()

    def tap(s):
        nonlocal previous
        if s.stack_depth or s.active != frozenset({0}) or s.start_index in forbidden:
            return
        newly_available = False
        for bit, indices in by_bit.items():
            for i in indices:
                if i not in available and s.start_index < regions[i]["start"] and s.classical[bit] == regions[i]["guard"]:
                    available[i] = s.start_index
                    newly_available = True
        if not available:
            return
        columns = tuple(q.get(0, 0) if not any(q) else None for q in s.quantum)
        changed = (range(len(columns)) if previous is None or newly_available else
                   [q for q in range(len(columns)) if columns[q] != previous[q]])
        previous = columns
        for a in changed:
            if columns[a] is None:
                continue
            for b in range(-1, len(columns)):
                if b == a or b >= 0 and columns[b] is None:
                    continue
                value = columns[a] if b < 0 else columns[a] & columns[b]
                counters["observation_checks"] += 1
                for i, complement in targets.get(value, ()):
                    if i in proposals or i not in available or s.start_index >= regions[i]["start"]:
                        continue
                    proposals[i] = {**regions[i], "region_index": i,
                                    "guard_copy_cut": available[i], "observation_cut": s.start_index,
                                    "observation_wires": [a] if b < 0 else sorted((a, b)),
                                    "complement": complement}
    trace = trace_program(str(circuit), qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                          input_qubits=list(range(22)), input_values=values,
                          on_cut=tap, max_seconds=900)
    return list(proposals.values()), {"trace": trace, "guard_acquisitions": len(available),
                                      "sample_proposals": len(proposals), **dict(counters)}


def exact_check(circuit, proposals):
    starts, ends, copies, observations = (defaultdict(list) for _ in range(4))
    for i, p in enumerate(proposals):
        starts[p["start"]].append(i)
        ends[p["end"] + 1].append(i)
        copies[p["guard_copy_cut"]].append(i)
        observations[p["observation_cut"]].append(i)
    pending, values, failures = {}, {}, defaultdict(list)

    def tap(s):
        for i in copies.get(s.start_index, ()):
            p = proposals[i]
            if s.classical[p["guard_bit"]] != p["guard"] or s.stack_depth or s.active != frozenset({0}):
                failures[i].append("earlier guard acquisition differs")
        for i in observations.get(s.start_index, ()):
            p = proposals[i]
            v = s.domain
            for wire in p["observation_wires"]:
                if any(s.quantum[wire]):
                    failures[i].append("earlier observation depends on raw records")
                v &= s.quantum[wire].get(0, 0)
            values[i] = v ^ (s.domain if p["complement"] else 0)
        for i in starts.get(s.start_index, ()):
            pending[i] = (s.quantum, s.classical, s.phase)
        for i in ends.get(s.start_index, ()):
            p = proposals[i]
            quantum, classical, phase = pending.pop(i)
            difference = sign_difference(phase, s.phase)
            if quantum != s.quantum or difference is None or set(difference) != p["guard"] - {0} or len(set(difference.values())) != 1:
                failures[i].append("whole repair boundary or record-phase factorization differs")
                continue
            changed = {b for b in p["written"] if classical[b] != s.classical[b]}
            if not changed <= set(p["changed"]):
                failures[i].append("new live classical output")
            delta = next(iter(difference.values())) ^ values[i]
            if delta:
                failures[i].append({"reason": "earlier observation differs on the complete input domain",
                                    "first_counterexample": (delta & -delta).bit_length() - 1})
    trace = trace_complete(circuit, tap)
    return [p for i, p in enumerate(proposals) if i not in failures], {
        "complete_trace": trace, "proposals": len(proposals),
        "exact_valid_regions": len(proposals) - len(failures),
        "failures": dict(failures)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--samples", type=int, default=4096)
    args = parser.parse_args()
    if sha(args.source) != BASELINE:
        raise ValueError("Unexpected baseline source")
    import kickmix
    circuit = kickmix.Circuit.from_file(args.source)
    lines = str(circuit).splitlines()
    values = sorted(set(range(1, 1025)) | {MAXIMUM} |
                    set(random.Random(202612026).sample(range(1, MAXIMUM + 1), args.samples)))
    regions, discovery = discover(circuit, values, 1200)
    proposals, proposed = find_past(circuit, regions, values)
    print(json.dumps({"stage": "past_observations", **{k: v for k, v in proposed.items() if k != "trace"}}), flush=True)
    valid, checked = exact_check(circuit, proposals)
    selected, saving = choose_disjoint(valid)
    report = {"status": "NO_PAID_SAVING_IN_DECLARED_PAST_OBSERVATION_SEARCH" if not selected else
                        "EXACT_PAST_IDENTITIES_REQUIRE_GLOBAL_COMPOSITION_CHECK",
              "source_sha256": BASELINE, "script_sha256": sha(__file__),
              "discovery": discovery, "candidate_regions": len(regions),
              "past_observations": proposed, "exact_check": checked,
              "selected_regions": len(selected), "exact_expected_paid_saving": str(saving),
              "scope": "Single- or pair-wire earlier observations with an already available exact "
                       "classical guard. This finite search is not an impossibility theorem."}
    args.work.mkdir(parents=True, exist_ok=True)
    path = args.work / "past_phase.json"
    if selected:
        insertions = defaultdict(list)
        blocks = {p["start"]: p for p in selected}
        for index, p in enumerate(selected):
            record = circuit.num_bits + index
            insertions[p["guard_copy_cut"]].extend([
                f"BIT_STORE0 b{record}", f"BIT_INVERT b{record} if b{p['guard_bit']}"])
            if p["complement"]:
                insertions[p["observation_cut"]].append(f"NEG if b{record}")
            insertions[p["observation_cut"]].append(
                ("Z" if len(p["observation_wires"]) == 1 else "CZ") +
                "".join(f" q{q}" for q in p["observation_wires"]) + f" if b{record}")
        output, index = [], 0
        while index < len(lines):
            output.extend(insertions.get(index, ()))
            if index in blocks:
                index = blocks[index]["end"] + 1
            else:
                output.append(lines[index])
                index += 1
        candidate = kickmix.Circuit("\n".join(output) + "\n")
        target = args.work / "invsqrt.kmb"
        candidate.to_file(target, format="kmb")
        candidate.to_file(args.work / "invsqrt.kmx")
        import certify_invsqrt
        from exact_record_gate_cost import count
        report["composite_certificate"] = certify_invsqrt.certify(target)
        report["exact_gate_cost"] = count(target)
        report["candidate_sha256"] = sha(target)
        report["status"] = "PASS_FULL_DOMAIN_ALL_RECORDS_PAST_PHASE_COMPOSITION"
        report["selected"] = [{k: str(v) if isinstance(v, Fraction) else v for k, v in p.items()
                               if k not in {"target", "guard"}} for p in selected]
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("status", "selected_regions", "exact_expected_paid_saving")}), flush=True)


if __name__ == "__main__":
    main()
