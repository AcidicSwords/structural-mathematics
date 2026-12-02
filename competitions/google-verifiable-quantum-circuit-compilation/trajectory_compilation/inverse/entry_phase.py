"""Replace whole actual repair trajectories by entry-chart phase observations.

The phase representative may be quadratic (Clifford only), or one product of
three linear forms modulo quadratics. Every identity is checked on all legal
inputs with exact symbolic record coefficients before whole-circuit checking.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random

import contextual_layer as context
from trajectory_span import (BASELINE, MAXIMUM, Span, sha, discover, sign_difference,
                             trace_complete, choose_disjoint, probability)


def fit(target, columns, local_wires, domain, values):
    sampled = {q: context.pack_samples(v, values) for q, v in columns.items()}
    target_sample = context.pack_samples(target, values)
    base = Span()
    base.add((1 << len(values))-1, ())
    for q, value in sampled.items():
        base.add(value, (q,))
    for a, b in combinations(sampled, 2):
        base.add(sampled[a] & sampled[b], (a, b))
    residue, base_expression = base.reduce(target_sample)

    def exact(free_features, cubic):
        actual = 0
        for term in free_features:
            value = domain
            for q in term:
                value &= columns[q]
            actual ^= value
        if cubic:
            a, b, third = cubic
            parity = 0
            for q in third:
                parity ^= columns[q]
            actual ^= columns[a] & columns[b] & parity
        return actual == target

    def features(expression):
        return [base.features[i] for i in range(len(base.features)) if expression >> i & 1]

    if not residue:
        free = features(base_expression)
        if exact(free, None):
            return {"free": free, "cubic": None, "paid_gates": 0, "sample_rank": len(base.rows)}
    for a, b in combinations([q for q in local_wires if q in columns], 2):
        product = sampled[a] & sampled[b]
        third_span = Span()
        for q in sampled:
            r, expression = base.reduce(product & sampled[q])
            third_span.add(r, (q, expression))
        solved = third_span.solve(residue)
        if solved is None:
            continue
        expression = base_expression
        third = []
        for q, term in solved:
            third.append(q)
            expression ^= term
        if not any(q not in (a, b) for q in third):
            continue
        free = features(expression)
        cubic = (a, b, third)
        if exact(free, cubic):
            return {"free": free, "cubic": cubic, "paid_gates": 1, "sample_rank": len(base.rows)}
    return None


def phase_gates(fitted, guard):
    gates = []
    for term in fitted["free"]:
        gates.append(("NEG", "Z", "CZ")[len(term)] + "".join(f" q{q}" for q in term) + f" if b{guard}")
    if fitted["cubic"]:
        a, b, third = fitted["cubic"]
        pivot = next(q for q in third if q not in (a, b))
        frame = [f"CX q{q} q{pivot}" for q in third if q != pivot]
        gates.extend(frame)
        gates.append(f"CCZ q{a} q{b} q{pivot} if b{guard}")
        gates.extend(reversed(frame))
    return gates


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", required=True, type=Path)
    p.add_argument("--work", required=True, type=Path)
    p.add_argument("--samples", type=int, default=4096)
    args = p.parse_args()
    if sha(args.source) != BASELINE:
        raise ValueError("Unexpected source")
    import kickmix
    circuit = kickmix.Circuit.from_file(args.source)
    lines = str(circuit).splitlines()
    values = sorted(set(range(1, 1025)) | {MAXIMUM} |
                    set(random.Random(202612025).sample(range(1, MAXIMUM+1), args.samples)))
    regions, discovery = discover(circuit, values, 1200)
    starts = {r["start"]: i for i, r in enumerate(regions)}
    ends = {}
    for i, r in enumerate(regions):
        ends.setdefault(r["end"]+1, []).append(i)
    pending, valid, refusal = {}, [], {}
    attempts = 0

    def tap(s):
        nonlocal attempts
        if s.start_index in starts:
            i = starts[s.start_index]
            pending[i] = (s.quantum, s.phase)
        for i in ends.get(s.start_index, ()):
            r = regions[i]
            quantum, phase = pending.pop(i)
            delta = sign_difference(phase, s.phase)
            if quantum != s.quantum or delta is None or set(delta) != r["guard"] - {0} or len(set(delta.values())) != 1:
                refusal[i] = "complete-domain boundary or record factorization differs"
                continue
            target = next(iter(delta.values()))
            columns = {q: row.get(0, 0) for q, row in enumerate(quantum) if not any(row) and row.get(0, 0)}
            local_wires = sorted({int(t[1:]) for line in lines[r["start"]:r["end"]+1]
                                  for t in line.split() if t.startswith("q")})
            fitted = fit(target, columns, local_wires, s.domain, values)
            attempts += 1
            if fitted:
                original = r["expected_paid"]
                replacement = probability(r["guard"]) * fitted["paid_gates"]
                if original > replacement:
                    valid.append({"start": r["start"], "end": r["end"], "guard_bit": r["guard_bit"],
                                  "expected_paid": original-replacement, "original_expected_paid": str(original),
                                  "replacement_expected_paid": str(replacement),
                                  "original_block_sha256": r["block_sha256"], "fitted": fitted,
                                  "gates": phase_gates(fitted, r["guard_bit"]),
                                  "identity_all_legal_inputs": True, "record_factorization_exact": True})
                    print(json.dumps({"stage": "exact_phase_representative", "start": r["start"], "end": r["end"],
                                      "old_expected": str(original), "new_expected": str(replacement),
                                      "free_phase_gates": len(fitted["free"]), "cubic": fitted["cubic"]}), flush=True)
            if attempts % 25 == 0:
                print(json.dumps({"stage": "entry_chart_progress", "checked_regions": attempts, "valid_savings": len(valid)}), flush=True)

    traced = trace_complete(circuit, tap)
    selected, saving = choose_disjoint(valid)
    output, position = [], 0
    for block in selected:
        output.extend(lines[position:block["start"]])
        output.extend(block["gates"])
        position = block["end"]+1
    output.extend(lines[position:])
    args.work.mkdir(parents=True, exist_ok=True)
    report = {"status": "EXACT_ENTRY_IDENTITIES_REQUIRE_GLOBAL_COMPOSITION_CHECK", "source_sha256": BASELINE,
              "script_sha256": sha(__file__), "discovery": discovery, "complete_trace": traced,
              "candidate_regions": len(regions), "checked_regions": attempts, "refused": refusal,
              "valid_representatives": len(valid), "selected_regions": len(selected),
              "exact_expected_saving": str(saving),
              "blocks": [{k: str(v) if isinstance(v, Fraction) else v for k,v in r.items()} for r in selected]}
    (args.work / "entry_phase.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"stage": "full_domain_finished", "selected": len(selected), "saving": str(saving)}), flush=True)
    if selected:
        candidate = kickmix.Circuit("\n".join(output) + "\n")
        path = args.work / "invsqrt.kmb"
        candidate.to_file(path, format="kmb")
        candidate.to_file(args.work / "invsqrt.kmx")
        import certify_invsqrt
        from exact_record_gate_cost import count
        report["composite_certificate"] = certify_invsqrt.certify(path)
        report["exact_gate_cost"] = count(path)
        report["candidate_sha256"] = sha(path)
        report["status"] = "PASS_FULL_DOMAIN_ALL_RECORDS_ENTRY_PHASE_COMPOSITION"
        (args.work / "entry_phase.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({"status": report["status"], "candidate_sha256": report["candidate_sha256"],
                          "saving": str(saving), "expected": report["exact_gate_cost"]["expected"]}), flush=True)


if __name__ == "__main__":
    main()
