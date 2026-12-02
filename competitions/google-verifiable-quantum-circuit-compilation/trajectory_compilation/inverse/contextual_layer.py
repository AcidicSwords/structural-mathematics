"""Extend a real reachable quadratic map to an in-place reversible transvection.

The observer is the quotient by a proposed update direction w. We seek a
quadratic g on that quotient with g=f on every actual reachable input. Then
x -> x+w*g(x) is an involution on the whole ambient Boolean cube, while its
restriction implements the required f update. All accepted equality checks
use complete truth tables; discovery samples only propose coefficients.
"""
from __future__ import annotations
import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random
import sys

import numpy as np

import contract_and_layers as local
from trajectory_span import BASELINE, MAXIMUM, Span, sha, trace_complete


def inspect_failed_window(lines, start, qubits, limit):
    captured = {}

    def trace(frame, event, arg):
        if frame.f_code is local.extract.__code__ and event == "return":
            captured.update(frame.f_locals)
            captured["return_value"] = arg
        return trace

    if sys.gettrace() is not None:
        raise RuntimeError("Introspection requires no active tracer")
    sys.settrace(trace)
    try:
        local.extract(lines, start, qubits, limit)
    finally:
        sys.settrace(None)
    if captured.get("return_value") is not None:
        return None
    s = captured
    if s.get("measured") is None or any(s["stacks"]) or s["qs"][0] != s["qs"][1]:
        return None
    end = s["end"] - 1 if s["op"] not in {
        "X", "CX", "SWAP", "HMR", "Z", "CZ", "NEG", "R", "BIT_STORE0", "BIT_STORE1",
        "BIT_INVERT", "PUSH_CONDITION", "POP_CONDITION"} else s["end"]
    target = s["target"]
    if s["qs"][0][target]:
        return None
    written = set(s["bits"][0]) | set(s["bits"][1])
    try:
        overwritten, unread = local.dead_outputs(lines, start, end, written)
    except local.Refused:
        return None
    return {"start": start, "end": end, "target": target, "controls": [s["ca"], s["cb"]],
            "map": s["qs"][0], "phases": s["phases"], "written_bits": sorted(written),
            "unconditional_overwrites": overwritten, "unread_bits": unread}


def chart_at(circuit, cut):
    chart = {}

    class Reached(Exception):
        pass

    def tap(s):
        if s.start_index == cut:
            if s.stack_depth or any(any(q) for q in s.quantum):
                raise ValueError("This chart requires record-free quantum coordinates outside condition scopes")
            chart.update(domain=s.domain, quantum=[q.get(0, 0) for q in s.quantum])
            raise Reached()

    try:
        trace_complete(circuit, tap)
    except Reached:
        pass
    if not chart:
        raise ValueError("Cut was not reached")
    return chart


def evaluate(polynomial, columns, domain):
    result = 0
    for monomial in polynomial:
        term = domain
        while monomial:
            low = monomial & -monomial
            term &= columns[low.bit_length() - 1]
            monomial ^= low
        result ^= term
    return result


def pack_samples(mask, values):
    raw = np.frombuffer(mask.to_bytes((MAXIMUM+8)//8, "little"), dtype=np.uint8)
    bits = np.unpackbits(raw, bitorder="little")[values]
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")


def factor_quadratic(polynomial, variables):
    remaining = set(polynomial)
    factors = []
    while True:
        edge = next((m for m in sorted(remaining) if m.bit_count() == 2), None)
        if edge is None:
            break
        p, q = [i for i in range(variables) if edge >> i & 1]
        a, b = 1 << p, 1 << q
        for j in range(variables):
            if j in (p, q):
                continue
            if (1 << q) | (1 << j) in remaining:
                a ^= 1 << j
            if (1 << p) | (1 << j) in remaining:
                b ^= 1 << j
        product = local.pmul({1 << j for j in range(variables) if a >> j & 1},
                             {1 << j for j in range(variables) if b >> j & 1})
        remaining ^= product
        factors.append((a, b))
    if any(m.bit_count() > 1 for m in remaining):
        raise ValueError("Quadratic factorization left a nonlinear residue")
    rebuilt = set(remaining)
    for a, b in factors:
        rebuilt ^= local.pmul({1 << j for j in range(variables) if a >> j & 1},
                              {1 << j for j in range(variables) if b >> j & 1})
    if rebuilt != set(polynomial):
        raise ValueError("Quadratic factorization identity failed")
    return factors, remaining


def pair_gates(a, b, coordinates, target):
    for p, q in combinations(range(len(coordinates)), 2):
        aa = ((a >> p) & 1) | (((a >> q) & 1) << 1)
        bb = ((b >> p) & 1) | (((b >> q) & 1) << 1)
        if aa and bb and aa != bb:
            break
    else:
        raise ValueError("The two factors are not independent")
    pivots = [coordinates[p], coordinates[q]]
    matrix = [aa, bb]
    undo = []
    for j in range(2):
        r = next(i for i in range(j, 2) if matrix[i] >> j & 1)
        if r != j:
            matrix[r], matrix[j] = matrix[j], matrix[r]
            undo.append(f"SWAP q{pivots[r]} q{pivots[j]}")
        for i in range(2):
            if i != j and matrix[i] >> j & 1:
                matrix[i] ^= matrix[j]
                undo.append(f"CX q{pivots[j]} q{pivots[i]}")
    frame = list(reversed(undo))
    for i, form in enumerate((a, b)):
        for j, wire in enumerate(coordinates):
            if j not in (p, q) and form >> j & 1:
                frame.append(f"CX q{wire} q{pivots[i]}")
    return frame + [f"CCX q{pivots[0]} q{pivots[1]} q{target}"] + list(reversed(frame))


def build_layer(window, chart, sample_count):
    target = window["target"]
    if chart["quantum"][target]:
        return {"status": "ENTRY_TARGET_NOT_CLEAN"}, None
    wires = [i for i in range(len(chart["quantum"])) if i != target]
    columns = [chart["quantum"][wire] for wire in wires]
    domain = chart["domain"]
    if any(evaluate(p, columns, domain) for p in window["phases"]):
        return {"status": "ACTUAL_RECORD_PHASE_IS_NOT_ZERO"}, None
    n = len(wires)
    rows = [window["map"][wire] & ((1 << n) - 1) for wire in wires]
    constant = sum(((window["map"][wire] >> n) & 1) << i for i, wire in enumerate(wires))
    direction = sum(((window["map"][wire] >> (n+1)) & 1) << i for i, wire in enumerate(wires))
    inv = local.inverse(rows)
    if inv is None:
        return {"status": "SINGULAR_AFFINE_PART"}, None
    w = sum(((row & direction).bit_count() & 1) << i for i, row in enumerate(inv))
    if not w:
        return {"status": "ZERO_DIRECTION_USE_UNIVERSAL_CONTRACTOR"}, None
    pivot = (w & -w).bit_length() - 1
    indices = [i for i in range(n) if i != pivot]
    quotient = [columns[i] ^ (columns[pivot] if w >> i & 1 else 0) for i in indices]
    ca, cb = [wires.index(q) for q in window["controls"]]
    wanted = columns[ca] & columns[cb]
    values = sorted(set(range(1, 1025)) | {MAXIMUM} |
                    set(random.Random(202612023).sample(range(1, MAXIMUM+1), sample_count)))
    attempts = []
    solution = None
    for iteration in range(8):
        sampled = [pack_samples(q, values) for q in quotient]
        target_sample = pack_samples(wanted, values)
        span = Span()
        span.add((1 << len(values)) - 1, ())
        for i, column in enumerate(sampled):
            span.add(column, (i,))
        for i, j in combinations(range(len(sampled)), 2):
            span.add(sampled[i] & sampled[j], (i, j))
        solution = span.solve(target_sample)
        attempt = {"sample_inputs": values, "rank": len(span.rows), "solved": solution is not None}
        attempts.append(attempt)
        if solution is None:
            return {"status": "NO_QUADRATIC_ON_DIRECTION_QUOTIENT", "direction": hex(w),
                    "pivot_logical_wire": wires[pivot], "attempts": attempts}, None
        exact = 0
        for term in solution:
            value = domain
            for i in term:
                value &= quotient[i]
            exact ^= value
        difference = wanted ^ exact
        if not difference:
            break
        witness = (difference & -difference).bit_length()-1
        attempt["full_domain_counterexample"] = witness
        if witness in values:
            raise ValueError("Proposal sample and exact checker disagree")
        values = sorted(set(values) | {witness})
    else:
        return {"status": "NO_EXACT_FIT_IN_DECLARED_ROUNDS", "attempts": attempts}, None
    polynomial = {sum(1 << i for i in term) for term in solution}
    factors, linear = factor_quadratic(polynomial, len(indices))
    physical_pivot = wires[pivot]
    quotient_wires = [wires[i] for i in indices]
    frame = [f"CX q{physical_pivot} q{wires[i]}" for i in indices if w >> i & 1]
    gates = frame.copy()
    for a, b in factors:
        gates.extend(pair_gates(a, b, quotient_wires, physical_pivot))
    for monomial in sorted(linear):
        if not monomial:
            gates.append(f"X q{physical_pivot}")
        else:
            gates.append(f"CX q{quotient_wires[monomial.bit_length()-1]} q{physical_pivot}")
    gates.extend(reversed(frame))
    gates.extend(local.affine_gates(rows, constant, wires))
    return {"status": "EXACT_FULL_DOMAIN_QUOTIENT_FIT", "direction": hex(w),
            "pivot_logical_wire": physical_pivot, "quotient_coordinate_wires": quotient_wires,
            "quadratic_polynomial": [hex(m) for m in sorted(polynomial)],
            "product_factors": [[hex(a), hex(b)] for a, b in factors],
            "linear_remainder": [hex(m) for m in sorted(linear)],
            "paid_gates_before": 1, "paid_gates_after": len(factors),
            "actual_entry_clean": True, "actual_both_outcome_phases_zero": True,
            "complete_input_count": MAXIMUM, "attempts": attempts,
            "expected_output_matrix": [hex(row) for row in rows], "constant": hex(constant)}, gates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path, required=True)
    parser.add_argument("--cut", type=int, default=341)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--samples", type=int, default=4096)
    args = parser.parse_args()
    if sha(args.circuit) != BASELINE:
        raise ValueError("Unrecognized selected baseline")
    import kickmix
    circuit = kickmix.Circuit.from_file(args.circuit)
    lines = str(circuit).splitlines()
    window = inspect_failed_window(lines, args.cut, circuit.num_qubits, 300)
    if window is None:
        raise ValueError("The requested cut has no complete one-product measured window")
    chart = chart_at(circuit, args.cut)
    result, gates = build_layer(window, chart, args.samples)
    report = {"source_sha256": BASELINE, "script_sha256": sha(__file__),
              "local_extractor_sha256": sha(local.__file__),
              "start": window["start"], "end": window["end"], "target": window["target"],
              "original_block_sha256": hashlib.sha256("\n".join(lines[window['start']:window['end']+1]).encode()).hexdigest(),
              "result": result}
    args.work.mkdir(parents=True, exist_ok=True)
    (args.work / "contextual_layer.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k:v for k,v in result.items() if k not in {"attempts", "expected_output_matrix"}}, indent=2), flush=True)
    if gates is not None:
        output = lines[:window["start"]] + gates + lines[window["end"]+1:]
        candidate = kickmix.Circuit("\n".join(output) + "\n")
        target = args.work / "contextual.kmb"
        candidate.to_file(target, format="kmb")
        candidate.to_file(args.work / "contextual.kmx")
        report["candidate_sha256"] = sha(target)
        report["replacement_gates"] = gates
        import certify_invsqrt
        report["composite_certificate"] = certify_invsqrt.certify(target)
        report["status"] = "PASS_COMPLETE_CIRCUIT_FULL_DOMAIN_ALL_RECORDS"
        (args.work / "contextual_layer.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({"status": report["status"], "candidate": str(target)}), flush=True)


if __name__ == "__main__":
    main()
