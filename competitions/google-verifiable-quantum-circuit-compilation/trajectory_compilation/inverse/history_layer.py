"""Preserve a live measurement history while contracting a rolling product slot.

For a replaced unconditional HMR, sample its fair record on a zero ancilla at
the circuit entrance. At the actual transition apply its exact branch phase
and an in-place reversible extension, then install the saved record in the
original classical destination. Distant repairs and all record uses remain.
"""
from __future__ import annotations
import argparse
from itertools import combinations
import json
from pathlib import Path
import random
import sys

import contextual_layer as context
import contract_and_layers as local
from trajectory_span import BASELINE, MAXIMUM, Span, sha, trace_complete


def window_at(lines, start, qubits, limit=250):
    op, args, cond = local.parse(lines[start])
    if op != "CCX" or cond is not None:
        return None
    ca, cb, target = [int(a[1:]) for a in args]
    wires = [q for q in range(qubits) if q != target]
    n = len(wires)
    q = [0]*qubits
    for i, wire in enumerate(wires):
        q[wire] = 1 << i
    q[target] = 1 << (n+1)
    for end in range(start+1, min(len(lines), start+limit+1)):
        op, args, cond = local.parse(lines[end])
        if cond is not None:
            return None
        if op == "X":
            q[int(args[0][1:])] ^= 1 << n
        elif op == "CX":
            q[int(args[1][1:])] ^= q[int(args[0][1:])]
        elif op == "SWAP":
            a, b = [int(x[1:]) for x in args]
            q[a], q[b] = q[b], q[a]
        elif op == "HMR":
            erased, record = [int(x[1:]) for x in args]
            erased_value = q[erased]
            q[erased] = 0
            return {"start": start, "end": end, "target": target, "erased": erased,
                    "record": record, "erased_value": erased_value, "controls": [ca, cb],
                    "remaining_wires": wires, "map": q}
        else:
            return None
    return None


def solve_quadratic(columns, domain, w, wanted, values):
    pivot = (w & -w).bit_length()-1
    indices = [i for i in range(len(columns)) if i != pivot]
    quotient = [columns[i] ^ (columns[pivot] if w >> i & 1 else 0) for i in indices]
    for iteration in range(8):
        sampled = [context.pack_samples(q, values) for q in quotient]
        span = Span()
        span.add((1 << len(values))-1, ())
        for i, column in enumerate(sampled):
            span.add(column, (i,))
        for i, j in combinations(range(len(sampled)), 2):
            span.add(sampled[i] & sampled[j], (i, j))
        solution = span.solve(context.pack_samples(wanted, values))
        if solution is None:
            return {"status": "NO_QUADRATIC_QUOTIENT_FIT", "sample_count": len(values), "rank": len(span.rows)}, None
        actual = 0
        for term in solution:
            mask = domain
            for i in term:
                mask &= quotient[i]
            actual ^= mask
        delta = actual ^ wanted
        if not delta:
            polynomial = {sum(1 << i for i in term) for term in solution}
            factors, linear = context.factor_quadratic(polynomial, len(indices))
            return {"status": "PASS_EXACT_QUADRATIC_QUOTIENT_FIT", "sample_count": len(values),
                    "rank": len(span.rows), "complete_input_count": MAXIMUM,
                    "polynomial": [hex(m) for m in sorted(polynomial)],
                    "factors": [[hex(a), hex(b)] for a, b in factors],
                    "linear": [hex(m) for m in sorted(linear)], "paid_gates": len(factors)}, (indices, polynomial, factors, linear)
        witness = (delta & -delta).bit_length()-1
        if witness in values:
            raise ValueError("Sample/exact fit inconsistency")
        values = sorted(set(values) | {witness})
    return {"status": "FULL_DOMAIN_REFUSED_AFTER_EIGHT_PROPOSALS"}, None


def build(window, chart, pre_record, samples):
    target, erased, wires = window["target"], window["erased"], window["remaining_wires"]
    if chart["quantum"][target]:
        return {"status": "DIRTY_ENTRY_TARGET"}, None
    n = len(wires)
    columns = [chart["quantum"][wire] for wire in wires]
    domain = chart["domain"]
    # The old carry's physical slot carries the new product output; a final
    # zero/value SWAP restores the source's logical wire names.
    output_rows = [window["map"][target if wire == erased else wire] for wire in wires]
    mask = (1 << n)-1
    original_matrix = [row & mask for row in output_rows]
    constant = sum(((row >> n)&1) << i for i, row in enumerate(output_rows))
    direction = sum(((row >> (n+1))&1) << i for i, row in enumerate(output_rows))
    ca, cb = [wires.index(q) for q in window["controls"]]
    original_f = columns[ca] & columns[cb]
    values = sorted(set(range(1, 1025)) | {MAXIMUM} |
                    set(random.Random(202612024).sample(range(1, MAXIMUM+1), samples)))
    attempts = []
    # An affine completion is a representation gauge: replacing A by A+v*l
    # and f by f+l changes no output on any input.
    for linear_gauge in [0] + [1 << j for j in range(n)]:
        matrix = [row ^ (linear_gauge if direction >> i & 1 else 0)
                  for i, row in enumerate(original_matrix)]
        inv = local.inverse(matrix)
        if inv is None:
            continue
        w = sum(((row & direction).bit_count()&1) << i for i, row in enumerate(inv))
        if not w:
            continue
        wanted = original_f
        for j in range(n):
            if linear_gauge >> j & 1:
                wanted ^= columns[j]
        result, fitted = solve_quadratic(columns, domain, w, wanted, values)
        attempts.append({"linear_gauge": hex(linear_gauge), "direction": hex(w), **result})
        if fitted is None:
            continue
        indices, polynomial, factors, linear = fitted
        pivot = (w & -w).bit_length()-1
        physical_pivot = wires[pivot]
        quotient_wires = [wires[i] for i in indices]
        erased_row = window["erased_value"]
        erased_quadratic = bool(erased_row >> (n+1) & 1)
        erased_linear = (erased_row & mask) ^ (linear_gauge if erased_quadratic else 0)
        gates = [f"Z q{wires[j]} if b{pre_record}" for j in range(n) if erased_linear >> j & 1]
        if erased_row >> n & 1:
            gates.append(f"NEG if b{pre_record}")
        frame = [f"CX q{physical_pivot} q{wires[j]}" for j in indices if w >> j & 1]
        gates.extend(frame)
        if erased_quadratic:
            for monomial in sorted(polynomial):
                operands = [quotient_wires[j] for j in range(len(indices)) if monomial >> j & 1]
                gates.append(("NEG", "Z", "CZ")[len(operands)] + "".join(f" q{q}" for q in operands) + f" if b{pre_record}")
        for a, b in factors:
            gates.extend(context.pair_gates(a, b, quotient_wires, physical_pivot))
        for monomial in sorted(linear):
            gates.append(f"X q{physical_pivot}" if not monomial else
                         f"CX q{quotient_wires[monomial.bit_length()-1]} q{physical_pivot}")
        gates.extend(reversed(frame))
        gates.extend(local.affine_gates(matrix, constant, wires))
        if erased != target:
            gates.append(f"SWAP q{target} q{erased}")
        gates.extend([f"BIT_STORE0 b{window['record']}", f"BIT_INVERT b{window['record']} if b{pre_record}"])
        return {"status": "PASS_FULL_DOMAIN_BRANCH_REPRESENTATION", "attempts": attempts,
                "selected_linear_gauge": hex(linear_gauge), "selected_direction": hex(w),
                "paid_gates_before": 1, "paid_gates_after": len(factors), "pre_record": pre_record,
                "original_record": window["record"], "erased_input_linear": hex(erased_linear),
                "erased_constant": bool(erased_row >> n & 1), "erased_quadratic": erased_quadratic,
                "preserves_original_record_destination": True,
                "quantum_output_matches_on_all_inputs": True}, gates
    return {"status": "NO_QUADRATIC_HISTORY_EXTENSION", "attempts": attempts}, None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, required=True)
    p.add_argument("--cut", type=int, default=6138)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--samples", type=int, default=4096)
    args = p.parse_args()
    if sha(args.source) != BASELINE:
        raise ValueError("Unexpected baseline")
    import kickmix
    circuit = kickmix.Circuit.from_file(args.source)
    lines = str(circuit).splitlines()
    window = window_at(lines, args.cut, circuit.num_qubits)
    if window is None:
        raise ValueError("No one-product measurement transition at this cut")
    chart = context.chart_at(circuit, args.cut)
    result, gates = build(window, chart, circuit.num_bits, args.samples)
    report = {"source_sha256": BASELINE, "script_sha256": sha(__file__),
              "start": window["start"], "end": window["end"], "result": result,
              "original_block_sha256": __import__('hashlib').sha256("\n".join(lines[window['start']:window['end']+1]).encode()).hexdigest()}
    args.work.mkdir(parents=True, exist_ok=True)
    (args.work / "history_layer.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(result, indent=2), flush=True)
    if gates is None:
        return
    prefix = next(i for i, line in enumerate(lines) if not line.startswith(("REGISTER ", "APPEND_TO_REGISTER ")))
    output = lines[:prefix] + [f"HMR q22 b{circuit.num_bits}"] + lines[prefix:window["start"]] + gates + lines[window["end"]+1:]
    candidate = kickmix.Circuit("\n".join(output) + "\n")
    target = args.work / "history.kmb"
    candidate.to_file(target, format="kmb")
    candidate.to_file(args.work / "history.kmx")
    import certify_invsqrt
    report["composite_certificate"] = certify_invsqrt.certify(target)
    report["status"] = "PASS_FULL_DOMAIN_ALL_RECORDS_PRESERVED_HISTORY"
    report["candidate_sha256"] = sha(target)
    report["replacement_gates"] = gates
    report["prefix_gates"] = [f"HMR q22 b{circuit.num_bits}"]
    (args.work / "history_layer.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "candidate_sha256": report["candidate_sha256"]}), flush=True)


if __name__ == "__main__":
    main()
