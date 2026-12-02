"""Contract actual one-product compute/mix/measure layers into in-place updates.

The local checker treats all other live coordinates as independent Boolean
variables. It checks both measurement outcomes and a zero residual phase,
then proves the returned map is an affine map composed with one quadratic
transvection. The entry target must additionally be clean on the actual
trajectory; the emitted complete circuit must pass the retained full checker.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sys

from trajectory_span import BASELINE, COMPETITION, sha, trace_program, dead_outputs, parse, reads_writes, Refused


def xor(a, b):
    return a ^ b


def poly(row, n, a, b):
    terms = set()
    for j in range(n):
        if row >> j & 1:
            terms.add(1 << j)
    if row >> n & 1:
        terms.add(0)
    if row >> (n+1) & 1:
        mask = (1 << a) | (1 << b)
        if mask in terms:
            terms.remove(mask)
        else:
            terms.add(mask)
    return terms


def pmul(a, b):
    result = set()
    for x in a:
        for y in b:
            z = x | y
            if z in result:
                result.remove(z)
            else:
                result.add(z)
    return result


def inverse(rows):
    n = len(rows)
    aug = [row | (1 << (n+i)) for i, row in enumerate(rows)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if aug[i] >> j & 1), None)
        if pivot is None:
            return None
        aug[j], aug[pivot] = aug[pivot], aug[j]
        for i in range(n):
            if i != j and aug[i] >> j & 1:
                aug[i] ^= aug[j]
    return [row >> n for row in aug]


def affine_gates(rows, constants, wires):
    working = rows.copy()
    elimination = []
    n = len(rows)
    for j in range(n):
        pivot = next(i for i in range(j, n) if working[i] >> j & 1)
        if pivot != j:
            working[j], working[pivot] = working[pivot], working[j]
            elimination.append(f"SWAP q{wires[j]} q{wires[pivot]}")
        for i in range(n):
            if i != j and working[i] >> j & 1:
                working[i] ^= working[j]
                elimination.append(f"CX q{wires[j]} q{wires[i]}")
    if working != [1 << i for i in range(n)]:
        raise ValueError("Affine synthesis reduction failed")
    result = list(reversed(elimination))
    result.extend(f"X q{wires[i]}" for i in range(n) if constants >> i & 1)
    return result


def synthesize(q, target, control_a, control_b):
    wires = [i for i in range(len(q)) if i != target]
    n = len(wires)
    a, b = wires.index(control_a), wires.index(control_b)
    mask = (1 << n) - 1
    matrix = [q[wire] & mask for wire in wires]
    constants = sum(((q[wire] >> n) & 1) << i for i, wire in enumerate(wires))
    direction = sum(((q[wire] >> (n+1)) & 1) << i for i, wire in enumerate(wires))
    inv = inverse(matrix)
    if inv is None:
        return None
    pullback = sum(((row & direction).bit_count() & 1) << i for i, row in enumerate(inv))
    if pullback >> a & 1 or pullback >> b & 1:
        return None
    gates = []
    if pullback:
        pivot = (pullback & -pullback).bit_length() - 1
        fanout = [f"CX q{wires[pivot]} q{wires[i]}" for i in range(n)
                  if i != pivot and pullback >> i & 1]
        gates.extend(fanout)
        gates.append(f"CCX q{control_a} q{control_b} q{wires[pivot]}")
        gates.extend(reversed(fanout))
    gates.extend(affine_gates(matrix, constants, wires))
    return gates, {"matrix_rows": [hex(x) for x in matrix], "constant_vector": hex(constants),
                   "output_direction": hex(direction), "pullback_direction": hex(pullback),
                   "controls_annihilate_direction": True, "remaining_wires": wires,
                   "replacement_toffolis": int(bool(pullback))}


def extract(lines, start, qubits, limit):
    op, args, cond = parse(lines[start])
    if op != "CCX" or cond is not None:
        return None
    controls = [int(x[1:]) for x in args]
    ca, cb, target = controls
    wires = [q for q in range(qubits) if q != target]
    n = len(wires)
    a, b = wires.index(ca), wires.index(cb)
    initial = [0]*qubits
    for i, wire in enumerate(wires):
        initial[wire] = 1 << i
    initial[target] = 1 << (n+1)
    qs = [initial.copy(), initial.copy()]
    phases = [set(), set()]
    bits = [{}, {}]
    stacks = [[], []]
    active = [True, True]
    measured = None
    for end in range(start+1, min(len(lines), start+limit+1)):
        op, args, cond = parse(lines[end])
        if op not in {"X", "CX", "SWAP", "HMR", "Z", "CZ", "NEG", "R", "BIT_STORE0", "BIT_STORE1", "BIT_INVERT", "PUSH_CONDITION", "POP_CONDITION"}:
            return None
        if op == "HMR":
            if measured is not None or int(args[0][1:]) != target or cond is not None or not all(active):
                return None
            measured = int(args[1][1:])
        for branch in range(2):
            q, classical = qs[branch], bits[branch]
            if cond is not None and cond not in classical:
                return None
            local = classical[cond] if cond is not None else True
            flag = active[branch] and local
            if op == "PUSH_CONDITION":
                stacks[branch].append(active[branch])
                active[branch] = flag
                continue
            if op == "POP_CONDITION":
                if not stacks[branch]:
                    return None
                active[branch] = stacks[branch].pop()
                continue
            if not flag:
                continue
            if op == "X":
                q[int(args[0][1:])] ^= 1 << n
            elif op == "CX":
                q[int(args[1][1:])] ^= q[int(args[0][1:])]
            elif op == "SWAP":
                x, y = [int(x[1:]) for x in args]
                q[x], q[y] = q[y], q[x]
            elif op == "HMR":
                if branch:
                    phases[branch] ^= poly(q[target], n, a, b)
                q[target] = 0
                classical[measured] = bool(branch)
            elif op in {"Z", "CZ", "NEG"}:
                term = {0}
                for arg in args:
                    term = pmul(term, poly(q[int(arg[1:])], n, a, b))
                phases[branch] ^= term
            elif op == "R":
                if q[int(args[0][1:])]:
                    return None
            elif op in {"BIT_STORE0", "BIT_STORE1", "BIT_INVERT"}:
                bit = int(args[0][1:])
                if op == "BIT_INVERT" and bit not in classical:
                    return None
                classical[bit] = (not classical[bit]) if op == "BIT_INVERT" else op == "BIT_STORE1"
        if measured is not None and not any(stacks) and not any(phases) and qs[0] == qs[1] and not qs[0][target]:
            written = set(bits[0]) | set(bits[1])
            try:
                overwritten, unread = dead_outputs(lines, start, end, written)
            except Refused:
                continue
            synthesized = synthesize(qs[0], target, ca, cb)
            if synthesized is None:
                return None
            gates, algebra = synthesized
            return {"start": start, "end": end, "target": target, "controls": [ca, cb],
                    "measured_bit": measured, "written_bits": sorted(written),
                    "unconditional_overwrites": overwritten, "unread_bits": unread,
                    "original_block_sha256": hashlib.sha256("\n".join(lines[start:end+1]).encode()).hexdigest(),
                    "local_variables": n, "both_outcomes_same_quantum_map": True,
                    "both_outcomes_zero_phase_polynomial": True, "algebra": algebra,
                    "gates": gates}
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--max-span", type=int, default=240)
    args = parser.parse_args()
    if sha(args.circuit) != BASELINE:
        raise ValueError("Source is not the selected 36-qubit baseline")
    import kickmix
    circuit = kickmix.Circuit.from_file(args.circuit)
    lines = str(circuit).splitlines()
    clean = set()

    def tap(s):
        op, operands, cond = parse(s.line)
        if op == "CCX" and cond is None and not s.stack_depth:
            target = int(operands[-1][1:])
            if not s.quantum[target]:
                clean.add(s.start_index)

    # The exact whole-input tracer also validates the clean-entry hypotheses.
    from trajectory_span import trace_complete
    traced = trace_complete(circuit, tap)
    blocks = []
    for start in sorted(clean):
        if blocks and start <= blocks[-1]["end"]:
            continue
        block = extract(lines, start, circuit.num_qubits, args.max_span)
        if block:
            blocks.append(block)
    output, position = [], 0
    for block in blocks:
        output.extend(lines[position:block["start"]])
        output.extend(block["gates"])
        position = block["end"] + 1
    output.extend(lines[position:])
    candidate = kickmix.Circuit("\n".join(output) + "\n")
    args.work.mkdir(parents=True, exist_ok=True)
    candidate_path = args.work / "contracted.kmb"
    candidate.to_file(candidate_path, format="kmb")
    candidate.to_file(args.work / "contracted.kmx")
    report = {"status": "LOCAL_SYMBOLIC_CONTRACTIONS_REQUIRE_GLOBAL_CHECK", "source_sha256": BASELINE,
              "candidate_sha256": sha(candidate_path), "script_sha256": sha(__file__),
              "clean_entry_full_domain_trace": traced, "clean_entry_starts": len(clean),
              "contracted_blocks": len(blocks), "removed_hmr_sites": len(blocks),
              "unchanged_paid_blocks": sum(b["algebra"]["replacement_toffolis"] for b in blocks),
              "removed_toffolis": sum(1-b["algebra"]["replacement_toffolis"] for b in blocks),
              "blocks": blocks}
    (args.work / "contraction_receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k:v for k,v in report.items() if k not in {"blocks", "clean_entry_full_domain_trace"}}, indent=2), flush=True)
    import certify_invsqrt
    report["composite_certificate"] = certify_invsqrt.certify(candidate_path)
    report["status"] = "PASS_FULL_DOMAIN_ALL_RECORDS_CONTRACTION"
    (args.work / "contraction_receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "blocks": len(blocks)}), flush=True)


if __name__ == "__main__":
    main()
