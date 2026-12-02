"""Certify a shared physical receiver for four actual inverse phase features.

This is an availability certificate, not an optimized circuit or a cost claim.
The frozen record-polynomial interpreter executes every legal input and every
symbolic padded HMR record.  A separate 64-case Boolean check verifies the
receiver frame, its measurement cleanup, and both outcomes of that cleanup.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import time

import kickmix

from trajectory_span import BASELINE, MAXIMUM, load_checker, sha, trace_complete


RUNTIME = "c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e"
ANCHOR = 10983
EXPECTED_FEATURES = {16: (10983, 25), 27: (11528, 31), 10: (10859, 25), 0: (10600, 31)}
FRAME = [
    "CX q0 q1", "CCX q32 q1 q19", "CX q0 q1",
    "CX q19 q0", "CX q19 q1", "X q31", "CX q25 q0", "CX q31 q1",
]
UNFRAME = [
    "CX q31 q1", "CX q25 q0", "X q31", "CX q19 q1", "CX q19 q0",
    "HMR q19 bNEW", "CZ q32 q0 if bNEW", "CZ q32 q1 if bNEW",
]


def frame_check():
    """Independent direct Boolean execution, including the HMR sign."""
    cases = 0
    for a, b, u, v, c, outcome in product((0, 1), repeat=6):
        before = {0: u, 1: v, 18: 0, 19: 0, 25: a, 31: b ^ 1, 32: c}
        q = dict(before)
        sign = 0

        def step(line):
            nonlocal sign
            t = line.split()
            if "if" in t:
                if not outcome:
                    return
                t = t[:t.index("if")]
            wires = [int(x[1:]) for x in t[1:] if x.startswith("q")]
            if t[0] == "CX":
                q[wires[1]] ^= q[wires[0]]
            elif t[0] == "CCX":
                q[wires[2]] ^= q[wires[0]] & q[wires[1]]
            elif t[0] == "X":
                q[wires[0]] ^= 1
            elif t[0] == "CZ":
                sign ^= q[wires[0]] & q[wires[1]]
            elif t[0] == "HMR":
                sign ^= outcome & q[wires[0]]
                q[wires[0]] = 0
            else:
                raise ValueError(f"Unexpected frame operation: {line}")

        for line in FRAME:
            step(line)
        t = c & (u ^ v)
        expected = (a, b, a ^ u ^ t, b ^ v ^ t)
        actual = tuple(q[i] for i in (25, 31, 0, 1))
        if actual != expected or q[18] or q[19] != t:
            raise ValueError("Receiver frame failed")
        for line in UNFRAME:
            step(line)
        if q != before or sign:
            raise ValueError("Receiver cleanup changed data or phase")
        cases += 1
    return {"cases": cases, "independent_input_bits": 5, "HMR_outcomes": 2,
            "all_features_exposed": True, "all_data_restored": True,
            "scratch_restored": True, "residual_sign": 0}


def certify(circuit_path):
    started = time.monotonic()
    if sha(circuit_path) != BASELINE or sha(kickmix.__file__) != RUNTIME:
        raise ValueError("Circuit or native runtime does not match the declared source")
    circuit = kickmix.Circuit.from_file(circuit_path)
    text = str(circuit)
    lines = text.splitlines()
    fine = []
    for index, line in enumerate(lines):
        tokens = line.split()
        if tokens and tokens[0] == "Z_POW" and Fraction(tokens[2]) % Fraction(1, 4):
            fine.append((index, int(tokens[1][1:])))
    if {i: fine[i] for i in EXPECTED_FEATURES} != EXPECTED_FEATURES:
        raise ValueError("Fine-rotation locations differ from the declared chart")
    wanted_cuts = {cut for cut, _ in EXPECTED_FEATURES.values()} | {ANCHOR}
    states = {}

    def tap(state):
        if state.start_index in wanted_cuts:
            if state.stack_depth or state.active != frozenset({0}):
                raise ValueError("Receiver cuts must be unconditional")
            states[state.start_index] = [dict(q) for q in state.quantum]

    trace = trace_complete(circuit, tap)
    if set(states) != wanted_cuts:
        raise ValueError("A declared receiver cut was not visited")
    domain = ((1 << (MAXIMUM + 1)) - 1) ^ 1

    def value(cut, wire):
        polynomial = states[cut][wire]
        if any(polynomial):
            raise ValueError(f"q{wire} at cut {cut} depends on measurement records")
        return polynomial.get(0, 0)

    a, b, u, v, c = (value(ANCHOR, 25), domain ^ value(ANCHOR, 31),
                      value(ANCHOR, 0), value(ANCHOR, 1), value(ANCHOR, 32))
    t = c & (u ^ v)
    proposals = {16: a, 27: b, 10: a ^ u ^ t, 0: b ^ v ^ t}
    features = []
    for index, (cut, wire) in EXPECTED_FEATURES.items():
        actual = value(cut, wire)
        difference = actual ^ proposals[index]
        if difference:
            raise ValueError(f"Feature {index} fails at x={(difference & -difference).bit_length()-1}")
        features.append({"feature_index": index, "canonical_cut_zero_based": cut,
                         "operand": f"q{wire}", "actual_instruction": lines[cut],
                         "truth_table_sha256": hashlib.sha256(
                             actual.to_bytes((MAXIMUM + 8)//8, "little")).hexdigest()})
    for wire in (18, 19):
        if states[ANCHOR][wire]:
            raise ValueError(f"Claimed receiver scratch q{wire} is not clean")
    checker = load_checker()
    return {
        "status": "EXACT_FULL_DOMAIN_ALL_RECORDS_RECEIVER_AVAILABILITY",
        "circuit_sha256": BASELINE,
        "canonical_text_sha256": hashlib.sha256(text.encode()).hexdigest(),
        "runtime_sha256": RUNTIME,
        "checker_sha256": sha(checker.SOURCE_PATH),
        "checker_helper_sha256": sha(checker.BASE_PATH),
        "trace_wrapper_sha256": sha(Path(__file__).with_name("trajectory_span.py")),
        "script_sha256": sha(__file__),
        "input_interval": [1, MAXIMUM], "input_count": MAXIMUM,
        "anchor_canonical_cut_zero_based": ANCHOR,
        "anchor_instruction": lines[ANCHOR], "features": features,
        "formulas": {"A": "q25", "B": "1 xor q31", "U": "q0", "V": "q1", "C": "q32",
                     "T": "C and (U xor V)", "g16": "A", "g27": "B",
                     "g10": "A xor U xor T", "g0": "B xor V xor T"},
        "all_features_record_free": True, "clean_scratch_at_anchor": [18, 19],
        "receiver_feature_wires": {"16": 25, "27": 31, "10": 0, "0": 1},
        "frame": FRAME, "unframe": UNFRAME,
        "receiver_paid_gates": {"CCX": 1, "HMR": 1},
        "receiver_spare_clean_wire": 18,
        "frame_exact_check": frame_check(),
        "complete_original_record_trace": trace,
        "elapsed_seconds": time.monotonic() - started,
        "scope": "Receiver availability for these four actual fine-phase bit functions. "
                 "The optional inserted diagonal receiver must restore its own scratch and "
                 "preserve these four feature bits. No phase approximation, emitted candidate, "
                 "resource improvement, native host acceptance, or leaderboard gain is asserted."
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.output.resolve() in {args.circuit.resolve(), Path(__file__).resolve()}:
        parser.error("Output aliases a protected source")
    result = certify(args.circuit)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    temporary = args.output.with_suffix(args.output.suffix + ".tmp")
    temporary.write_text(json.dumps(result, indent=2) + "\n")
    temporary.replace(args.output)
    print(json.dumps({k: result[k] for k in ("status", "input_count", "elapsed_seconds")}), flush=True)


if __name__ == "__main__":
    main()
