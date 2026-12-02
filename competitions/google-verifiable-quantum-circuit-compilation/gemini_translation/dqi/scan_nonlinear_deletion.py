"""Exact one-AND deletion screen on the retained real DQI phase kernel.

The target is its complete GF(4096) inverse character, not an invented example.
Allow every free Z/CZ observation from every forward time after each deletion.
A separating truth-table functional certifies each unsuccessful search. A fit
would still need a new clean-up circuit and all-record check before acceptance.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import time

from audit_tower import poly_pow


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "structure_transport/portfolio/dqi_inverse_phase34.kmx"
SOURCE_SHA = "ec330a555c84d4a145ee412d1b453823020c608f985b14160afe561c2cf12b2f"
DOMAIN = (1 << 4096) - 1


def add(pivots, value):
    while value:
        pivot = value.bit_length() - 1
        if pivot in pivots:
            value ^= pivots[pivot]
        else:
            pivots[pivot] = value
            return


def residual(pivots, value):
    for pivot in sorted(pivots, reverse=True):
        if value >> pivot & 1:
            value ^= pivots[pivot]
    return value


def separator(pivots, target):
    remainder = residual(pivots, target)
    if not remainder:
        return None
    witness = 1 << (remainder.bit_length() - 1)
    for pivot in sorted(pivots):
        if (pivots[pivot] & witness).bit_count() & 1:
            witness ^= 1 << pivot
    assert (target & witness).bit_count() & 1
    assert all(not ((column & witness).bit_count() & 1) for column in pivots.values())
    return witness


def trace(source, skip):
    q = [sum(((x >> j) & 1) << x for x in range(4096)) if j < 12 else 0 for j in range(33)]
    classical = [0] * 128
    active = 1
    stack = []
    observed = set()
    basis = {}
    locations = []

    def observe():
        live = list(set(q) - {0, DOMAIN})
        columns = [DOMAIN] + live + [a & b for i, a in enumerate(live) for b in live[:i]]
        for column in columns:
            if column not in observed:
                observed.add(column)
                add(basis, column)

    observe()
    nonlinear = 0
    for line_index, line in enumerate(source.splitlines()):
        parts = line.split()
        if not parts:
            continue
        op, arguments = parts[0], parts[1:]
        if op in {"APPEND_TO_REGISTER", "REGISTER", "INFO_TAG"}:
            continue
        enabled = 1
        if "if" in arguments:
            position = arguments.index("if")
            enabled = classical[int(arguments[position + 1][1:])]
            arguments = arguments[:position]
        if op == "PUSH_CONDITION":
            stack.append(active)
            active &= enabled
            continue
        if op == "POP_CONDITION":
            active = stack.pop()
            continue
        if not active or not enabled:
            continue
        if op == "HMR":
            break
        if op.startswith("BIT_"):
            bit = int(arguments[0][1:])
            if op == "BIT_STORE0":
                classical[bit] = 0
            elif op == "BIT_STORE1":
                classical[bit] = 1
            elif op == "BIT_INVERT":
                classical[bit] ^= 1
            else:
                raise ValueError((line_index, line))
            continue
        if op in {"Z", "CZ", "NEG"}:
            continue
        wires = [int(arg[1:]) for arg in arguments]
        if op == "X":
            q[wires[0]] ^= DOMAIN
        elif op == "CX":
            q[wires[1]] ^= q[wires[0]]
        elif op == "SWAP":
            a, b = wires
            q[a], q[b] = q[b], q[a]
        elif op == "CCX":
            locations.append({"nonlinear_index": nonlinear, "line_index": line_index, "instruction": line})
            if nonlinear != skip:
                q[wires[2]] ^= q[wires[0]] & q[wires[1]]
                observe()
            nonlinear += 1
        elif op == "R":
            assert q[wires[0]] == 0
        else:
            raise ValueError((line_index, line))
    assert nonlinear == 34
    return basis, observed, locations


def run(source_path, output):
    started = time.perf_counter()
    raw = source_path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != SOURCE_SHA:
        raise ValueError("This bounded experiment is pinned to the retained 34-Toffoli kernel")
    source = raw.decode()
    target = sum((poly_pow(x, 4094) & 1) << x for x in range(1, 4096))
    original_basis, _, gates = trace(source, None)
    assert residual(original_basis, target) == 0
    trials = []
    for gate in gates:
        pivots, observations, _ = trace(source, gate["nonlinear_index"])
        witness = separator(pivots, target)
        if witness is not None:
            # Independent certificate check against all observations, not only
            # the elimination basis from which the witness was derived.
            assert all(not ((column & witness).bit_count() & 1) for column in observations)
            assert (target & witness).bit_count() & 1
        row = {**gate, "observation_rank": len(pivots),
               "distinct_observations": len(observations),
               "target_in_span": witness is None,
               "separator_hex": hex(witness) if witness is not None else None,
               "separator_input_weight": witness.bit_count() if witness is not None else None}
        trials.append(row)
    report = {"status": "NO_ONE_AND_DELETION_FITS" if all(not row["target_in_span"] for row in trials) else "UNCOMPILED_PHASE_FIT_FOUND",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "arithmetic_reference_sha256": hashlib.sha256((HERE / "audit_tower.py").read_bytes()).hexdigest(),
        "source_circuit_sha256": digest,
        "source_attribution": "SomeJoint Apache-2.0 phase_inverse34; preserved in structure_transport/portfolio with license and notice",
        "source_input_domain": "All 4096 elements of GF(2^12), modulus 0x1053",
        "source_task": "LSB(inv0(x)) sign phase, source-available older 897-qubit decoder component",
        "baseline_observation_rank": len(original_basis),
        "deletions_tested": len(trials), "trials": trials,
        "available_language": "All time-separated constant, single-wire Z, and two-wire CZ phases in the forward prefix after the deletion; no rotations, no new nonlinear gates",
        "scope": "Exact bounded search, not a lower bound on redesigned DAGs or the current 900-qubit compiled decoder. A phase fit alone would not certify clean ancillas or measurement correction.",
        "seconds": time.perf_counter() - started}
    output.write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--output", type=Path, default=HERE / "nonlinear_deletion_screen.json")
    args = parser.parse_args()
    result = run(args.source, args.output)
    print(json.dumps({key: result[key] for key in ("status", "baseline_observation_rank", "deletions_tested", "seconds")}, indent=2))
