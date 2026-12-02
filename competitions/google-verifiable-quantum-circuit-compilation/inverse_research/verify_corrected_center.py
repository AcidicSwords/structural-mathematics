"""Check the one-bit correction blocks and the measured binary-dividend transition."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

from centered_root import Arithmetic, native
from corrected_center import compile_corrected_center, dividend_step
from corrected_scaled_center import compile_corrected_scaled_center
from destructive_division import destructive_step
from verify_centered_root import DEFAULT_CHECKER


def transition_operations(carries, coherent=False, destructive=False):
    if destructive:
        arithmetic = Arithmetic(1900, range(32, 32 + carries))
        destructive_step(arithmetic, list(range(22, 32)), 0)
        return arithmetic.instructions
    arithmetic = Arithmetic(4000, range(31, 31 + carries))
    dividend_step(arithmetic, list(range(22, 31)), 0, 1, 31 + carries, coherent=coherent)
    return arithmetic.instructions


def transition_truth(operations, destructive=False):
    columns = [[], [], [], []]
    for root in range(128, 256):
        modulus = 2*root + 1
        for previous in (0, 1):
            for current in (0, 1):
                signed = np.arange(-modulus + previous, modulus, 2, dtype=np.int32)
                for column, value in zip(columns, (np.full_like(signed, root), np.full_like(signed, previous),
                                                   np.full_like(signed, current), signed)):
                    column.append(value)
    root, previous, current, signed = [np.concatenate(column) for column in columns]
    wires = [np.zeros_like(root) for _ in range(40)]
    if destructive:
        wires[0] = current.copy()
    else:
        wires[0], wires[1] = previous.copy(), current.copy()
    for j in range(7):
        wires[15+j] = (root >> j) & 1
    for j in range(10 if destructive else 9):
        wires[22+j] = ((signed if destructive else signed // 2) >> j) & 1
    for line in operations:
        args = line.split()
        if "if" in args:
            continue
        opcode = args[0]
        qs = [int(q[1:]) for q in args if q.startswith("q")]
        if opcode == "X":
            wires[qs[0]] ^= 1
        elif opcode == "CX":
            wires[qs[1]] ^= wires[qs[0]]
        elif opcode == "CCX":
            wires[qs[2]] ^= wires[qs[0]] & wires[qs[1]]
        elif opcode == "HMR":
            wires[qs[0]] *= 0
        else:
            raise ValueError(line)
    expected = 2*signed + current + np.where(signed < 0, 2*root + 1, -2*root - 1)
    if destructive:
        result = sum(wires[wire] << j for j, wire in enumerate([0, *range(22, 31)]))
        actual = (result + 512) % 1024 - 512
        if not np.array_equal(wires[31], signed >= 0):
            raise ValueError("The released sign wire has an incorrect quotient digit")
    else:
        result = sum(wires[wire] << j for j, wire in enumerate([30, *range(22, 30)]))
        actual = 2*((result + 256) % 512 - 256) + 1 - current
        if not np.array_equal(wires[0], previous) or not np.array_equal(wires[1], current):
            raise ValueError("The input numerator bits changed")
    if not np.array_equal(actual, expected):
        raise ValueError("Incorrect signed remainder update")
    first_workspace = 32 if destructive else 31
    if not np.array_equal(128 + sum(wires[15+j] << j for j in range(7)), root) or any(np.any(w) for w in wires[first_workspace:]):
        raise ValueError("Unrestored root or dirty carry workspace")
    return len(root)


def prove(checker_dir, phase_dir):
    sys.path[:0] = [str(checker_dir.resolve()), str(phase_dir.resolve())]
    from check_exact_phase import execute_zero_record
    from check_record_polynomials import check_file

    result = {"status": "PASS_FIRST_CORRECTION_AND_DIVIDEND_STEP"}
    with TemporaryDirectory() as directory:
        path = Path(directory) / "correction.kmb"
        for label, minimum, maximum, operations in (
            ("normalized", 1 << 20, (1 << 22) - 1, compile_corrected_center()),
            ("scaled", 1, 3_133_452, compile_corrected_scaled_center()),
        ):
            circuit = native(operations)
            circuit.to_file(path, "kmb")
            proof = check_file(path, minimum=minimum, maximum=maximum, max_seconds=600)
            if proof["status"] != "PASS_EXACT_RECORD_POLYNOMIALS":
                raise ValueError(proof)
            state, _ = execute_zero_record(str(circuit), qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                                           input_qubits=list(range(22)), minimum=minimum, maximum=maximum)
            raw = np.arange(minimum, maximum + 1, dtype=np.int64)
            exponent = (21 - np.floor(np.log2(raw)).astype(np.int64)) // 2 if label == "scaled" else np.zeros_like(raw)
            normalized = raw << (2*exponent)
            finer = np.sqrt(normalized >> 4).astype(np.int64)
            if np.any(16*finer**2 > normalized) or np.any(normalized >= 16*(finer+1)**2):
                raise ValueError("Invalid reference root")
            root, bit = finer // 2, finer % 2
            expected = ((513 - 2*bit) << (25 + exponent)) // (2*root + 1)
            if state.width != 36 or not np.array_equal(state.words(len(raw))[0], expected):
                raise ValueError("Native phase differs from its corrected rational center")
            diagnostic = abs(np.sqrt(raw) * expected / (1 << 36) - 1) * (1 << 24)
            gates = Counter(line.split()[0] for line in operations)
            angles = [Fraction(line.split()[2]).denominator for line in operations if line.startswith("Z_POW ")]
            result[label] = {
                "raw_inputs": len(raw), "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                "qubits": circuit.num_qubits, "physical_gates": gates,
                "expected_native_toffoli_like": gates["CCX"] + gates["CSWAP"] + gates["CCZ"]/2,
                "T_gates": angles.count(4), "fine_rotations": sum(d > 4 for d in angles),
                "padded_measurements": proof["symbolic_fresh_hmr_variables"], "record_proof": proof["status"],
                "inverse_sqrt_worst_tolerance_fraction_diagnostic": float(diagnostic.max()),
            }
        for destructive, label in ((False, "binary_dividend_step"), (True, "destructive_dividend_step")):
            original = transition_operations(0, coherent=True, destructive=destructive)
            start, count = (1, 10) if destructive else (2, 9)
            prepare = [f"CX q{j+start} q{22+j}" for j in range(count)]
            frontier = []
            for carries in (0, 1, 2, 4, 8 if destructive else 7):
                operations = transition_operations(carries, destructive=destructive)
                states = transition_truth(operations, destructive=destructive)
                comparison = prepare + operations + list(reversed(original)) + list(reversed(prepare))
                native(comparison).to_file(path, "kmb")
                proof = check_file(path, minimum=0, maximum=(1 << 22)-1, max_seconds=600)
                if proof["status"] != "PASS_EXACT_RECORD_POLYNOMIALS":
                    raise ValueError(proof)
                frontier.append({"carries": carries, "qubits": native(operations).num_qubits,
                                 "toffolis": sum(line.startswith("CCX ") for line in operations),
                                 "valid_signed_transitions": states, "record_proof": proof["status"],
                                 "padded_measurements": proof["symbolic_fresh_hmr_variables"]})
            result[label] = frontier
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker-dir", default=DEFAULT_CHECKER, type=Path)
    parser.add_argument("--phase-dir", default=DEFAULT_CHECKER.parent / "invsqrt", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = json.dumps(prove(args.checker_dir, args.phase_dir), indent=2) + "\n"
    if args.output:
        args.output.write_text(report)
    else:
        print(report, end="")
