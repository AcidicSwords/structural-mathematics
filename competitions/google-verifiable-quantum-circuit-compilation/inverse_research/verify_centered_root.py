"""Check the complete root encoding, every measurement history, and the centered phase polynomial."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

from centered_root import compile_operations, native


DEFAULT_CHECKER = Path(__file__).resolve().parents[1] / "contextual_compilation" / "math_bridge"


def check_coherent_reference(operations):
    z = np.arange(1 << 14, 1 << 16, dtype=np.uint32)
    x = z << 6
    wires = [(x >> j) & 1 for j in range(22)] + [np.zeros_like(z), np.zeros_like(z)]
    for line in operations:
        op, *arguments = line.split()
        q = [int(arg[1:]) for arg in arguments]
        if any(bit < 6 for bit in q):
            raise ValueError("The low six mantissa bits are used by the reference")
        if op == "X":
            wires[q[0]] ^= 1
        elif op == "CX":
            wires[q[1]] ^= wires[q[0]]
        elif op == "CCX":
            wires[q[2]] ^= wires[q[0]] & wires[q[1]]
        else:
            raise ValueError(f"Unexpected reference instruction {op}")
    root = 128 + sum(wires[i] << (i - 15) for i in range(15, 22))
    lower = sum(wires[i] << (i - 6) for i in range(6, 15)).astype(np.int64)
    residual = lower - 512 * (1 - wires[15].astype(np.int64))
    expected = np.fromiter((math.isqrt(int(value)) for value in z), dtype=np.int64)
    if not np.array_equal(root, expected) or np.any((root | 1)**2 + residual != z):
        raise ValueError("Incorrect integer root or signed remainder")
    if any(np.any(wire) for wire in wires[22:]):
        raise ValueError("The reference leaves dirty workspace")
    return {"normalized_high_words": len(z), "normalized_mantissas": len(z) * 64,
            "minimum_signed_residual": int(residual.min()), "maximum_signed_residual": int(residual.max())}


def quadratic_coefficients(q):
    # u=(n-d²)/d² lies in [m-a,m+a). Replace u³ with its degree-two projection on this interval.
    d = 8*q + 4
    m, a = Fraction(16, d*d), Fraction(8, d)
    p0 = 1 - Fraction(5, 16) * (m**3 - Fraction(3, 4)*a*a*m)
    p1 = -Fraction(1, 2) - Fraction(5, 16) * (Fraction(3, 4)*a*a - 3*m*m)
    p2 = Fraction(3, 8) - Fraction(15, 16)*m
    return p0/d, p1/d**3, p2/d**5


def check_quadratic():
    scale = 1 << 24
    worst = (0, None)
    total = 0
    for q in range(128, 256):
        d = 8*q + 4
        coefficients = quadratic_coefficients(q)
        den = math.lcm(*(v.denominator for v in coefficients))
        a, b, c = (int(v*den) for v in coefficients)
        low, high = (den*(scale - 1))**2, (den*(scale + 1))**2
        for n in range(64*q*q, 64*(q + 1)**2):
            delta = n - d*d
            numerator = a + (b + c*delta)*delta
            scaled_square = n*(scale*numerator)**2
            if numerator <= 0 or not low <= scaled_square <= high:
                raise ValueError(f"Centered quadratic exceeds the allowed interval at mantissa {n}")
            fraction = abs(math.sqrt(n)*numerator/den - 1) * scale
            if fraction > worst[0]:
                worst = fraction, n
            total += 1
    return {"integer_inequalities_passed": total, "bins": 128,
            "largest_tolerance_fraction_floating_diagnostic": worst[0], "worst_normalized_mantissa": worst[1]}


def prove(checker_dir):
    sys.path.insert(0, str(checker_dir.resolve()))
    from check_record_polynomials import check_file

    coherent = compile_operations(0, coherent=True)
    truth = check_coherent_reference(coherent)
    frontier = []
    with TemporaryDirectory() as directory:
        path = Path(directory) / "circuit.kmb"
        for count in range(7):
            row = {"extra_carry_qubits": count}
            for reverse, label in ((False, "forward"), (True, "inverse")):
                code = compile_operations(count, reverse)
                circuit = native(code)
                circuit.to_file(path, "kmb")
                digest = hashlib.sha256(path.read_bytes()).hexdigest()
                # Compare each measured direction with the independently evaluated unitary truth table.
                comparison = coherent + code if reverse else code + list(reversed(coherent))
                native(comparison).to_file(path, "kmb")
                result = check_file(path, minimum=0, maximum=(1 << 22) - 1, max_seconds=600)
                if result["status"] != "PASS_EXACT_RECORD_POLYNOMIALS":
                    raise ValueError(result)
                gates = Counter(line.split()[0] for line in code)
                row[label] = {"qubits": circuit.num_qubits, "toffolis": gates["CCX"], "sha256": digest,
                              "padded_measurements": result["symbolic_fresh_hmr_variables"],
                              "all_raw_words": 1 << 22, "equivalence": result["status"]}
            frontier.append(row)
    return {"status": "PASS_CENTERED_ROOT_AND_PHASE_APPROXIMATION", "reference": truth,
            "native_circuit_frontier": frontier, "quadratic": check_quadratic()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker-dir", type=Path, default=DEFAULT_CHECKER)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    receipt = json.dumps(prove(args.checker_dir), indent=2) + "\n"
    if args.output:
        args.output.write_text(receipt)
    else:
        print(receipt, end="")
