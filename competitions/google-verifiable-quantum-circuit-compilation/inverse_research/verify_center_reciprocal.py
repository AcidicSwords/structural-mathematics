"""Verify the normalized center-phase block and its compatibility with the within-bin quadratic."""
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

from centered_root import native
from center_reciprocal import compile_center
from verify_centered_root import DEFAULT_CHECKER, quadratic_coefficients


def center_phase(operations, digits, width):
    high = np.arange(1 << 14, 1 << 16, dtype=np.uint32)
    x = high << 6
    wires = [(x >> j) & 1 for j in range(22)] + [np.zeros_like(x) for _ in range(width - 22)]
    phase = np.zeros(len(x), dtype=np.uint64)
    for line in operations:
        words = line.split()
        op = words[0]
        if "if" in words:
            continue  # All padded HMR outcomes are zero in this numerical trace.
        bits = [int(token[1:]) for token in words if token.startswith("q")]
        if any(q < 6 for q in bits):
            raise ValueError("The center depends on the low six mantissa bits")
        if op == "X":
            wires[bits[0]] ^= 1
        elif op == "CX":
            wires[bits[1]] ^= wires[bits[0]]
        elif op == "CCX":
            wires[bits[2]] ^= wires[bits[0]] & wires[bits[1]]
        elif op == "HMR":
            wires[bits[0]] *= 0
        elif op == "Z_POW":
            weight = Fraction(words[2]) * (1 << (digits + 9))
            if weight.denominator != 1:
                raise ValueError("The angle is outside the exact phase lattice")
            phase += int(weight) * wires[bits[0]].astype(np.uint64)
        else:
            raise ValueError(f"Unsupported instruction {op!r}")
    roots = np.fromiter((math.isqrt(int(z)) for z in high), dtype=np.int64)
    required = ((256 << digits) // (2 * roots + 1)).astype(np.uint64)
    if not np.array_equal(phase, required):
        raise ValueError("An emitted center phase differs from the truncated odd reciprocal")
    if any(np.any(wires[j] ^ ((x >> j) & 1)) for j in range(22)) or any(np.any(w) for w in wires[22:]):
        raise ValueError("Unrestored input or dirty workspace on the zero record")


def check_quantized_center(digits):
    limit = 1 << 24
    worst = (0, None)
    for q in range(128, 256):
        d = 8*q + 4
        approximate_center = Fraction((256 << digits) // (2*q + 1), 1 << (digits + 10))
        a, b, c = quadratic_coefficients(q)
        a += approximate_center - Fraction(1, d)
        den = math.lcm(a.denominator, b.denominator, c.denominator)
        a, b, c = (int(value*den) for value in (a, b, c))
        lo, hi = (den*(limit-1))**2, (den*(limit+1))**2
        for n in range(64*q*q, 64*(q+1)**2):
            delta = n - d*d
            p = a + (b + c*delta)*delta
            squared = n*(p*limit)**2
            if p <= 0 or not lo <= squared <= hi:
                raise ValueError(f"Quantized center plus the exact correction fails at {n}")
            error = abs(math.sqrt(n)*p/den - 1) * limit
            if error > worst[0]:
                worst = error, n
    return {"normalized_integer_inequalities_passed": 3 * (1 << 20),
            "largest_tolerance_fraction_floating_diagnostic": worst[0], "worst_mantissa": worst[1]}


def prove(checker_dir):
    sys.path.insert(0, str(checker_dir.resolve()))
    from check_record_polynomials import check_file

    digits = 26
    frontier = []
    with TemporaryDirectory() as directory:
        path = Path(directory) / "center.kmb"
        for carries in range(8):
            ops = compile_center(carries, digits)
            circuit = native(ops)
            center_phase(ops, digits, circuit.num_qubits)
            circuit.to_file(path, "kmb")
            report = check_file(path, minimum=1 << 20, maximum=(1 << 22) - 1, max_seconds=600)
            if report["status"] != "PASS_EXACT_RECORD_POLYNOMIALS":
                raise ValueError(report)
            counts = Counter(line.split()[0] for line in ops)
            frontier.append({"qubits": circuit.num_qubits, "toffolis": counts["CCX"],
                             "fine_rotations": counts["Z_POW"], "padded_measurements": report["symbolic_fresh_hmr_variables"],
                             "sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    return {"status": "PASS_NORMALIZED_CENTER_PHASE_BLOCK", "digits": digits,
            "normalized_mantissas": 3 * (1 << 20), "native_frontier": frontier,
            "center_plus_scalar_correction": check_quantized_center(digits)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker-dir", type=Path, default=DEFAULT_CHECKER)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(prove(args.checker_dir), indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")
