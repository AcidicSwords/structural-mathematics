"""Prove the exponent-scaled center phase over the official raw inputs and all padded histories."""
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
from scaled_center_reciprocal import DIGITS, compile_scaled_center
from verify_centered_root import DEFAULT_CHECKER, quadratic_coefficients


def prove(checker_dir, phase_dir):
    sys.path[:0] = [str(checker_dir.resolve()), str(phase_dir.resolve())]
    from check_record_polynomials import check_file
    from check_exact_phase import execute_zero_record

    operations = compile_scaled_center()
    circuit = native(operations)
    with TemporaryDirectory() as directory:
        path = Path(directory) / "scaled-center.kmb"
        circuit.to_file(path, "kmb")
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        records = check_file(path, max_seconds=600)
    if records["status"] != "PASS_EXACT_RECORD_POLYNOMIALS":
        raise ValueError(records)
    state, _ = execute_zero_record(str(circuit), qubit_count=circuit.num_qubits,
                                   bit_count=circuit.num_bits, input_qubits=list(range(22)))
    count = 3_133_452
    x = np.arange(1, count + 1, dtype=np.int64)
    exponent = (21 - np.floor(np.log2(x)).astype(np.int64)) // 2
    normalized = x << (2 * exponent)
    quotient = np.sqrt(normalized >> 6).astype(np.int64)
    if np.any(64*quotient**2 > normalized) or np.any(64*(quotient+1)**2 <= normalized):
        raise ValueError("Incorrect reference root bin")
    expected = ((1 << (DIGITS + exponent)) // (8*quotient + 4)).astype(np.uint64)
    words = state.words(count)
    if len(words) != 1 or not np.array_equal(words[0], expected << np.uint64(state.width - DIGITS)):
        raise ValueError("The actual circuit phase differs from the scaled center value")
    # Verify compatibility between the implemented 36-bit center and the scalar within-bin correction.
    # The inequality is written in terms of the normalized mantissa and the unscaled phase.
    scale = 1 << 24
    worst = (0, None)
    number_checked = 0
    for k in range(11):
        for q in np.unique(quotient[exponent == k]):
            root = int(q)
            d = 8*root + 4
            a, b, c = quadratic_coefficients(root)
            center = Fraction((1 << (DIGITS+k)) // d, 1 << (DIGITS+k))
            a += center - Fraction(1, d)
            den = math.lcm(a.denominator, b.denominator, c.denominator)
            a, b, c = (int(v*den) for v in (a, b, c))
            low, high = (den*(scale-1))**2, (den*(scale+1))**2
            stride = 1 << (2*k)
            x_lo = max(1, (64*root*root + stride-1)//stride)
            x_hi = min(count+1, (64*(root+1)**2 + stride-1)//stride)
            for raw in range(x_lo, x_hi):
                number_checked += 1
                n = raw*stride
                r = n - d*d
                value = a + (b + c*r)*r
                if value <= 0 or not low <= n*(value*scale)**2 <= high:
                    raise ValueError(f"Scaled center with the exact quadratic exceeds tolerance at x={raw}")
                err = abs(math.sqrt(n)*value/den-1)*scale
                if err > worst[0]:
                    worst = err, raw
    if number_checked != count:
        raise ValueError("The integer phase check did not cover the specified domain")
    gates = Counter(line.split()[0] for line in operations)
    cc_z = [line for line in operations if line.startswith("CCZ ")]
    if any(" if b" not in line for line in cc_z):
        raise ValueError("Unexpected unconditional cubic phase in prefix unloading")
    denominators = [Fraction(line.split()[2]).denominator for line in operations if line.startswith("Z_POW ")]
    return {"status": "PASS_SCALED_CENTER_PHASE_BLOCK", "raw_input_count": count,
            "padded_measurements": records["symbolic_fresh_hmr_variables"], "qubits": circuit.num_qubits,
            "source_sha256": digest, "physical_gates": gates,
            "expected_toffoli_like": gates["CCX"] + gates["CSWAP"] + len(cc_z)/2,
            "expected_T": denominators.count(4), "fine_rotations": sum(d > 4 for d in denominators),
            "quantized_center_plus_exact_scalar_correction": {
                "integer_inequalities_passed": number_checked, "worst_fraction_floating_diagnostic": worst[0],
                "worst_x": worst[1]}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker-dir", default=DEFAULT_CHECKER, type=Path)
    parser.add_argument("--phase-dir", default=DEFAULT_CHECKER.parent / "invsqrt", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(prove(args.checker_dir, args.phase_dir), indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")
