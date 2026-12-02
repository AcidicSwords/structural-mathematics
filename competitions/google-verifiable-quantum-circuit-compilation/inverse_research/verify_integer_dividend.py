"""Bind each native circuit and its compiler sources to the integer model and exact phase proofs."""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

from centered_root import native
from inplace_integer_dividend import compile_inplace_dividend
from integer_dividend import compile_integer_dividend
from reduce_integer_dividend import MAXIMUM, compile_reduced_dividend
from ring_integer_dividend import compile_quotient_ring
from verify_centered_root import DEFAULT_CHECKER


def round_shift(values, places):
    return (values + (1 << (places - 1))) >> places


def compiler_hashes(entry):
    directory = Path(__file__).resolve().parent
    pending, hashes = [directory/entry], {}
    while pending:
        path = pending.pop()
        if path.name in hashes:
            continue
        raw = path.read_bytes()
        hashes[path.name] = hashlib.sha256(raw).hexdigest()
        for node in ast.walk(ast.parse(raw)):
            if isinstance(node, ast.ImportFrom) and node.module:
                dependency = directory/(node.module + ".py")
                if dependency.is_file():
                    pending.append(dependency)
    return dict(sorted(hashes.items()))


def integer_phases(raw, inplace=False, ring=False):
    """Return the integer numerator of the circuit's 36-bit turn fraction."""
    exponent = (21 - np.floor(np.log2(raw)).astype(np.int64)) // 2
    normalized = raw << (2*exponent)
    root = np.sqrt(normalized >> 6).astype(np.int64)
    if np.any(64*root**2 > normalized) or np.any(normalized >= 64*(root + 1)**2):
        raise ValueError("Incorrect reference root")
    modulus = 2*root + 1
    residual = 16*modulus**2 - normalized
    if inplace:
        linear = (residual*(1 << 22) + modulus**2 // 2) // modulus**2
        j = round_shift(linear, 9)
        a, b = j // 32, j % 32
        cubic_input = (a + 1) // 2
        correction = 3*a*a + round_shift(5*cubic_input**3, 10) + (3*a*b + 16)//16 + (3*b*b + 640)//1024
    else:
        slope = ((1 << 35) + modulus**2 // 2) // modulus**2
        linear = round_shift(residual*slope, 13)
        j = round_shift(linear, 9)
        k = round_shift(linear, 15)
        correction = round_shift(3*j*j, 10) + round_shift(5*k*k*k, 10)
    dividend = (256 << 19) + linear + correction
    if ring:
        mask = (1 << 26) - 1
        quotient = np.minimum((dividend << 7) // modulus, mask)
        wrapped = quotient >> (26 - exponent)
        rotated = ((quotient << exponent) & mask) | wrapped
        return (rotated + (wrapped << 26) - (wrapped & 127)).astype(np.uint64) % np.uint64(1 << 36)
    return ((dividend << (7 + exponent)) // modulus).astype(np.uint64) % np.uint64(1 << 36)


def prove(checker_dir, phase_dir):
    sys.path[:0] = [str(checker_dir.resolve()), str(phase_dir.resolve())]
    from check_exact_phase import check_file as check_phase, execute_zero_record
    from check_record_polynomials import check_file as check_records

    reduced, changes = compile_reduced_dividend()
    inplace, inplace_changes = compile_inplace_dividend()
    ring, ring_changes = compile_quotient_ring()
    result = {"status": "PASS_INTEGER_DIVIDEND", "input_count": MAXIMUM,
              "full_domain_reductions": changes, "inplace_full_domain_reductions": inplace_changes,
              "ring_full_domain_reductions": ring_changes}
    with TemporaryDirectory() as directory:
        path = Path(directory) / "integer-dividend.kmb"
        for label, instructions in (("reference", compile_integer_dividend()), ("reduced", reduced),
                                    ("inplace", inplace), ("quotient_ring", ring)):
            circuit = native(instructions)
            circuit.to_file(path, "kmb")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            records = check_records(path, max_seconds=600)
            phase = check_phase(path)
            if records["status"] != "PASS_EXACT_RECORD_POLYNOMIALS" or phase["status"] != "PASS_EXACT_FIXED_RECORD_PHASE":
                raise ValueError((records, phase))
            if records["circuit_sha256"] != digest or phase["circuit_sha256"] != digest:
                raise ValueError("A source-bound proof uses a different circuit")
            state, _ = execute_zero_record(str(circuit), qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                                           input_qubits=list(range(22)))
            words = state.words(MAXIMUM)
            if state.width != 36 or len(words) != 1:
                raise ValueError("Unexpected dyadic phase lattice")
            for first in range(1, MAXIMUM + 1, 65536):
                raw = np.arange(first, min(first + 65536, MAXIMUM + 1), dtype=np.int64)
                expected = integer_phases(raw, inplace=label in ("inplace", "quotient_ring"), ring=label == "quotient_ring")
                if not np.array_equal(words[0][first-1:first-1 + len(raw)], expected):
                    raise ValueError(f"Native and reference numerators differ in the chunk beginning at {first}")
            counts = Counter(line.split()[0] for line in instructions)
            cubic = [line for line in instructions if line.startswith("CCZ ")]
            if any(" if b" not in line for line in cubic):
                raise ValueError("Unexpected unguarded cubic phase")
            angles = [Fraction(line.split()[2]).denominator for line in instructions if line.startswith("Z_POW ")]
            result[label] = {
                "sha256": digest, "qubits": circuit.num_qubits, "classical_bits": circuit.num_bits,
                "physical_gates": counts, "expected_native_toffoli_like": counts["CCX"] + counts["CSWAP"] + len(cubic)/2,
                "expected_T": angles.count(4), "fine_rotations": sum(denominator > 4 for denominator in angles),
                "integer_model_matches_every_input": True, "padded_measurements": records["symbolic_fresh_hmr_variables"],
                "record_proof": records["status"], "record_checker_sha256": records["checker_sha256"],
                "phase_proof": phase["status"], "phase_checker_sha256": phase["checker_sha256"],
                "worst_x": phase["worst_x"], "worst_tolerance_fraction_diagnostic": phase["worst_error_over_tolerance_diagnostic"],
            }
    result["quotient_ring"]["compiler_sources_sha256"] = compiler_hashes("ring_integer_dividend.py")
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
