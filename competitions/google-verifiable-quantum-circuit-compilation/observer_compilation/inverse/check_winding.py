"""Check a cyclic-remainder representation against the actual retained phase model.

This is a whole-domain scalar equality/accuracy check, not a circuit generator.
The retained source's integer_phases function is executed for comparison; its
module-level native/Kickmix imports are not loaded. The proposed representation
and its acceptance check use Python integers only.
"""
from __future__ import annotations

import argparse
import ast
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import struct

import numpy as np


HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parents[1]
RESEARCH = COMPETITION / "inverse_research"
MAXIMUM = 3_133_452
RELATIVE_SCALE = 1 << 24
QUOTIENT_MODULUS = 1 << 20
PHASE_DENOMINATOR = 1 << 36


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_retained_reference():
    source = RESEARCH / "verify_integer_dividend.py"
    parsed = ast.parse(source.read_text())
    functions = [node for node in parsed.body if isinstance(node, ast.FunctionDef)
                 and node.name in {"round_shift", "integer_phases"}]
    require({node.name for node in functions} == {"round_shift", "integer_phases"},
            "Retained reference functions not found")
    namespace = {"np": np}
    exec(compile(ast.Module(body=functions, type_ignores=[]), str(source), "exec"), namespace)
    return namespace["integer_phases"], sha256(source.read_bytes()).hexdigest()


def signed20(value):
    value %= QUOTIENT_MODULUS
    return value - QUOTIENT_MODULUS if value >= QUOTIENT_MODULUS // 2 else value


def continuation(linear, modulus, exponent):
    j = (linear + 256) >> 9
    a, b = divmod(j, 32)
    cubic = (a + 1) // 2
    correction = (3 * a * a + (5 * cubic ** 3 + 512) // 1024
                  + (3 * a * b + 16) // 16 + (3 * b * b + 640) // 1024)
    dividend = (256 << 19) + linear + correction
    unbounded = (dividend << 7) // modulus
    quotient = min(unbounded, (1 << 26) - 1)
    wrapped = quotient >> (26 - exponent)
    rotated = ((quotient << exponent) & ((1 << 26) - 1)) | wrapped
    return (rotated + (wrapped << 26) - (wrapped & 127)) % PHASE_DENOMINATOR, unbounded >= 1 << 26


def audit():
    reference, model_hash = load_retained_reference()
    native_receipt_path = RESEARCH / "integer_dividend_verification.json"
    inherited = json.loads(native_receipt_path.read_text())["quotient_ring"]
    native_source_hashes = inherited["compiler_sources_sha256"]
    for filename, expected in native_source_hashes.items():
        require(sha256((RESEARCH / filename).read_bytes()).hexdigest() == expected,
                f"Inherited native receipt source changed: {filename}")
    exact_checker = COMPETITION / "contextual_compilation/invsqrt/check_exact_phase.py"
    require(sha256(exact_checker.read_bytes()).hexdigest() == inherited["phase_checker_sha256"],
            "Inherited native receipt and exact phase checker disagree")

    coefficients = {}
    for root in range(128, 256):
        m = 2 * root + 1
        d = m * m
        c, alpha, inverse = (d - 1) // 2, pow(2, 22, d), pow(d, -1, QUOTIENT_MODULUS)
        minimum_r, maximum_r = -32 * m - 15, 32 * m - 16
        require(maximum_r - minimum_r < d and gcd(alpha, d) == 1,
                "Residual coordinate not injective on its actual root bin")
        lo = (minimum_r * (1 << 22) + c) // d
        hi = (maximum_r * (1 << 22) + c) // d
        require(-(1 << 19) < lo <= hi < 1 << 19, "Signed quotient lift not unique")
        h = (d - 1) // 8
        require(d == 1 + 8 * h, "Odd square modulo eight")
        finite_series = sum((-8 * h) ** j for j in range(7)) % QUOTIENT_MODULUS
        require(finite_series == inverse and d * inverse % QUOTIENT_MODULUS == 1,
                "Finite inverse series failed")
        coefficients[root] = (m, d, c, alpha, inverse)

    phase_digest, native_model_digest = sha256(), sha256()
    largest_remainder = largest_abs_linear = 0
    saturation_inputs = []
    missing_remainder = None
    # These are the exact bounds used by the retained ideal phase checker.
    lower = (PHASE_DENOMINATOR * (RELATIVE_SCALE - 1)) ** 2
    upper = (PHASE_DENOMINATOR * (RELATIVE_SCALE + 1)) ** 2
    chunk = 65536
    for start in range(1, MAXIMUM + 1, chunk):
        stop = min(start + chunk, MAXIMUM + 1)
        raw = np.arange(start, stop, dtype=np.int64)
        expected = reference(raw, inplace=True, ring=True)
        native_model_digest.update(expected.astype("<u8", copy=False).tobytes())
        packed = bytearray()
        for offset, x in enumerate(range(start, stop)):
            exponent = (22 - x.bit_length()) // 2
            normalized = x << (2 * exponent)
            root = isqrt(normalized >> 6)
            m, d, c, alpha, inverse = coefficients[root]
            residual = 16 * d - normalized
            # Only a residue modulo d is formed in the new representation.
            remainder = (alpha * residual + c) % d
            linear = signed20((c - remainder) * inverse)
            direct = ((residual << 22) + c) // d
            require(linear == direct, f"Cyclic correction differs at x={x}")
            phase, saturated = continuation(linear, m, exponent)
            require(phase == int(expected[offset]), f"Retained full phase differs at x={x}")
            lifted = phase + PHASE_DENOMINATOR if x == 1 and phase < PHASE_DENOMINATOR // 2 else phase
            measured = lifted * lifted * x * RELATIVE_SCALE * RELATIVE_SCALE
            require(lower <= measured <= upper, f"Exact ideal phase accuracy failed at x={x}")
            packed.extend(struct.pack("<Q", phase))
            largest_remainder = max(largest_remainder, remainder)
            largest_abs_linear = max(largest_abs_linear, abs(linear))
            if saturated:
                saturation_inputs.append(x)
            wrong = signed20(c * inverse)
            if missing_remainder is None and wrong != linear:
                wrong_phase, _ = continuation(wrong, m, exponent)
                if wrong_phase != phase:
                    missing_remainder = {"x": x, "root": root, "correct_linear": linear,
                                         "linear_if_remainder_discarded": wrong,
                                         "correct_phase_numerator": phase,
                                         "wrong_phase_numerator": wrong_phase}
        phase_digest.update(packed)
    require(phase_digest.hexdigest() == native_model_digest.hexdigest(), "Whole phase-vector hashes differ")
    require(missing_remainder is not None, "No actual-input missing-remainder breaker recorded")
    require(largest_remainder < 1 << 18 and largest_abs_linear < 1 << 19, "Claimed coordinate widths failed")
    return {
        "status": "PASS_EXACT_CYCLIC_REMAINDER_MODEL",
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "raw_input_count": MAXIMUM, "root_bins_checked": len(coefficients),
        "new_phase_and_retained_phase_identical_on_every_input": True,
        "phase_vector_uint64_le_sha256": phase_digest.hexdigest(),
        "reference_phase_vector_uint64_le_sha256": native_model_digest.hexdigest(),
        "exact_squared_phase_acceptance_all_inputs": True,
        "maximum_observed_remainder": largest_remainder,
        "maximum_observed_absolute_linear_correction": largest_abs_linear,
        "remainder_coordinate_bits": 18, "signed_quotient_bits": 20,
        "retained_root_variable_bits": 7, "retained_exponent_bits": 4,
        "mathematical_boundary_encoding_bits": 29,
        "all_root_bin_maps_injective": True,
        "finite_inverse_series_checked_for_every_root_bin": True,
        "saturated_raw_inputs": saturation_inputs,
        "missing_remainder_breaker_on_actual_input": missing_remainder,
        "integer_dividend_modulus_breaker": {"dividend_pair": [0, 4], "divisor": 3,
                                               "quotient_modulus": 4, "quotient_residues": [0, 1]},
        "source_bindings": {
            "inverse_research/verify_integer_dividend.py": model_hash,
            "inverse_research/integer_dividend_verification.json": sha256(native_receipt_path.read_bytes()).hexdigest(),
            "contextual_compilation/invsqrt/check_exact_phase.py": sha256(exact_checker.read_bytes()).hexdigest(),
            **{f"inverse_research/{name}": value for name, value in native_source_hashes.items()},
        },
        "inherited_native_circuit_sha256": inherited["sha256"],
        "new_native_circuit_generated": False, "new_host_verification_run": False,
        "quantum_resource_improvement_verified": False,
        "scope": "Exact alternative scalar representation of the earlier correction, with the existing full phase continuation. The 29-coordinate boundary is an encoding size, not a compiled qubit count. No claim of a cheaper quantum implementation, new official score, or newly verified measurement cleanup.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "winding_audit.json")
    args = parser.parse_args()
    result = audit()
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
