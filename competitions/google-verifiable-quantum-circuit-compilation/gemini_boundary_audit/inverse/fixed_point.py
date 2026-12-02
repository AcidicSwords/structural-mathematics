"""An integer phase representation with an eight- or nine-bit root divisor.

This is a scalar arithmetic specification, not a reversible circuit or resource
estimate. NumPy performs only bounded signed-integer operations; floating point
is used for diagnostic error ratios after all phase numerators are computed.
The independent checker uses Python integers and math.isqrt, without importing
this module, to verify every legal input and the complete output digests.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import time

import numpy as np

MAX_X = 3_133_452
REL_SCALE = 1 << 24


def nearest_fraction(value: Fraction) -> int:
    return (2 * value.numerator + value.denominator) // (2 * value.denominator)


def projected_coefficients(k: int, precision: int) -> tuple[int, int, int]:
    r_min = 1 << (k - 1)
    h = Fraction(1, r_min) + Fraction(1, 2 * r_min * r_min)
    coefficients = (
        1 - 5*h**3/64 + 245*h**4/1024,
        -1 + 45*h**2/32 - 245*h**3/64,
        Fraction(3, 2) - 15*h/4 + 245*h**2/32,
    )
    return tuple(nearest_fraction(c * (1 << precision)) for c in coefficients)


def specifications() -> list[dict]:
    return [
        dict(name="root9_phase35", root_bits=9, u_bits=27, coefficient_bits=30,
             phase_bits=35, coefficients=projected_coefficients(9, 30),
             provenance="Rational degree-four Taylor projection into a quadratic."),
        dict(name="root8_phase36", root_bits=8, u_bits=30, coefficient_bits=32,
             phase_bits=36, coefficients=projected_coefficients(8, 32),
             provenance="Same rational quadratic with a finer final phase lattice."),
        dict(name="root8_phase35_weighted", root_bits=8, u_bits=31, coefficient_bits=35,
             phase_bits=35, coefficients=(34359737221, -34356994308, 50568257590),
             provenance="Three global coefficients fit to the legal-input phase intervals; accepted only by exact all-input checking."),
    ]


def phase_numerators(spec: dict) -> tuple[np.ndarray, dict]:
    k, P, Q, L = (spec[key] for key in
                  ("root_bits", "u_bits", "coefficient_bits", "phase_bits"))
    if (k, P, Q, L) not in {(9, 27, 30, 35), (8, 30, 32, 36), (8, 31, 35, 35)}:
        raise ValueError("This implementation is bounded for the three declared specifications.")
    A, B, C = spec["coefficients"]
    x = np.arange(1, MAX_X + 1, dtype=np.int64)
    exponent = np.zeros_like(x)
    for bit in range(1, 22):
        exponent += x >= (1 << bit)
    s = (21 - exponent) // 2
    normalized = x << (2*s)
    shift = 22 - 2*k
    top = normalized >> shift
    # Exact bit-by-bit integer square root; no numerical sqrt enters the map.
    root = np.zeros_like(x)
    for bit in reversed(range(k)):
        trial = root | (1 << bit)
        root = np.where(trial*trial <= top, trial, root)
    assert np.all(root*root <= top) and np.all(top < (root+1)**2)
    residual = normalized - (root*root << shift)
    first_quotient = (residual << (P-shift-1)) // root
    U = (first_quotient + root//2) // root
    inner = B + ((C*U + (1 << (P-1))) >> P)
    H = A + ((U*inner + (1 << (P-1))) >> P)
    scale = L + s - (11-k) - Q
    numerator = H << np.maximum(scale, 0)
    denominator = root << np.maximum(-scale, 0)
    phase = (numerator + denominator//2) // denominator
    widths = {"root": int(root.max()).bit_length(),
              "normalized_residual": int(residual.max()).bit_length(),
              "first_quotient": int(first_quotient.max()).bit_length(),
              "U": int(U.max()).bit_length(), "H": int(H.max()).bit_length(),
              "largest_Horner_product_magnitude_bits":
                  max(int(np.max(C*U)).bit_length(), int(np.max(np.abs(U*inner))).bit_length())}
    assert widths["largest_Horner_product_magnitude_bits"] < 63
    return phase, widths


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("integer_phase_receipt.json"))
    args = parser.parse_args()
    started = time.perf_counter()
    rows = []
    xs = np.arange(1, MAX_X+1, dtype=np.float64)
    target = 1/np.sqrt(xs)
    tolerance = target/REL_SCALE
    for spec in specifications():
        phase, widths = phase_numerators(spec)
        error = phase/(1 << spec["phase_bits"]) - target
        relative = abs(error)/tolerance
        worst = int(np.argmax(relative))
        rows.append({**spec, "phase_sha256": hashlib.sha256(phase.astype("<i8").tobytes()).hexdigest(),
                     "scalar_value_widths": widths,
                     "floating_diagnostic_only": {
                         "failures": int(np.sum(relative > 1)),
                         "worst_x": worst+1, "worst_tolerance_fraction": float(relative[worst]),
                         "minimum_phase_margin_turns": float(np.min(tolerance-abs(error)))}})
    result = {"status": "SCALAR_INTEGER_SPECIFICATIONS_GENERATED",
              "scope": "No reversible lowering, register-restoration proof, complete gate count, or organizer replay is asserted.",
              "domain": [1, MAX_X], "relative_tolerance": "2^-24",
              "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "python": platform.python_version(), "numpy": np.__version__,
              "cases": rows, "elapsed_seconds": time.perf_counter()-started}
    args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
