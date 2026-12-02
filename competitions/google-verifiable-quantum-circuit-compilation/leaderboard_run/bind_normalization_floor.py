"""Bind the real DFTHC normalization bound to the organizer's fixed FeMoCo inputs."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from dfthcsos import verify
from dfthcsos.scoreinfra import reference


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def dec(value):
    return Decimal(value.numerator) / Decimal(value.denominator)


def bind(factorization):
    inputs = verify.load_inputs(factorization)
    eta = int(inputs.ref["electrons"])
    core = Fraction.from_float(float(inputs.ref["ecore"]))
    beta = Fraction.from_float(float(inputs.beta_1))
    upper = Fraction.from_float(float(inputs.energy_upper))
    floor = Fraction.from_float(float(verify.E_GAP_FLOOR))
    strength = core - eta * beta - upper
    if strength <= 0 or floor <= 0:
        raise ValueError("This strict positive lower bound requires positive host constants")
    square = floor * strength
    with localcontext() as ctx:
        ctx.prec = 60
        threshold = dec(square).sqrt()
    # Squaring rational endpoints gives a certificate independent of decimal square-root rounding.
    denominator = 10**12
    import math
    numerator = math.isqrt(square.numerator * denominator**2 // square.denominator)
    lower = Fraction(numerator, denominator)
    upper_bound = Fraction(numerator + 1, denominator)
    assert lower**2 <= square < upper_bound**2
    return {
        "scope": "Real-arithmetic organizer scoring equations, at the exact rational values of these binary64 inputs",
        "electrons": eta, "core_energy": str(core), "beta_1": str(beta), "energy_upper": str(upper),
        "strict_gap_floor": str(floor), "positive_base": str(strength), "squared_threshold": str(square),
        "sqrt_lower_rational": str(lower), "sqrt_upper_rational": str(upper_bound),
        "sqrt_threshold_decimal": str(threshold), "factorization_sha256": digest(factorization),
        "fcidump_sha256": digest(reference.check_fcidump()), "fixed_shifts_sha256": digest(reference.PACKAGED_FIXED_SHIFTS),
        "organizer_verifier_sha256": digest(verify.__file__),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("factorization", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.write_text(json.dumps(bind(args.factorization), indent=2) + "\n", encoding="utf-8")
