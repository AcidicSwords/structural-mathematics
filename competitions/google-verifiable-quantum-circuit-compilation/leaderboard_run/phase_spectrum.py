"""Certify which Walsh characters a phase approximation must represent on two input cubes."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

import numpy as np


def walsh_modulo_turn(values):
    """Unnormalized Sylvester transform in the 64-bit turn group."""
    sums = np.asarray(values, dtype=np.uint64).copy()
    if sums.ndim != 1 or sums.size == 0 or sums.size & (sums.size - 1):
        raise ValueError("A Walsh cube needs a nonempty power-of-two number of values")
    stride = 1
    while stride < sums.size:
        block = sums.reshape(-1, 2 * stride)
        left = block[:, :stride].copy()
        right = block[:, stride:].copy()
        np.add(left, right, out=block[:, :stride])
        np.subtract(left, right, out=block[:, stride:])
        stride *= 2
    return sums


def check_transform():
    # Independent definition, including negative sums and uint64 wraparound.
    values = [0, 1, 2**63 + 17, 2**64 - 1, 53, 4, 7, 88]
    direct = [sum((-1 if (x & s).bit_count() % 2 else 1) * v
                  for x, v in enumerate(values)) % 2**64 for s in range(8)]
    if walsh_modulo_turn(values).tolist() != direct:
        raise ArithmeticError("Butterfly differs from the defining signed sums")


def required_masks(spectrum, budget, denominator):
    # Eighth-turn phase terms disappear upon taking the residue modulo one eighth.
    period = 2**64 // denominator
    mask = np.uint64(period - 1)
    positive = spectrum & mask
    negative = np.negative(positive) & mask
    distances = np.minimum(positive, negative)[1:]
    needed = np.flatnonzero(distances > budget) + 1
    remaining = distances[needed - 1]
    return {
        "phase_denominator": denominator,
        "required_nonconstant_masks": int(needed.size),
        "required_mask_bitset_sha256": hashlib.sha256(
            np.packbits(distances > budget, bitorder="little").tobytes()).hexdigest(),
        "minimum_distance_over_nonconstant_masks": int(distances.min()),
        "minimum_distance_over_required_masks": int(remaining.min()) if len(remaining) else None,
        "required_masks_by_hamming_weight": np.bincount(
            [int(s).bit_count() for s in needed]).tolist() if len(needed) else [],
    }


def audit(spec, reference_values, start, step, dimension):
    xs = np.uint64(start) + np.uint64(step) * np.arange(1 << dimension, dtype=np.uint64)
    if xs[-1] > spec.max_x:
        raise ValueError("Input cube extends outside the organizer domain")
    targets, tolerance = reference_values(spec, xs)
    # Each pre-rounding tracked phase is at most one extra unit from the checked interval.
    budget = sum(map(int, tolerance)) + xs.size
    spectrum = walsh_modulo_turn(targets)
    return {
        "first_x": start, "last_x": int(xs[-1]), "stride": step, "free_bits": dimension,
        "tolerance_sum_plus_one_unit_per_input": int(budget),
        "targets_sha256": hashlib.sha256(targets.astype("<u8", copy=False).tobytes()).hexdigest(),
        "spectral_tests": [required_masks(spectrum, budget, d) for d in (1, 8)],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path, help="Organizer data directory")
    args = parser.parse_args()
    data = args.data.resolve()
    sys.path[:0] = [str(data / "verifiers"), str(data / "kickmix")]
    from invsqrt import verify_submission_invsqrt as host

    check_transform()
    spec = host.ProblemSpecInvSqrt.for_n_p(10)
    source = Path(host.__file__)
    print(json.dumps({
        "host_inverse_verifier_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "units_per_turn": 2**64,
        "cubes": [audit(spec, host.reference_values, 1, 2, 20)] + [
            audit(spec, host.reference_values, 2**20, 1, m) for m in (20, 18, 16, 14, 12)],
    }, indent=2))


if __name__ == "__main__":
    main()
