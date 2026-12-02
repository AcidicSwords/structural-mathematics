"""Independent exact checks of the affine Gray gauge on a supplied actual NPZ."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

import numpy as np

from gray_gauge import GrayGauge, exact_orbitals, lower_gray, sha256, trig_twice


def check(source: Path, bits: int = 7) -> dict:
    started = time.perf_counter()
    model = GrayGauge.from_npz(source, bits)
    n, m = model.words.shape
    if (n, m, bits) != (1219, 75, 7):
        raise ValueError("This source-bound audit is for the actual 1219 by 75 seven-bit chemistry table")
    # Independent scalar identity, in the cyclotomic quotient ring, at every word
    # and all three node signs; this is stronger than sampling observed signs.
    grid = np.arange(1 << bits)
    cosine, sine = trig_twice(grid, bits)
    local_checks = 0
    for p in (0, 1):
        for left in (0, 1):
            for right in (0, 1):
                changed = ((-1 if left ^ right else 1) * grid + (1 << (bits - 1)) * (p ^ left)) % (1 << bits)
                if not np.array_equal(cosine[changed], (-1 if p ^ left else 1) * cosine):
                    raise ArithmeticError("The exact cosine transport identity failed")
                if not np.array_equal(sine[changed], (-1 if p ^ right else 1) * sine):
                    raise ArithmeticError("The exact sine transport identity failed")
                local_checks += len(grid)
    # Use the existing implementation as a separate integer oracle. It uses
    # signed modular words, not this module's Gray-coordinate update rule.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "leaderboard_run"))
    import projective_words
    read_bit = ((grid >> (bits - 1)) ^ (grid >> (bits - 2))) & 1
    masks_hash = hashlib.sha256()
    mask_width = (m + 7) // 8
    for address in range(n):
        masks = model.gray_masks(address)
        for i, row in enumerate(masks):
            if row[0] or row[-1] != 1 << i or sum(bool(mask) for mask in row[:-1]) > 1:
                raise ArithmeticError("The claimed sparse Gray coefficient form failed")
            for mask in row:
                masks_hash.update(mask.to_bytes(mask_width, "little"))
    # Check every basis direction on every actual source address, and validate
    # the formal coefficient masks against the separately evaluated integer map.
    for column in range(m):
        delta = np.zeros_like(model.words)
        delta[:, column] = 1
        changed, negative, signs = model.apply(delta)
        reference, ref_negative = projective_words.plant(
            model.words, model.edges, model.readout ^ delta, read_bit)
        if not np.array_equal(changed, reference) or not np.array_equal(negative, ref_negative):
            raise ArithmeticError(f"The integer reference disagrees at basis direction {column}")
        actual = lower_gray(changed, bits) ^ model.base_gray
        for address in range(n):
            predicted = np.array([sum(((mask >> column) & 1) << bit for bit, mask in enumerate(row))
                                  for row in model.gray_masks(address)], dtype=np.int64)
            if not np.array_equal(predicted, actual[address]):
                raise ArithmeticError("A coefficient mask disagrees with the independent integer action")
        if np.any(signs[:, 0]) or not np.all(signs[:, m:] == negative[:, None]):
            raise ArithmeticError("The root or leaf-sign condition failed")
    # The canonical representative has equal top two binary bits at identical
    # angular resolution. Check its entire 1219 by 76 output, independently.
    canonical, negative, _ = model.apply(model.readout)
    if np.any(((canonical >> (bits - 1)) ^ (canonical >> (bits - 2))) & 1):
        raise ArithmeticError("The canonical top Gray bit is not zero")
    old_orbitals, old_depth = exact_orbitals(model.words, model.edges, bits)
    new_orbitals, new_depth = exact_orbitals(canonical, model.edges, bits)
    if not np.array_equal(old_depth, new_depth):
        raise ArithmeticError("The exact reference denominators disagree")
    new_orbitals *= (1 - 2 * negative.astype(np.int64))[:, None, None]
    if not np.array_equal(old_orbitals, new_orbitals):
        raise ArithmeticError("The full exact orbital evaluation failed")
    # A non-gauge perturbation must not receive the same exact certificate.
    broken = canonical.copy()
    broken[0, 0] = (broken[0, 0] + 1) % (1 << bits)
    broken_orbitals, _ = exact_orbitals(broken[:1], model.edges, bits)
    if np.array_equal(broken_orbitals[0], old_orbitals[0]) or np.array_equal(broken_orbitals[0], -old_orbitals[0]):
        raise ArithmeticError("The one-word breaker was not rejected")
    try:
        model.apply(np.full(model.words.shape, 2, dtype=np.int64))
    except ValueError:
        non_boolean_rejected = True
    else:
        raise ArithmeticError("Non-Boolean gauge input was accepted")
    inactive, zero_leaves = model.inactive()
    return {
        "status": "EXACT_AFFINE_GAUGE_AND_CANONICAL_REPRESENTATIVE_VERIFIED",
        "source_npz_sha256": sha256(source),
        "source_shape": [n, m], "bits": bits,
        "coefficient_operator_sha256": masks_hash.hexdigest(),
        "coefficient_serialization": "address,rotation,lower_Gray_bit; 10-byte little-endian GF2 masks",
        "coefficient_operator_rows": n * m * bits,
        "coefficient_operator_columns": n * m,
        "operator_rank_exact": n * m,
        "rank_witness": "The top lower-Gray output bit for each word is its own independent delta coordinate",
        "lower_gray_convention": "gamma[0]=w[0]; gamma[j]=w[j] XOR w[j-1]",
        "scalar_cyclotomic_checks": local_checks,
        "actual_address_basis_checks": n * m,
        "exact_full_orbital_coefficients_checked": int(old_orbitals.size),
        "maximum_leaf_denominator_exponent": int(old_depth.max()),
        "canonical_words_sha256": hashlib.sha256(canonical.astype("<i8").tobytes()).hexdigest(),
        "canonical_changed_words": int(np.count_nonzero(canonical != model.words)),
        "canonical_negative_rows": int(np.count_nonzero(negative)),
        "canonical_equal_top_binary_bits": True,
        "canonical_angles_retain_original_resolution": True,
        "inactive_source_words": int(inactive.sum()),
        "inactive_words_per_batch": inactive.reshape(n, 15, 5).sum(axis=(0, 2)).tolist(),
        "zero_final_source_components": int(zero_leaves.sum()),
        "non_boolean_delta_rejected": non_boolean_rejected,
        "one_word_non_gauge_breaker_rejected": True,
        "source_files": {name: sha256(Path(__file__).with_name(name)) for name in ("gray_gauge.py", "check_gray_gauge.py")},
        "scope": "All node-sign gauges with one common final leaf sign; exact finite cyclotomic replay on this actual source. Does not characterize every equivalent table when source amplitudes vanish.",
        "compiler_cost_reduction_demonstrated": False,
        "official_verifier_run": False,
        "seconds": time.perf_counter() - started,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = check(args.source)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
