"""Exact dyadic covariance checks for DFTHC copy-gauge transformations.

All serialized float64 coefficients are interpreted as their exact dyadic values.
No eigenvalue threshold or float matrix product is used in the certificate.
The physical-vector norm bounds use the mathematical unit-vector contract.
This is a perturbation certificate, not an official competition verifier.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import io
import json
import math
from pathlib import Path
import zipfile

import numpy as np


ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "structure_transport/reference_inputs/chemistry_source.zip"
SOURCE_SHA = "33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec"


def read_arrays(path: Path) -> tuple[dict[str, np.ndarray], str]:
    if path.suffix == ".zip":
        with zipfile.ZipFile(path) as archive:
            content = archive.read("dfthcsos/submission.npz")
    else:
        content = path.read_bytes()
    with np.load(io.BytesIO(content), allow_pickle=False) as data:
        arrays = {key: data[key].copy() for key in data.files}
    return arrays, hashlib.sha256(content).hexdigest()


def ceiling_sqrt(n: int) -> int:
    root = math.isqrt(n)
    return root + (root * root != n)


def encode_dyadics(a: np.ndarray, b: np.ndarray) -> tuple[np.ndarray, np.ndarray, int]:
    if any(array.dtype.kind != "f" or array.dtype.itemsize != 8 for array in (a, b)):
        raise ValueError("Exact coefficient inputs must be real IEEE binary64 arrays")
    if not np.isfinite(a).all() or not np.isfinite(b).all():
        raise ValueError("Nonfinite coefficients are not valid inputs")
    ratios = [[float(x).as_integer_ratio() for x in array.flat] for array in (a, b)]
    exponent = max(denominator.bit_length() - 1 for pairs in ratios for _, denominator in pairs)
    integers = []
    for array, pairs in zip((a, b), ratios):
        values = [numerator << (exponent - (denominator.bit_length() - 1))
                  for numerator, denominator in pairs]
        integers.append(np.asarray(values, dtype=object).reshape(array.shape))
    return integers[0], integers[1], exponent


def rational_record(value: Fraction) -> dict:
    return {"numerator": str(value.numerator), "denominator": str(value.denominator),
            "float_diagnostic": float(value)}


def certify(before: dict[str, np.ndarray], after: dict[str, np.ndarray]) -> dict:
    if set(before) != set(after):
        raise ValueError("NPZ fields changed")
    for key in before:
        if key not in ("W", "H2_I") and (before[key].dtype != after[key].dtype
                                           or not np.array_equal(before[key], after[key])):
            raise ValueError(f"Protected field changed: {key}")
    w0, w1 = before["W"], after["W"]
    h0, h1 = before["H2_I"], after["H2_I"]
    if any(array.dtype.kind != "f" or array.dtype.itemsize != 8 for array in (w0, w1, h0, h1)):
        raise ValueError("Exact coefficient inputs must be real IEEE binary64 arrays")
    if w0.ndim != 3 or w1.ndim != 3 or h0.ndim != 2 or h1.ndim != 2:
        raise ValueError("W must be rank three and H2_I must be rank two")
    if w0.shape != w1.shape or h0.shape != h1.shape or h0.shape != (w0.shape[0], w0.shape[2]):
        raise ValueError("Incompatible coefficient shapes")
    r_count, b_count, _ = w0.shape
    if (before["U"].ndim != 3 or before["U"].shape[:2] != (r_count, b_count)
            or min(w0.shape) <= 0 or before["U"].shape[-1] <= 0):
        raise ValueError("Incompatible physical-vector shape")
    n = before["U"].shape[-1]
    a0 = np.concatenate((w0, h0[:, None, :]), axis=1)
    a1 = np.concatenate((w1, h1[:, None, :]), axis=1)
    reports = []
    total_tensor_bound = Fraction(0)
    total_one_body_bound = Fraction(0)
    total_offset_square_difference = Fraction(0)
    exact_equal = True
    for r in range(r_count):
        x, y, exponent = encode_dyadics(a0[r], a1[r])
        error = y @ y.T - x @ x.T  # Python integer arithmetic, exactly.
        denominator = 1 << (2 * exponent)
        nonzero = sum(int(value != 0) for value in error.flat)
        exact_equal &= nonzero == 0
        square_sum = sum(int(value) ** 2 for value in error[:b_count, :b_count].flat)
        # ||F E F^T||_F <= ||F||_2^2 ||E||_F <= B ||E||_F,
        # where columns of F are vec(u_b u_b^T), each of norm one.
        tensor_bound = Fraction(b_count * ceiling_sqrt(square_sum), denominator)
        # Physical offset o_c = h_c - sum_b w_bc, if h stores direct w_B.
        # Also invariant when h stores o: then the simpler E_wh column applies.
        cross = error[:b_count, b_count] - error[:b_count, :b_count].sum(axis=1)
        cross_square_sum = sum(int(value) ** 2 for value in cross)
        one_body_bound = Fraction(ceiling_sqrt(b_count * cross_square_sum), denominator)
        offset_int = (int(error[b_count, b_count])
                      - 2 * sum(int(value) for value in error[:b_count, b_count])
                      + sum(int(value) for value in error[:b_count, :b_count].flat))
        offset_difference = Fraction(offset_int, denominator)
        total_tensor_bound += tensor_bound
        total_one_body_bound += one_body_bound
        total_offset_square_difference += offset_difference
        reports.append({"group": r, "coefficient_denominator_exponent": exponent,
                        "nonzero_covariance_entries": nonzero,
                        "two_body_frobenius_bound": rational_record(tensor_bound),
                        "one_body_correction_frobenius_bound": rational_record(one_body_bound),
                        "offset_square_difference": rational_record(offset_difference)})
    # Nuclear norm and trace are sqrt(N)-Lipschitz in Frobenius norm.
    # Integer ceiling makes this upper bound rational and outward-rounded.
    # Host paper eq.57: E_SOS = fixed - (||h1'||_* - Tr(h1')) - ||offset||^2/2.
    sos_gap_bound = (2 * ceiling_sqrt(n) * total_one_body_bound
                     + abs(total_offset_square_difference) / 2)
    return {
        "status": "EXACT_COVARIANCE_EQUAL" if exact_equal else "EXACT_DYADIC_PERTURBATION_BOUND",
        "coefficient_interpretation": "H2_I is direct w_B; physical offset is H2_I - sum_b W",
        "arithmetic": "exact integers/rationals on serialized dyadic coefficients",
        "protected_fields_equal": True,
        "hypotheses": ["unchanged unit Majorana vectors", "unchanged one-body/symmetry source terms",
                       "same physical coefficient convention as declared"],
        "two_body_tensor_frobenius_bound": rational_record(total_tensor_bound),
        "one_body_correction_frobenius_bound": rational_record(total_one_body_bound),
        "offset_square_difference": rational_record(total_offset_square_difference),
        "sos_gap_absolute_change_bound": rational_record(sos_gap_bound),
        "official_acceptance_certified": False,
        "scope": "The certificate bounds coefficient perturbations; it does not run raw-integral, eigenvector-matching, or circuit checks.",
        "groups": reports,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    before, source_hash = read_arrays(args.source)
    after, candidate_hash = read_arrays(args.candidate)
    if args.source.resolve() == SOURCE.resolve() and source_hash != SOURCE_SHA:
        raise ValueError("Pinned source NPZ mismatch")
    result = certify(before, after)
    result.update(source_npz_sha256=source_hash, candidate_npz_sha256=candidate_hash,
                  certificate_source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    content = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(content)
    else:
        print(content, end="")


if __name__ == "__main__":
    main()
