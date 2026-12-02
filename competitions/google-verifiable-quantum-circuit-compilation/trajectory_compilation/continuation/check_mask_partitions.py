"""Independently replay the actual DQI mask's balanced-cut rank certificate.

This checker does not import the producer or its finite-field implementation.
It builds multiplication by carryless shifts, certifies the field modulus,
and uses division-free row elimination. A rank result constrains only a
separated linear representation of this fixed coefficient tensor. It is not
a quantum circuit-size bound or a bound after a nonlinear source pullback.
"""
from __future__ import annotations

import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path

import numpy as np

MODULUS = 0x1053
MASK_SHA256 = "bf6f36fa11be580942853f490aa59645679d6da255e1640237cb0da9bb1ef3d8"
COEFFICIENT_SHA256 = "9657e9b4de8edb65c9b0c3b602a12600c727c7e471e4fee26dffe2c72ddda16d"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def polynomial_remainder(a: int, b: int) -> int:
    if not b:
        raise ValueError("Zero polynomial divisor")
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def polynomial_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, polynomial_remainder(a, b)
    return a


def product(a: int, b: int) -> int:
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & 4096:
            a ^= MODULUS
    return value


def certify_field() -> dict:
    # Rabin's criterion for degree 12 over F_2; prime divisors of 12 are 2,3.
    x = 2
    frobenius = x
    checks = {}
    for i in range(1, 13):
        frobenius = product(frobenius, frobenius)
        if i in (4, 6):
            checks[str(i)] = polynomial_gcd(frobenius ^ x, MODULUS)
    if frobenius != x or checks != {"4": 1, "6": 1}:
        raise ValueError("The declared modulus is not irreducible")
    return {"modulus": hex(MODULUS), "degree": 12,
            "proper_subfield_gcds": checks, "twelfth_frobenius_fixes_x": True}


def multiplication_table() -> np.ndarray:
    values = np.arange(4096, dtype=np.uint16)
    shifted = [values]
    for _ in range(1, 12):
        doubled = shifted[-1] << 1
        shifted.append(doubled ^ np.where(doubled & 4096, MODULUS, 0).astype(np.uint16))
    table = np.zeros((4096, 4096), dtype=np.uint16)
    for value in range(1, 4096):
        low = value & -value
        table[value] = table[value ^ low] ^ shifted[low.bit_length() - 1]
    return table


def rank_without_division(matrix: np.ndarray, table: np.ndarray) -> int:
    a = np.array(matrix, dtype=np.uint16, copy=True)
    rank = 0
    for column in range(a.shape[1]):
        nonzero = np.flatnonzero(a[rank:, column])
        if not nonzero.size:
            continue
        pivot = rank + int(nonzero[0])
        a[[rank, pivot]] = a[[pivot, rank]]
        p = int(a[rank, column])
        # Multiplying a row by p is invertible. No normalization or inverse
        # table from the certificate producer is used.
        below = a[rank + 1:, column].copy()
        a[rank + 1:, column:] = (
            table[p, a[rank + 1:, column:]]
            ^ table[below[:, None], a[rank, column:][None, :]]
        )
        rank += 1
        if rank == a.shape[0]:
            break
    return rank


def matrix_product(a: np.ndarray, b: np.ndarray, table: np.ndarray) -> np.ndarray:
    if a.shape[1] != b.shape[0]:
        raise ValueError("Incompatible field matrices")
    out = np.zeros((a.shape[0], b.shape[1]), dtype=np.uint16)
    for i in range(a.shape[1]):
        out ^= table[a[:, i, None], b[i, None, :]]
    return out


def matrix_for(coefficients: np.ndarray, left: tuple[int, ...]) -> np.ndarray:
    right = tuple(i for i in range(12) if i not in left)
    def labels(bits):
        return np.asarray([
            sum(((v >> j) & 1) << bit for j, bit in enumerate(bits))
            for v in range(1 << len(bits))
        ], dtype=np.uint16)
    return coefficients[labels(left)[:, None] | labels(right)[None, :]]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError("Refusing to overwrite retained evidence")
    competition = args.repo / "competitions/google-verifiable-quantum-circuit-compilation"
    mask_path = competition / "observer_compilation/dqi/native_mask_coefficients.npz"
    if sha(mask_path) != MASK_SHA256:
        raise ValueError("Changed native mask archive")
    receipt_bytes = args.certificate.read_bytes()
    certificate = json.loads(receipt_bytes)
    if certificate["mask_file_sha256"] != MASK_SHA256 or certificate["field_modulus"] != hex(MODULUS):
        raise ValueError("Certificate source or field mismatch")
    with np.load(mask_path, allow_pickle=False) as archive:
        mask = np.array(archive["M_coefficients"], copy=True)
    if mask.shape != (4095,) or np.any(mask >= 4096):
        raise ValueError("Bad native mask coefficient shape or range")
    if hashlib.sha256(mask.astype("<u2").tobytes()).hexdigest() != COEFFICIENT_SHA256:
        raise ValueError("Changed native mask coefficients")
    coefficients = np.r_[mask, np.uint16(0)]
    field = certify_field()
    table = multiplication_table()
    expected = {(0,) + c for c in combinations(range(1, 12), 5)}
    supplied = certificate["balanced_bit_partitions"]["partitions"]
    keys = [tuple(row["left_bits"]) for row in supplied]
    if len(keys) != 462 or len(set(keys)) != 462 or set(keys) != expected:
        raise ValueError("Missing or repeated balanced partition")
    histogram = {}
    for row in supplied:
        left = tuple(row["left_bits"])
        right = tuple(i for i in range(12) if i not in left)
        if tuple(row["right_bits"]) != right:
            raise ValueError("Incorrect complement in partition")
        rank = rank_without_division(matrix_for(coefficients, left), table)
        if row["rank"] != rank or rank != 64:
            raise ValueError("Balanced rank claim failed")
        histogram[str(rank)] = histogram.get(str(rank), 0) + 1
    contiguous = []
    for cut in range(1, 12):
        rank = rank_without_division(matrix_for(coefficients, tuple(range(cut))), table)
        contiguous.append(rank)
        if certificate["mask_cut_ranks"][cut - 1]["rank"] != rank:
            raise ValueError("Contiguous rank claim failed")
    middle = matrix_for(coefficients, tuple(range(6)))
    inverse = np.asarray(certificate["mask_cut_ranks"][5]["inverse"], dtype=np.uint16)
    if inverse.shape != (64, 64) or np.any(inverse >= 4096):
        raise ValueError("Malformed inverse certificate")
    identity = np.eye(64, dtype=np.uint16)
    if not np.array_equal(matrix_product(middle, inverse, table), identity):
        raise ValueError("Right inverse certificate failed")
    if not np.array_equal(matrix_product(inverse, middle, table), identity):
        raise ValueError("Left inverse certificate failed")
    bad_inverse = inverse.copy()
    bad_inverse[0, 0] ^= 1
    if np.array_equal(matrix_product(middle, bad_inverse, table), identity):
        raise AssertionError("Corrupted inverse was accepted")
    singular = middle.copy()
    singular[0] = singular[1]
    if rank_without_division(singular, table) != 63:
        raise AssertionError("Repeated-row rank breaker failed")
    if args.certificate.read_bytes() != receipt_bytes or sha(mask_path) != MASK_SHA256:
        raise ValueError("Source changed during the check")
    result = {
        "status": "PASS_INDEPENDENT_RAW_MASK_PARTITION_REPLAY",
        "scope": "Fixed native coefficient tensor, GF(4096)-linear separated cuts only",
        "field": field,
        "mask_sha256": MASK_SHA256,
        "certificate_sha256": hashlib.sha256(receipt_bytes).hexdigest(),
        "checker_sha256": sha(Path(__file__)),
        "arithmetic": "Independent carryless-shift multiplication and division-free rank elimination",
        "balanced_partitions": 462,
        "rank_histogram": histogram,
        "contiguous_cut_ranks": contiguous,
        "two_sided_64_by_64_inverse": True,
        "negative_controls": {"corrupted_inverse_rejected": True, "repeated_row_rank": 63},
        "does_not_bound": ["nonlinear source-dependent encodings", "general quantum circuit size",
                           "all gauges", "other source-dependent extensions"],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
