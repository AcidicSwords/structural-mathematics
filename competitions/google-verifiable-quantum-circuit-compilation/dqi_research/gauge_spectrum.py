"""Recover the native field chart and construct legal masks with prescribed optimal agreement."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import numpy as np

from build_selector import (
    FULL_ANCHORS,
    RESIDUAL_MAPS,
    ROOTS,
    WIDTH,
    inverse,
    read_gauge_matrices,
    require_digest,
)
from gauge_optimum import exact_profile, images, snapshot_words


def field_chart(table):
    """Prove that the normalized matrices are scalar multiplications in one finite field."""
    q, n = table.shape
    if len(np.unique(table[:, 0])) != q:
        raise ValueError("A_0 must be invertible")
    to_input = np.argsort(table[:, 0])
    # B=A_1 A_0^{-1}. Its orbit of 1 must exhaust all nonzero words.
    generator = table[to_input, 1]
    orbit = set()
    powers = []
    x = 1
    while x not in orbit:
        orbit.add(x)
        powers.append(x)
        x = int(generator[x])
    if x != 1 or orbit != set(range(1, q)):
        raise ValueError("The proposed generator lacks a full nonzero orbit")
    basis = 1 << np.arange(WIDTH)
    if not np.array_equal(
        table[to_input[generator[basis]]], generator[table[to_input[basis]]]
    ):
        raise ValueError("A normalized native map does not commute with the generator")
    slopes = table[to_input[1]]
    if 0 in slopes or len(np.unique(slopes)) != n:
        raise ValueError("The ordinary slope coordinates are not distinct and nonzero")
    # Independently test every nonzero input for all possible equal coordinate images.
    nonzero = np.sort(table[1:], axis=1)
    if np.any(nonzero[:, 0] == 0) or np.any(nonzero[:, 1:] == nonzero[:, :-1]):
        raise ValueError("Two native coordinates can agree on a nonzero input")
    u = int(table[1, 0])
    linear = table[1]  # T_i u, where T_i = A_i A_0^{-1}.
    return table[to_input[linear], np.arange(n)], u, powers, slopes


def apply_matrix(matrix, word):
    return sum(((word & row).bit_count() % 2) << i for i, row in enumerate(matrix))


def lift_mask(maps, residual):
    """Solve a private binary block in each row, then replay the entire sparse map."""
    rows = [[] for _ in residual]
    count = Counter()
    with maps.open(encoding="ascii") as stream:
        for line in stream:
            if line.startswith("#"):
                continue
            i, j, *coeff = line.split()
            i, j = int(i), int(j)
            rows[i].append((j, [int(x, 16) for x in coeff]))
            count[j] += 1
    if set(count) != set(range((1 << WIDTH) - 1)):
        raise ValueError("Unexpected measurement word domain")
    mask = np.zeros(len(count), dtype="<u2")
    for i, row in enumerate(rows):
        private = [(j, matrix) for j, matrix in row if count[j] == 1]
        if len(private) != 1:
            raise ValueError(f"Expected a private word at {i}")
        j, matrix = private[0]
        mask[j] = apply_matrix(inverse(matrix), int(residual[i]))
    for i, row in enumerate(rows):
        value = 0
        for j, matrix in row:
            if mask[j]:
                value ^= apply_matrix(matrix, int(mask[j]))
        if value != residual[i]:
            raise ValueError(f"Lifted mask differs at {i}")
    return mask


def check_pair_result(path, captured, table):
    data = json.loads(path.read_text(encoding="utf-8"))
    n = data["ordinary_sites"]
    if not 1 <= n <= ROOTS:
        raise ValueError("Unexpected pair decoder slope count")
    to_native = np.argsort(table[:, 0])
    for residual, (merit, x, y) in zip(captured, data["profiles"], strict=True):
        if not (0 <= x < len(table) and 0 <= y < len(table)):
            raise ValueError("Pair gave a gauge outside the native field")
        checked = exact_profile(table[:, :n], residual[:n], incumbent=(to_native[x], y))
        if checked["merit"] != merit or checked["native"] != merit:
            raise ValueError(
                "Pair result differs from the native-coordinate exhaustive optimum"
            )
    return {
        "ordinary_sites": n,
        "verified_profiles": len(captured),
        "result_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("maps", type=Path)
    p.add_argument("receipt", type=Path)
    p.add_argument(
        "--merit",
        type=int,
        default=2,
        help="Desired exact optimum, 2 through 4026 inclusive",
    )
    p.add_argument(
        "--mask", type=Path, help="Write the physical 4095-word measurement mask"
    )
    p.add_argument(
        "--avoid-anchors",
        action="store_true",
        help="Keep all three inspected ordinary sites outside the zero gauge",
    )
    p.add_argument(
        "--native-choice",
        type=Path,
        help="Measure the gauge selected by the physical candidate on this mask",
    )
    p.add_argument(
        "--native-prefix",
        type=Path,
        help="Check every lane captured from this same constructed mask",
    )
    p.add_argument(
        "--snapshot",
        type=Path,
        help="Parent two-cut capture to export for the pair decoder",
    )
    p.add_argument(
        "--pair-input",
        type=Path,
        help="Write the verified field chart and all captured residuals",
    )
    p.add_argument(
        "--pair-result",
        type=Path,
        action="append",
        default=[],
        help="Cross-check a pair decoder output using the original binary matrices",
    )
    args = p.parse_args()
    if not 2 <= args.merit <= ROOTS + 2:
        p.error("Requested merit outside the attainable spectrum")
    require_digest(args.maps, RESIDUAL_MAPS)
    matrices = read_gauge_matrices(args.maps)
    table = images([matrices[i] for i in range(ROOTS)], WIDTH)
    deep, u, powers, slopes = field_chart(table)
    if bool(args.snapshot) != bool(args.pair_input or args.pair_result):
        p.error("--snapshot requires --pair-input or --pair-result, and conversely")
    if args.snapshot:
        captured = snapshot_words(args.snapshot)[:ROOTS].T
    if args.pair_input:
        with args.pair_input.open("xb") as out:
            for words in (powers, slopes, captured):
                out.write(np.asarray(words, dtype="<u2").tobytes(order="C"))
    residual = deep.copy()
    allowed = [
        i for i in range(ROOTS) if not args.avoid_anchors or i not in FULL_ANCHORS
    ]
    if args.merit - 2 > len(allowed):
        p.error("Too many requested zero positions for the retained anchors")
    residual[allowed[: args.merit - 2]] = 0
    # This numerical cross-check is independent of the polynomial-root proof.
    anchors = FULL_ANCHORS if args.avoid_anchors else ()
    profile = exact_profile(table, residual, anchors, incumbent=(0, 0))
    if profile["merit"] != args.merit or profile["native"] != args.merit:
        raise ValueError("Exhaustive optimum disagrees with the prescribed merit")
    mask = lift_mask(args.maps, residual)
    if args.native_prefix:
        native = snapshot_words(args.native_prefix, ROOTS)
        if not np.all(native == residual[:, None]):
            raise ValueError(
                "The actual native prefix disagrees with the constructed residual"
            )
    if args.mask:
        with args.mask.open("xb") as out:
            out.write(mask.tobytes())
    receipt = {
        "maps_sha256": RESIDUAL_MAPS,
        "generator_indices": [1, 0],
        "generator_orbit_length": len(table) - 1,
        "commuting_basis_tests": ROOTS * WIDTH,
        "distinct_nonzero_images_per_nonzero_input": ROOTS,
        "quadratic_coefficient_native_word": u,
        "length_with_two_bonus_sites": ROOTS + 2,
        "native_mask_words": len(mask),
        "minimum_distance": ROOTS + 1,
        "covering_radius": ROOTS,
        "requested_optimum": args.merit,
        "exhaustive_profile": profile,
        "gauge_pairs_examined": len(table) ** 2,
        "constructed_residual_sha256": hashlib.sha256(
            residual.astype("<u2").tobytes()
        ).hexdigest(),
        "physical_mask_sha256": hashlib.sha256(mask.tobytes()).hexdigest(),
    }
    if args.native_prefix:
        receipt["native_prefix_sha256"] = hashlib.sha256(
            args.native_prefix.read_bytes()
        ).hexdigest()
    if args.pair_result:
        receipt["pair_checks"] = [
            check_pair_result(path, captured, table) for path in args.pair_result
        ]
    if args.native_choice:
        native = snapshot_words(args.native_choice)
        if not np.all(native[:ROOTS] == residual[:, None]) or not np.all(
            native == native[:, :1]
        ):
            raise ValueError(
                "Physical selector did not see the same constructed mask in every lane"
            )
        mu, lam = map(int, native[ROOTS:, 0])
        score = (
            int(np.count_nonzero(residual ^ table[mu] == lam)) + (mu == 0) + (lam == 0)
        )
        if score > args.merit:
            raise ValueError("Emitted gauge exceeds the exhaustive optimum")
        receipt["physical_choice"] = {
            "mu": mu,
            "lambda": lam,
            "merit": score,
            "capture_sha256": hashlib.sha256(
                args.native_choice.read_bytes()
            ).hexdigest(),
        }
    with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(receipt, out, indent=2)
        out.write("\n")
    print("Physical words", len(mask), "exact optimum", profile["merit"])


if __name__ == "__main__":
    main()
