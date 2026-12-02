"""Certify the GF(4) projection of the monic locator against every projected quadratic term."""

import argparse
import hashlib
import json
from pathlib import Path
import random
import numpy as np
from native_field_action import combine, echelon_insert
from native_locator import FORMS_SHA256


def rank_and_repairs(forms, binding):
    source = forms.read_bytes()
    if hashlib.sha256(source).hexdigest() != FORMS_SHA256:
        raise ValueError("Unexpected native comparator covectors")
    raw = [[int(v, 16) for v in cell[:12]] for cell in json.loads(source)["forms"]]
    const = 1 << 900
    entries = []
    for i, word in enumerate(raw):
        target = 4095 if i == 0 else 3
        def root_bit(frame):
            frame = int(frame)
            return combine(word, frame) ^ (const if not ((frame & target).bit_count() & 1) else 0)
        entries.append((root_bit(binding["centered_first"][i]), root_bit(binding["centered_second"][i])))
    mask = const - 1
    controls = {}
    for pair in entries:
        for value in pair:
            echelon_insert(value & mask, controls)
    axes = sorted(controls)
    width = len(axes)
    stride = (width + 7) // 8
    rng = random.Random(192231)
    u, v = [[rng.getrandbits(4160) for _ in range(900)] for _ in range(2)]
    zero = []
    pivots = {}
    quadratics, affines = [], []
    for j, (a, b) in enumerate(entries):
        aa = [k for k, source_bit in enumerate(axes) if (a >> source_bit) & 1]
        bb = [k for k, source_bit in enumerate(axes) if (b >> source_bit) & 1]
        x, y = sum(1 << k for k in aa), sum(1 << k for k in bb)
        projected = (combine(u, x) & combine(v, y)) ^ (combine(u, y) & combine(v, x))
        support = 1 << j
        while projected:
            p = projected.bit_length() - 1
            if p not in pivots:
                pivots[p] = projected, support
                break
            previous, columns = pivots[p]
            projected ^= previous
            support ^= columns
        else:
            zero.append(support)
        byte_rows = [row.to_bytes(stride, "little") for row in (0, y, x, x ^ y)]
        mat = b"".join(byte_rows[((x >> k) & 1) + 2*((y >> k) & 1)] for k in range(width))
        quadratics.append(int.from_bytes(mat, "little"))
        affines.append((a & b & mask) ^ ((a & mask) if b & const else 0)
                       ^ ((b & mask) if a & const else 0) ^ (a & b & const))
    for support in zero:
        if combine(quadratics, support):
            raise ValueError("A candidate relation failed the exact polarized-matrix check")
    repairs = [combine(affines, r) for r in zero]
    return dict(cell_count=len(entries), control_rank=width, quadratic_rank=len(pivots),
                affine_relations=len(zero), nonzero_repairs=sum(bool(r) for r in repairs),
                minimum_basis_support=min(r.bit_count() for r in zero),
                maximum_basis_support=max(r.bit_count() for r in zero),
                minimum_affine_repair_weight=min(r.bit_count() for r in repairs),
                maximum_affine_repair_weight=max(r.bit_count() for r in repairs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("forms", type=Path)
    parser.add_argument("binding", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    with np.load(args.binding, allow_pickle=False) as file:
        frames = {k: file[k] for k in ("centered_first", "centered_second")}
    result = json.dumps(rank_and_repairs(args.forms, frames), indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(result, encoding="utf-8", newline="\n")
    print(result, end="")
