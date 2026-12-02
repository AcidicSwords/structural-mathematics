"""Certify dependencies among the first ANDs of the 900-qubit Chien root cells."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path
import random

import numpy as np


SOURCE = "5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2"
FIRST_LINE, FIRST_BYTE = 99_791_788, 2_359_042_363
ONE = 1 << 900


def wire_ids(parts):
    return [int(word[1:]) for word in parts[1:] if word.startswith(b"q")]


def apply_cx(state, control, target, conditional):
    left, right = state[control], state[target]
    if left != 0:
        state[target] = None if conditional or left is None or right is None else left ^ right


def cell_product(state, body):
    """Evaluate this cell when enabled and conservatively summarize both possible exits."""
    dressed = body[0][0] == b"CX"
    frame = body[:165] if dressed else []
    if dressed:
        if frame != body[-165:][::-1] or any(op[0] != b"CX" for op in frame):
            raise ValueError("The initial root cell lost its reversible affine frame")
        body = body[165:-165]
    local = state.copy()
    for op in frame:
        apply_cx(local, *wire_ids(op), b"if" in op)
    targets, measured, frame_controls, measurements = set(), set(), set(), set()
    for op in frame:
        frame_controls.update(x for x in op[1:] if x.startswith(b"b"))
    flips = Counter()
    pair = None
    for op in body:
        gate = op[0]
        wires = wire_ids(op)
        if gate == b"X":
            assert b"if" not in op
            flips[wires[0]] ^= 1
        elif gate == b"CCX":
            assert b"if" not in op
            a, b, t = wires
            assert t not in targets and t not in flips
            targets.add(t)
            if pair is None:
                assert local[a] is not None and local[b] is not None
                pair = (local[a] ^ (ONE * flips[a]), local[b] ^ (ONE * flips[b]))
        elif gate == b"HMR":
            assert b"if" not in op
            measured.add(wires[0])
            measurements.add(op[-1])
        elif gate == b"R":
            assert wires[0] in targets
        else:
            assert gate in (b"CZ", b"CCZ")
    assert pair is not None and not any(flips.values())
    assert measured == targets and len(targets) == 10 and targets.isdisjoint(flips)
    assert frame_controls.isdisjoint(measurements)
    assert all(targets.isdisjoint(wire_ids(op)) for op in frame)
    for t in targets:
        # Enabled clears the temporary output. Disabled leaves the entry value.
        if state[t] != 0:
            state[t] = None
    return pair


def native_products(kmx, binding):
    with kmx.open("rb") as source:
        if hashlib.file_digest(source, "sha256").hexdigest() != SOURCE:
            raise ValueError("Expected the public 900-qubit canonical KMX export")
        with np.load(binding, allow_pickle=False) as data:
            paid = [int(i) for i in data["first_pair_lines"]]
        assert len(set(paid)) == len(paid) == 4026 and paid == sorted(paid)
        windows = {n - (178 if i == 0 else 3): n for i, n in enumerate(paid)}
        assert min(windows) == FIRST_LINE
        source.seek(FIRST_BYTE)
        stream = enumerate(itertools.islice(source, paid[-1] + 83 - FIRST_LINE), FIRST_LINE)
        state = [1 << i for i in range(900)]
        pairs, depth = [], 0
        for line_no, line in stream:
            op = line.split()
            gate = op[0]
            if line_no in windows:
                assert depth == 0 and op[:2] == [b"PUSH_CONDITION", b"if"]
                body = []
                for j, part in stream:
                    op = part.split()
                    if op[0] == b"POP_CONDITION":
                        break
                    body.append(op)
                assert len(body) == (385 if line_no == FIRST_LINE else 84)
                first = next(i for i, op in enumerate(body, line_no + 1) if op[0] == b"CCX")
                assert first == windows[line_no]
                pairs.append(cell_product(state, body))
                continue
            if gate == b"PUSH_CONDITION":
                depth += 1
            elif gate == b"POP_CONDITION":
                depth -= 1
                assert depth >= 0
            elif gate in (b"CX", b"SWAP", b"X", b"HMR", b"R"):
                wires = wire_ids(op)
                conditional = depth != 0 or b"if" in op
                if gate == b"CX":
                    apply_cx(state, *wires, conditional)
                elif gate == b"SWAP":
                    a, b = wires
                    if conditional and state[a] != state[b]:
                        state[a], state[b] = None, None
                    else:
                        state[a], state[b] = state[b], state[a]
                elif gate == b"X":
                    a = wires[0]
                    state[a] = None if conditional or state[a] is None else state[a] ^ ONE
                else:
                    a = wires[0]
                    state[a] = None if conditional and state[a] != 0 else 0
            else:
                assert gate in (b"BIT_INVERT", b"BIT_STORE0", b"BIT_STORE1", b"CZ", b"Z", b"NEG")
        assert len(pairs) == len(paid) and depth == 0
    return pairs


def eliminate(value, support, pivots):
    while value:
        lead = value.bit_length() - 1
        if lead not in pivots:
            pivots[lead] = (value, support)
            return None
        row, dep = pivots[lead]
        value ^= row
        support ^= dep
    return support


def set_bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def analyze(pairs):
    mask = ONE - 1
    linear = {}
    for pair in pairs:
        for value in pair:
            eliminate(value & mask, 0, linear)
    axes = sorted(linear)
    width = len(axes)
    rng = random.Random(192231)
    # A linear image with observed rank r certifies a lower bound r on the exact rank.
    us, vs = [[rng.getrandbits(4160) for _ in axes] for _ in range(2)]
    pivots, dependencies, exact = {}, [], []
    for k, (a, b) in enumerate(pairs):
        aa = [i for i, physical in enumerate(axes) if a >> physical & 1]
        bb = [i for i, physical in enumerate(axes) if b >> physical & 1]
        av, bv = sum(1 << i for i in aa), sum(1 << i for i in bb)
        au = bu = at = bt = 0
        for i in aa:
            au ^= us[i]
            at ^= vs[i]
        for i in bb:
            bu ^= us[i]
            bt ^= vs[i]
        relation = eliminate((au & bt) ^ (bu & at), 1 << k, pivots)
        if relation is not None:
            dependencies.append(relation)
        # The pivot coordinates restrict injectively to the entire control span.
        # Consequently this compressed polar matrix detects every quadratic term.
        stride = (width + 7) // 8
        words = [x.to_bytes(stride, "little") for x in (0, bv, av, av ^ bv)]
        polar = int.from_bytes(b"".join(words[(av >> i & 1) + 2 * (bv >> i & 1)] for i in range(width)), "little")
        affine = (a & b & mask) ^ ((a & mask) if b & ONE else 0) ^ ((b & mask) if a & ONE else 0) ^ (a & b & ONE)
        exact.append((polar, affine))
    for dep in dependencies:
        polar = affine = 0
        for i in set_bits(dep):
            xy, linear = exact[i]
            polar ^= xy
            affine ^= linear
        if polar or affine:
            raise ArithmeticError("A sketched dependency failed the full Boolean coefficient check")
    assert len(pivots) + len(dependencies) == len(pairs)
    assert all(exact[i][0] != 0 for i in range(len(pairs)))
    return dict(cells=len(pairs), first_control_space_rank=width, quadratic_rank=len(pivots),
                exact_boolean_relations=len(dependencies), nonzero_affine_repairs=0,
                min_basis_support=min(x.bit_count() for x in dependencies),
                max_basis_support=max(x.bit_count() for x in dependencies),
                supports_sha256=hashlib.sha256(b"".join(x.to_bytes((len(pairs)+7)//8, "little") for x in dependencies)).hexdigest()), dependencies


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kmx", type=Path)
    parser.add_argument("binding", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--supports", type=Path, help="Optional binary parity supports in native scan order, hexadecimal")
    args = parser.parse_args()
    pairs = native_products(args.kmx, args.binding)
    result, dependencies = analyze(pairs)
    result.update(kmx_sha256=SOURCE, cut_before_kmx_line=FIRST_LINE, guards="all assignments",
                  predicate="first quantum AND of each cell when its execution guard is enabled")
    output = json.dumps(result, indent=2) + "\n"
    args.receipt.write_text(output, encoding="utf-8", newline="\n")
    if args.supports:
        args.supports.write_text(json.dumps([hex(x) for x in dependencies]) + "\n", encoding="utf-8", newline="\n")
    print(output, end="")
