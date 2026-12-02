"""Recover the physical amplitude polynomial and the trace-dual phase mask of the 900-qubit DQI decoder."""

from __future__ import annotations

import argparse
from collections import deque
from functools import reduce
import hashlib
import json
import mmap
import operator
from pathlib import Path
import numpy as np

from build_selector import PARENT_TEXT
from native_field_action import apply_rows, bits, combine
from native_locator import NativeField, evaluate, interpolate
from native_physical_field import host_tables
from trace_native_locator import CUT, end_of_line


class OrganizerField(NativeField):
    def __init__(self):
        self.exponents, self.logs = host_tables()


def columns_to_rows(columns):
    return [sum(((int(column) >> i) & 1) << j for j, column in enumerate(columns)) for i in range(12)]


def compose(left, right):
    return [reduce(operator.xor, (int(right[j]) for j in bits(int(row))), 0) for row in left]


def inverse(matrix):
    rows = [int(row) | (1 << (12 + j)) for j, row in enumerate(matrix)]
    for j in range(12):
        pivot = next((i for i in range(j, 12) if (rows[i] >> j) & 1), None)
        if pivot is None:
            raise ValueError("Singular local evaluator frame")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        for i in range(12):
            if i != j and (rows[i] >> j) & 1:
                rows[i] ^= rows[j]
    return [row >> 12 for row in rows]


def local_frame(history, first):
    gates = list(history)[-(55 if first else 44):]
    tail = gates[33::2] if first else gates[33:]
    base = tail[0][2]
    wires = [base] + [a for _, a, _, _ in tail]
    if len(set(wires)) != 12 or any(t != base for _, _, t, _ in gates[33:]):
        raise ValueError("Invalid evaluator parity assembly")
    swap_sources = []
    for j in range(11):
        swap = gates[3 * j:3 * j + 3]
        source = swap[0][2]
        swap_sources.append(source)
        if [(a, t) for _, a, t, _ in swap] != [(base, source), (source, base), (base, source)]:
            raise ValueError("Invalid controlled swap in the evaluator frame")
        if len({guard for _, _, _, guard in swap}) != 1:
            raise ValueError("Native swap has inconsistent classical controls")
    if set(swap_sources) != set(wires[1:]):
        raise ValueError("The controlled swaps must use every nonbase evaluator wire exactly once")
    if first and any(gates[33 + 2*j][1:3] != gates[34 + 2*j][1:3] for j in range(11)):
        raise ValueError("Invalid doubled additions in the initial evaluator frame")
    local = {wire: j for j, wire in enumerate(wires)}
    return wires, [(line, local[a], local[t], guard) for line, a, t, guard in gates]


def extract_frames(parent, first_pairs):
    first_cell = int(first_pairs[0])
    last_cell = int(first_pairs[-1])
    state = [1 << i for i in range(900)]
    wanted = {int(line): i for i, line in enumerate(first_pairs)}
    history = deque(maxlen=55)
    forms, programs, guard_ids = [], [], []
    depth = 0
    outer_guard = None
    with parent.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as tape:
        if hashlib.sha256(tape).hexdigest() != PARENT_TEXT:
            raise ValueError("Expected the canonical public 900-qubit KMX file")
        start, depth = end_of_line(tape, CUT)
        tape.seek(start)
        for line in range(CUT + 1, last_cell + 1):
            parts = tape.readline().split()
            gate = parts[0]
            if line in wanted:
                wires, frame = local_frame(history, line == first_cell)
                if depth != 1 or outer_guard is None:
                    raise ValueError("A cell must be entered by its classical phase guard")
                forms.append([state[q] for q in wires])
                programs.append(frame)
                guard_ids.append(outer_guard)
            if gate == b"PUSH_CONDITION":
                depth += 1
                if depth == 1:
                    outer_guard = int(parts[-1][1:])
                continue
            if gate == b"POP_CONDITION":
                depth -= 1
                if depth == 0:
                    outer_guard = None
                continue
            if gate not in (b"CX", b"X", b"SWAP", b"HMR", b"R", b"CCX"):
                continue
            ids = [int(arg[1:]) for arg in parts[1:] if arg.startswith(b"q")]
            if gate == b"CX" and b"if" in parts:
                history.append((line, *ids, int(parts[-1][1:])))
                continue
            if gate == b"SWAP" and b"if" in parts:
                a, t = ids
                guard = int(parts[-1][1:])
                # The last cell serializes its controlled swaps directly. Expand
                # each into three CNOTs with the same native line and enable bit.
                history.extend([(line, a, t, guard), (line, t, a, guard), (line, a, t, guard)])
                continue
            # The first root dresses its local word with fixed homogeneous CNOTs;
            # the remaining conditional cell bodies only test and restore the word.
            if depth and not (first_cell - 178 < line < first_cell + 208 and gate == b"CX"):
                continue
            if gate == b"CX":
                state[ids[1]] ^= state[ids[0]]
            elif gate == b"SWAP":
                a, b = ids
                state[a], state[b] = state[b], state[a]
            elif gate == b"X":
                state[ids[0]] ^= 1 << 900
            elif gate in (b"R", b"HMR"):
                state[ids[0]] = 0
            else:
                raise ValueError(f"Unexpected unconditional {gate!r} at line {line}")
    return forms, programs, guard_ids


def systematic_blocks(forms):
    mask = (1 << 900) - 1
    basis = {}
    for j, value in enumerate(value for word in forms[:35] for value in word):
        row, axes = value & mask, 1 << j
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row, axes
                break
            reference, image = basis[pivot]
            row ^= reference
            axes ^= image
        else:
            raise ValueError("The first 35 evaluator blocks must span 420 dimensions")
    blocks = np.zeros((len(forms), 35, 12), dtype=np.uint16)
    for i, word in enumerate(forms):
        for j, value in enumerate(word):
            row, axes = value & mask, 0
            while row:
                old, image = basis[row.bit_length() - 1]
                row ^= old
                axes ^= image
            blocks[i, :, j] = [(axes >> (12 * k)) & 4095 for k in range(35)]
    return blocks


def lagrange(field, points):
    result = np.ones((len(points), 35), dtype=np.uint16)
    for j, here in enumerate(points[:35]):
        for k, other in enumerate(points[:35]):
            if j != k:
                result[:, j] = field.mul(result[:, j], field.div(points ^ other, here ^ other))
    return result


def calibrate(field, points, blocks):
    def multiplication(factor):
        return columns_to_rows(field.mul(1 << np.arange(12, dtype=np.uint16), factor))

    weights = lagrange(field, points)
    r, i, k = 35, 36, 1
    h = int(field.div(field.mul(weights[i, k], weights[r, 0]), field.mul(weights[i, 0], weights[r, k])))
    if len({int(field.power(h, 1 << j)) for j in range(12)}) != 12:
        raise ValueError("The pinned native cross-ratio does not generate the full field")
    action = compose(inverse(blocks[i, 0]), compose(blocks[i, k], compose(inverse(blocks[r, k]), blocks[r, 0])))
    physical, raw = [1], [1]
    for _ in range(11):
        physical.append(int(field.mul(h, physical[-1])))
        raw.append(apply_rows(action, raw[-1]))
    origin = compose(columns_to_rows(physical), inverse(columns_to_rows(raw)))
    if compose(origin, action) != compose(multiplication(h), origin):
        raise ValueError("The physical cross-ratio does not intertwine the native evaluator action")
    transforms = []
    for j in range(len(points)):
        if j < 35:
            factor = field.div(weights[r, 0], weights[r, j])
            local = compose(origin, compose(inverse(blocks[r, 0]), blocks[r, j]))
        else:
            factor = weights[j, 0]
            local = compose(origin, inverse(blocks[j, 0]))
        transforms.append(compose(multiplication(factor), local))
    return transforms, h


def normalized_values(forms, transforms):
    raw = b"".join(value.to_bytes(113, "little") for word in forms for value in word)
    raw = np.unpackbits(np.frombuffer(raw, dtype=np.uint8).reshape(len(forms), 12, 113), axis=2, bitorder="little")
    values = np.zeros((901, len(forms)), dtype=np.uint16)
    for j in range(12):
        column = np.asarray([apply_rows(matrix, 1 << j) for matrix in transforms], dtype=np.uint16)
        values ^= raw[:, j, :901].T.astype(np.uint16) * column
    return values


def trace_dual(field):
    """Convert a binary functional on the organizer power basis to its absolute-trace multiplier."""
    words = np.arange(4096, dtype=np.uint16)
    traces = np.zeros(4096, dtype=np.uint16)
    powered = words.copy()
    for _ in range(12):
        traces ^= powered
        powered = field.mul(powered, powered)
    if np.any(traces > 1):
        raise ValueError("Absolute trace left GF(2)")
    functionals = np.zeros_like(words)
    for k in range(12):
        functionals ^= traces[field.mul(words, 1 << k)] << k
    if len(np.unique(functionals)) != 4096:
        raise ValueError("The trace pairing must be nondegenerate")
    return np.argsort(functionals).astype(np.uint16)


def effective_mask(binding, site, gate_enables, cell_enabled=True):
    """Return the effective field mask of this CCZ leaf from the gate-time enable bits in execution order."""
    if not cell_enabled:
        return 0
    lengths = binding["frame_offsets"]
    start, stop = int(lengths[site]), int(lengths[site + 1])
    gates = binding["frame_wires"][start:stop]
    if len(gates) != len(gate_enables):
        raise ValueError("One enable bit per local source CX is required")
    raw = [1 << j for j in range(12)]
    for (control, target), enabled in zip(gates, gate_enables, strict=True):
        if enabled:
            raw[target] ^= raw[control]
    physical_functional = combine(binding["inverse_frames"][site].tolist(), raw[0])
    return int(binding["trace_dual"][physical_functional])


def reconstruct(parent, locator, output):
    field = OrganizerField()
    with np.load(locator, allow_pickle=False) as binding:
        points = field.exponents[binding["host_positions"]]
        first_pairs = binding["first_pair_lines"].copy()
        locator_wires = binding["host_wire_coefficients"].any(axis=1)
    forms, programs, cell_guards = extract_frames(parent, first_pairs)
    blocks = systematic_blocks(forms)
    transforms, h = calibrate(field, points, blocks)
    values = normalized_values(forms, transforms)
    coefficients = interpolate(field, points, values, 35)
    for j in range(0, len(values), 32):
        if not np.array_equal(evaluate(field, points, coefficients[j:j + 32]), values[j:j + 32]):
            raise ValueError("A native evaluator source direction is inconsistent with degree at most 34")
    evaluator_wires = coefficients[:900].any(axis=1)
    if evaluator_wires.sum() != 420 or np.any(locator_wires & evaluator_wires):
        raise ValueError("Unexpected overlap of the native locator and evaluator registers")
    program = [op for frame in programs for op in frame]
    np.savez_compressed(output, host_wire_coefficients=coefficients[:900], host_zero_input_coefficients=coefficients[900],
                        local_frames=np.asarray(transforms, np.uint16),
                        inverse_frames=np.asarray([inverse(x) for x in transforms], np.uint16),
                        trace_dual=trace_dual(field), frame_offsets=np.r_[0, np.cumsum([len(x) for x in programs])],
                        frame_lines=np.asarray([op[0] for op in program], np.uint32),
                        frame_wires=np.asarray([op[1:3] for op in program], np.uint8),
                        frame_guards=np.asarray([op[3] for op in program], np.uint32),
                        cell_guards=np.asarray(cell_guards, np.uint32))
    return dict(native_kmx_sha256=PARENT_TEXT, native_cut_after_line=CUT, physical_sites=len(forms),
                raw_field_word_width=12, cross_ratio=h, evaluator_degree_at_most=34,
                checked_source_directions=int(900 * len(forms)), checked_affine_constants=len(forms),
                evaluator_wire_count=int(evaluator_wires.sum()), locator_evaluator_overlap=0,
                local_cnot_equivalents=len(program), distinct_native_frame_instructions=len({op[0] for op in program}), first_frame_cnot_count=len(programs[0]),
                ordinary_frame_cnot_count=44)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent_kmx", type=Path)
    parser.add_argument("locator_binding", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    result = json.dumps(reconstruct(args.parent_kmx, args.locator_binding, args.output), indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(result, encoding="utf-8", newline="\n")
    print(result, end="")
