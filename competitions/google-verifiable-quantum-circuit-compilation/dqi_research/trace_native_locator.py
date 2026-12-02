"""Pull the 900-qubit decoder's monic locator back through native gates using binary algebraic normal form."""

from __future__ import annotations

import argparse
import hashlib
import json
import mmap
from pathlib import Path

import numpy as np

from build_selector import PARENT_TEXT

CUT = 99_790_899


def end_of_line(tape, number):
    """Locate a native source line and determine its classical stack depth after that line."""
    position = 0
    line = 0
    depth = 0
    while line < number:
        end = tape.find(b"\n", min(position + 4 * 1024**2, len(tape) - 1)) + 1
        if end <= position:
            end = len(tape)
        block = tape[position:end]
        count = block.count(b"\n")
        if line + count > number:
            start = 0
            for _ in range(number - line):
                start = block.index(b"\n", start) + 1
            block = block[:start]
            end = position + start
            count = number - line
        depth += block.count(b"PUSH_CONDITION ") - block.count(b"POP_CONDITION")
        position = end
        line += count
        if end == len(tape) and line < number:
            raise ValueError("The KMX ends before the locator cut")
    return position, depth


def pack_words(words):
    return sum(int(word) << (12 * i) for i, word in enumerate(words))


class QuadraticValue:
    """A vector of Boolean quadratic polynomials represented by vector-valued ANF coefficients."""

    def __init__(self, wire_coefficients, offset):
        self.linear = [pack_words(row) for row in wire_coefficients]
        self.constant = pack_words(offset)
        self.neighbors = [{} for _ in self.linear]
        self.active_pairs = 0

    def add_pair(self, a, b, value):
        if not value:
            return
        previous = self.neighbors[a].get(b, 0)
        new = previous ^ value
        if new:
            self.neighbors[a][b] = self.neighbors[b][a] = new
            self.active_pairs += int(not previous)
        else:
            del self.neighbors[a][b], self.neighbors[b][a]
            self.active_pairs -= 1

    def toggle(self, target, controls, guarded):
        """Substitute target XOR product(controls); return a reason if a higher-degree term is needed."""
        adjacent = self.neighbors[target]
        value = self.linear[target]
        if not controls:
            if guarded and (value or adjacent):
                return "classically conditional translation"
            self.constant ^= value
            for other, coefficient in adjacent.items():
                self.linear[other] ^= coefficient
        elif len(controls) == 1:
            a, = controls
            value ^= adjacent.get(a, 0)
            if guarded and (value or len(adjacent) > int(a in adjacent)):
                return "classically conditional linear gate"
            self.linear[a] ^= value
            for other, coefficient in adjacent.items():
                if other != a:
                    self.add_pair(a, other, coefficient)
        else:
            a, b = controls
            value ^= adjacent.get(a, 0) ^ adjacent.get(b, 0)
            if len(adjacent) > int(a in adjacent) + int(b in adjacent):
                return "cubic"
            if guarded and value:
                return "classically conditional nonlinear gate"
            self.add_pair(a, b, value)
        return None

    def swap(self, a, b, guarded):
        left, right = self.neighbors[a], self.neighbors[b]
        if guarded:
            keys = (left.keys() | right.keys()) - {a, b}
            if self.linear[a] != self.linear[b] or any(left.get(k) != right.get(k) for k in keys):
                return "classically conditional permutation"
            return None
        self.linear[a], self.linear[b] = self.linear[b], self.linear[a]
        for k in (left.keys() | right.keys()) - {a, b}:
            difference = left.get(k, 0) ^ right.get(k, 0)
            self.add_pair(a, k, difference)
            self.add_pair(b, k, difference)
        return None

    def reset(self, target, guarded):
        if guarded and (self.linear[target] or self.neighbors[target]):
            return "classically conditional reset"
        self.linear[target] = 0
        for other, coefficient in list(self.neighbors[target].items()):
            self.add_pair(target, other, coefficient)
        return None

    def operation(self, op, ids, guarded):
        if op == b"SWAP":
            return self.swap(*ids, guarded)
        if op in (b"R", b"HMR"):
            return self.reset(ids[0], guarded)
        if op in (b"X", b"CX", b"CCX"):
            return self.toggle(ids[-1], ids[:-1], guarded)
        raise ValueError(f"Unexpected opcode {op!r}")


def save_polynomials(path, polys, width):
    def words(values):
        result = np.empty((len(values), width), dtype=np.uint16)
        for j, value in enumerate(values):
            result[j] = [(value >> (12 * k)) & 4095 for k in range(width)]
        return result
    quadratic = [(a, b, value) for a, row in enumerate(polys.neighbors) for b, value in row.items() if a < b]
    np.savez_compressed(path, constant=words([polys.constant])[0], linear=words(polys.linear),
                        pairs=np.asarray([(a, b) for a, b, _ in quadratic], dtype=np.uint16),
                        quadratic=words([value for _, _, value in quadratic]))


def reverse_locator(parent, binding, quadratic_map=None, evaluator=None):
    with np.load(binding, allow_pickle=False) as data:
        if evaluator:
            with np.load(evaluator, allow_pickle=False) as ev:
                linear = np.column_stack((data["host_wire_coefficients"], ev["host_wire_coefficients"]))
                offset = np.r_[data["host_zero_input_coefficients"][:35], ev["host_zero_input_coefficients"]]
        else:
            linear = data["physical_wire_coefficients"]
            offset = data["zero_input_coefficients"][:35]
    polys = QuadraticValue(linear, offset)
    first = None
    value_gates = 0
    first_count = None
    first_degree_line = None
    first_degree_sites = None
    corrected = 0
    maximum_active_pairs = 0
    with parent.open("rb") as source, mmap.mmap(source.fileno(), 0, access=mmap.ACCESS_READ) as tape:
        digest = hashlib.sha256(tape).hexdigest()
        if digest != PARENT_TEXT:
            raise ValueError(f"Unexpected native KMX hash {digest}")
        position, depth = end_of_line(tape, CUT)
        for line in range(CUT, 0, -1):
            start = tape.rfind(b"\n", 0, position - 1) + 1
            instruction = tape[start:position - 1]
            position = start
            if instruction.startswith(b"PUSH_CONDITION "):
                depth -= 1
                continue
            if instruction.startswith(b"POP_CONDITION"):
                depth += 1
                continue
            if instruction.startswith((b"APPEND_", b"REGISTER", b"BIT_", b"INFO_", b"NEG", b"Z ", b"CZ ", b"CCZ ")):
                continue
            parts = instruction.split()
            quantum = [int(arg[1:]) for arg in parts[1:] if arg.startswith(b"q")]
            reason = polys.operation(parts[0], quantum, depth != 0 or b"if" in parts)
            if reason:
                break
            value_gates += 1
            if not first and polys.active_pairs:
                first = instruction.decode()
                first_count = value_gates - 1
                first_degree_line = line
                first_degree_sites = polys.active_pairs
            maximum_active_pairs = max(maximum_active_pairs, polys.active_pairs)
            if polys.active_pairs:
                corrected += 1
        else:
            raise ValueError("The fixed native file unexpectedly pulled back to its inputs at degree two")
    if quadratic_map:
        save_polynomials(quadratic_map, polys, len(offset))
    return dict(native_kmx_sha256=digest, native_cut_after_line=CUT, affine_starts_after_line=first_degree_line,
                first_quadratic_instruction=first, affine_interval_length=CUT - first_degree_line,
                affine_interval_value_gates=first_count, first_active_pairs=first_degree_sites,
                quadratic_starts_after_line=line, first_obstructing_instruction=instruction.decode(),
                obstruction=reason, value_gates_traversed=value_gates, value_gates_with_nonzero_quadratic=corrected,
                maximum_active_pairs=maximum_active_pairs, active_pairs_at_obstruction=polys.active_pairs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent_kmx", type=Path)
    parser.add_argument("binding", type=Path)
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--evaluator", type=Path, help="Trace both D and V in organizer coordinates")
    parser.add_argument("--quadratic-map", type=Path, help="Export the exact locator ANF directly after the barrier")
    args = parser.parse_args()
    result = json.dumps(reverse_locator(args.parent_kmx, args.binding, args.quadratic_map, args.evaluator), indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(result, encoding="utf-8", newline="\n")
    print(result, end="")
