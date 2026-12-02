"""Lower the complete integer-dividend reference using exact reachable values on all inputs."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import heapq
from pathlib import Path
import random

from centered_root import native
from integer_dividend import compile_integer_dividend


MAXIMUM = 3_133_452


def input_patterns(count, complete):
    if complete:
        mask = (1 << count) - 1
        inputs = []
        for j in range(22):
            half = 1 << j
            size = min(count, 2*half)
            pattern = ((1 << (size - half)) - 1) << half if size > half else 0
            while size < count:
                pattern |= pattern << size
                size *= 2
            inputs.append(pattern & mask)
        return inputs
    randomizer = random.Random(12937)
    xs = [randomizer.randint(1, MAXIMUM) for _ in range(count - 22)] + [1 << i for i in range(22)]
    return [sum(((value >> j) & 1) << index for index, value in enumerate(xs)) for j in range(22)]


class Lowering:
    """Keep exact truth tables and use sampled signatures only to reject impossible equalities."""
    def __init__(self):
        sample_size = 192
        self.domain = (1 << (MAXIMUM + 1)) - 2
        self.sample_domain = (1 << sample_size) - 1
        self.values = input_patterns(MAXIMUM + 1, True) + [0]*283
        self.signatures = input_patterns(sample_size, False) + [0]*283
        self.active = set(range(22))
        self.by_signature = defaultdict(set)
        for wire in self.active:
            self.by_signature[self.signatures[wire]].add(wire)
        self.physical = {j: j for j in range(22)}
        self.available = list(range(22, 305))
        self.instructions = []
        self.next_record = 50000
        self.reductions = Counter()
        self.measured_zero = {}

    def update(self, wire, value, signature):
        if wire in self.active:
            self.by_signature[self.signatures[wire]].discard(wire)
        self.values[wire], self.signatures[wire] = value, signature
        if value:
            self.active.add(wire)
            self.by_signature[signature].add(wire)
        else:
            self.active.discard(wire)

    def emit(self, operation, wires, suffix=""):
        for wire in wires:
            if wire not in self.physical:
                self.physical[wire] = heapq.heappop(self.available)
        self.instructions.append(operation + "".join(f" q{self.physical[w]}" for w in wires) + suffix)

    def release(self, wire):
        if wire >= 22 and wire in self.physical and not self.values[wire]:
            heapq.heappush(self.available, self.physical.pop(wire))

    def affine(self, value, signature, excluded):
        """Find an exact constant, wire, or two-wire parity from the current boundary."""
        for invert in (False, True):
            target = value ^ self.domain if invert else value
            fingerprint = signature ^ self.sample_domain if invert else signature
            if not target:
                return invert, ()
            for wire in self.by_signature.get(fingerprint, ()):
                if wire != excluded and self.values[wire] == target:
                    return invert, (wire,)
            for first in self.active:
                if first == excluded:
                    continue
                for second in self.by_signature.get(fingerprint ^ self.signatures[first], ()):
                    if second > first and second != excluded and self.values[first] ^ self.values[second] == target:
                        return invert, (first, second)
        return None

    def sign(self, opcode, wires, args):
        suffix = (" " + args[2] if opcode == "Z_POW" else "") + (" if " + args[-1] if "if" in args else "")
        if any(self.values[wire] == 0 for wire in wires):
            return
        if opcode == "Z_POW":
            self.emit(opcode, wires, suffix)
            return
        live = [wire for wire in wires if self.values[wire] != self.domain]
        product = self.domain
        for wire in live:
            product &= self.values[wire]
        if not product:
            return
        if len(live) > 1:
            for wire in live:
                if self.values[wire] == product:
                    live = [wire]
                    break
        self.emit(("NEG", "Z", "CZ", "CCZ")[len(live)], live, suffix)

    def toffoli(self, first, second, target, delta, signature):
        if not delta:
            self.reductions["zero_and"] += 1
            return
        representation = self.affine(delta, signature, target)
        if representation:
            invert, controls = representation
            if invert:
                self.emit("X", [target])
            for wire in controls:
                self.emit("CX", [wire, target])
            self.reductions["affine_and"] += 1
            return
        after = self.affine(self.values[target] ^ delta, self.signatures[target] ^ signature, target)
        if after and self.values[target]:
            # Before the gate the target equals its affine output XOR the AND of its controls.
            # Measure that value, repair each term, and restore the requested affine output.
            invert, controls = after
            record = self.next_record
            self.next_record += 1
            self.emit("HMR", [target], f" b{record}")
            condition = f" if b{record}"
            self.emit("CZ", [first, second], condition)
            if invert:
                self.emit("NEG", [], condition)
            for wire in controls:
                self.emit("Z", [wire], condition)
            if invert:
                self.emit("X", [target])
            for wire in controls:
                self.emit("CX", [wire, target])
            self.reductions["measured_and"] += 1
        else:
            self.emit("CCX", [first, second, target])

    def step(self, line):
        args = line.split()
        opcode = args[0]
        wires = [int(q[1:]) for q in args if q.startswith("q")]
        values, signatures = self.values, self.signatures
        if opcode == "HMR":
            target = wires[0]
            self.measured_zero[int(args[-1][1:])] = not values[target]
            if values[target]:
                self.emit(opcode, wires, " " + args[-1])
            self.update(target, 0, 0)
            self.release(target)
            return
        if "if" in args and self.measured_zero.get(int(args[-1][1:]), False):
            return
        if opcode in ("Z", "CZ", "CCZ", "NEG", "Z_POW"):
            self.sign(opcode, wires, args)
            return
        if "if" in args:
            raise ValueError("This lowering requires record-independent computational wire values")
        if opcode == "CSWAP":
            control, first, second = wires
            delta = values[control] & (values[first] ^ values[second])
            signature = signatures[control] & (signatures[first] ^ signatures[second])
            if not delta:
                self.reductions["zero_swap"] += 1
                return
            self.emit(opcode, wires)
            self.update(first, values[first] ^ delta, signatures[first] ^ signature)
            self.update(second, values[second] ^ delta, signatures[second] ^ signature)
            self.release(first)
            self.release(second)
            return
        target = wires[-1]
        if opcode == "X":
            delta, signature = self.domain, self.sample_domain
            self.emit(opcode, wires)
        elif opcode == "CX":
            control = wires[0]
            delta, signature = values[control], signatures[control]
            if not delta:
                return
            if delta == self.domain:
                self.emit("X", [target])
            else:
                self.emit(opcode, wires)
        elif opcode == "CCX":
            first, second, _ = wires
            delta = values[first] & values[second]
            signature = signatures[first] & signatures[second]
            self.toffoli(first, second, target, delta, signature)
        else:
            raise ValueError(f"Unsupported arithmetic instruction {line}")
        self.update(target, values[target] ^ delta, signatures[target] ^ signature)
        self.release(target)


def compact_records(instructions):
    """Reuse each classical bit after the last guard that observes its particular HMR."""
    current, last_use = {}, {}
    references = []
    serial = 0
    for index, line in enumerate(instructions):
        token = line.split()[-1]
        record = None
        if token.startswith("b"):
            source = int(token[1:])
            if line.startswith("HMR "):
                serial += 1
                current[source] = serial
            record = current[source]
            last_use[record] = index
        references.append(record)
    available, assigned = [], {}
    count = 0
    result = []
    for index, (line, record) in enumerate(zip(instructions, references)):
        if record is not None:
            if record not in assigned:
                if available:
                    assigned[record] = heapq.heappop(available)
                else:
                    assigned[record] = count
                    count += 1
            line = line[:line.rfind("b")] + f"b{assigned[record]}"
            if last_use[record] == index:
                heapq.heappush(available, assigned.pop(record))
        result.append(line)
    return result


def compile_reduced_dividend():
    lowering = Lowering()
    for line in compile_integer_dividend():
        lowering.step(line)
    if lowering.active != set(range(22)):
        raise ValueError("Live scratch remains at the output")
    return compact_records(lowering.instructions), lowering.reductions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    instructions, _ = compile_reduced_dividend()
    native(instructions).to_file(args.output, "kmb")
