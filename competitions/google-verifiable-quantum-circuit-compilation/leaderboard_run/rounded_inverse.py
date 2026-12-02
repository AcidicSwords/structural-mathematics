"""Compile the two-bit normalized-mantissa experiment from the pinned 36-qubit inverse."""

import argparse
from decimal import Decimal, localcontext
import hashlib
import itertools
import json
from pathlib import Path

import kickmix


def compile_circuit(source, recipe):
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != recipe["source_sha256"]:
        raise ValueError(f"Unexpected inverse input {digest}")

    lines = str(kickmix.Circuit.from_file(source)).splitlines()
    start = next(i + 1 for i, line in enumerate(lines) if line.startswith("REGISTER "))
    body = lines[start:]
    for change in recipe["coarse_rewrites"]:
        index = change["line"] - 1 - start
        if body[index] != change["original"]:
            raise ValueError(f"Gate binding failed at input line {change['line']}")
        target = body[index].split()[-1]
        body[index] = "\n".join(f"CX q{wire} {target}" for wire in change["xor_inputs"])

    # The admitted unscaled inputs occupy [2^20, 3*2^20). On every smaller
    # input both saved bits are zero. Dyadic prefix units below are 2^10.
    slopes = []
    for lower, upper, value in recipe["slope_ranges"]:
        if lower != 1024 + len(slopes) or upper <= lower:
            raise ValueError("The dyadic slopes must be a partition in increasing order")
        slopes.extend([value] * (upper - lower))
    if len(slopes) != 2048:
        raise ValueError("The dyadic table must cover addresses 1024 through 3071")
    address = [21, *reversed(range(10, 20))]
    operations = []
    outcomes = itertools.count(4000)

    def gate(name, *qubits, outcome=None):
        instruction = name + "".join(f" q{q}" for q in qubits)
        if outcome is not None:
            instruction += f" if b{outcome}"
        operations.append(instruction)

    def erase(qubit):
        bit = next(outcomes)
        operations.append(f"HMR q{qubit} b{bit}")
        return bit

    def traverse(table, free, visit_leaf):
        def walk(lo, hi, depth, flag, pool):
            value = table[lo]
            if all(v == value for v in table[lo:hi]):
                visit_leaf(flag, value)
                return
            child = pool[0]
            bit = address[depth]
            gate("CCX", flag, bit, child)
            gate("CX", child, flag)
            mid = (lo + hi) // 2
            walk(lo, mid, depth + 1, flag, pool[1:])
            gate("CX", child, flag)
            walk(mid, hi, depth + 1, child, pool[1:])
            gate("CZ", flag, bit, outcome=erase(child))

        gate("X", free[0])
        walk(0, len(table), 0, free[0], free[1:])
        gate("X", free[0])

    gate("CX", 20, 21)
    for i in (0, 1):
        gate("CCX", 21, i, 36 + i)
    gate("CX", 20, 21)
    for i in (0, 1):
        gate("CX", 36 + i, i)

    bits = max(slopes).bit_length()
    for first in range(0, bits, 4):
        width = min(4, bits - first)
        output = list(range(22, 22 + width))
        free = list(range(22 + width, 36))
        table = [(v >> first) & ((1 << width) - 1) for v in slopes]

        def load(flag, value):
            for offset, wire in enumerate(output):
                if value & (1 << offset):
                    gate("CX", flag, wire)

        traverse(table, free, load)
        for offset, wire in enumerate(output):
            for i in (0, 1):
                gate("CCX", 36 + i, wire, free[0])
                # Z_POW takes half turns. Doubling converts the stored turn slope.
                exponent = recipe["slope_step_turns_power"] + first + offset + i + 1
                with localcontext() as context:
                    context.prec = 90
                    phase = -(Decimal(2) ** exponent)
                operations.append(f"Z_POW q{free[0]} {phase:f}")
                gate("CZ", 36 + i, wire, outcome=erase(free[0]))

        records = [erase(wire) for wire in output]

        def repair(flag, value):
            for offset, record in enumerate(records):
                if value & (1 << offset):
                    gate("Z", flag, outcome=record)

        traverse(table, free, repair)

    operations.extend(line for line in body if line)
    for i in (0, 1):
        gate("CX", 36 + i, i)
    gate("CX", 20, 21)
    for i in (0, 1):
        gate("CZ", 21, i, outcome=erase(36 + i))
    gate("CX", 20, 21)
    return kickmix.Circuit("\n".join(lines[:start] + operations) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.source.resolve() == args.output.resolve():
        parser.error("Choose a separate output path")
    recipe = json.loads((Path(__file__).parent / "evidence/rounded_inverse_recipe.json").read_text())
    circuit = compile_circuit(args.source, recipe)
    circuit.to_file(args.output, "kmb")
    digest = hashlib.sha256(args.output.read_bytes()).hexdigest()
    if digest != recipe["output_sha256"]:
        raise ValueError(f"Unexpected circuit digest {digest}")
    print(digest)


if __name__ == "__main__":
    main()
