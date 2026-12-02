"""Materialize the measured five-to-four exponent encoding on the pinned inverse circuit."""
import argparse
import hashlib
from pathlib import Path

import kickmix

from compile_phase_repairs import binary_rank

WIRES = [28, 32, 33, 0, 1]
SOURCE_SHA = "a0e515a0c407ee16a6138b18d79d415cf47b1cad6fcf3e6a7b8816a94184bed7"
OUTPUT_SHA = "0cd9644f86b9d0491e353ae34e8cb9c36d553a163ee03cc6fffecc4db2847d8c"
# An entry (v,a,b) denotes the map z -> z XOR v*((a dot z) AND (b dot z)).
SHEARS = [(9, 6, 9), (19, 7, 17)]


def basis_changes(shear):
    direction, a, b = shear
    parity = lambda mask: (direction & mask).bit_count() % 2
    rows = [a, b, next(x for x in range(1, 32) if parity(x))]
    for vector in range(1, 32):
        if not parity(vector) and binary_rank(rows + [vector]) > len(rows):
            rows.append(vector)
    undo = []
    for i in range(5):
        j = next(j for j in range(i, 5) if rows[j] >> i & 1)
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            undo.append(f"SWAP q{WIRES[i]} q{WIRES[j]}")
        for j in range(5):
            if i != j and rows[j] >> i & 1:
                rows[j] ^= rows[i]
                undo.append(f"CX q{WIRES[i]} q{WIRES[j]}")
    return list(reversed(undo)), undo


def compile_circuit(source):
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError("the source digest differs from the pinned cleaned circuit")
    circuit = kickmix.Circuit.from_file(source)
    lines = str(circuit).splitlines()
    pre1, post1 = basis_changes(SHEARS[0])
    pre2, post2 = basis_changes(SHEARS[1])
    gate = f"CCX q{WIRES[0]} q{WIRES[1]} q{WIRES[2]}"
    first = pre1 + [gate] + post1
    second = pre2 + [gate] + post2
    fresh = f"b{circuit.num_bits}"

    encode = first.copy()
    direction = SHEARS[1][0]
    for j in range(1, 5):
        if direction >> j & 1:
            encode.append(f"CX q{WIRES[0]} q{WIRES[j]}")
    encode += [f"HMR q{WIRES[0]} {fresh}"] + pre2
    encode += [f"CZ q{WIRES[0]} q{WIRES[1]} if {fresh}"] + post2

    begin, end = 897, 1969
    if lines[begin - 1] != "HMR q31 b18":
        raise ValueError("normalization boundary moved")
    restricted = {f"q{q}" for q in WIRES}
    if any(restricted.intersection(line.split()) for line in lines[begin:end]):
        raise ValueError("the five logical wires are used inside the protected interval")
    decode = list(reversed(first + second))
    out = lines[:begin] + encode + lines[begin:end] + decode + lines[end:]
    return kickmix.Circuit("\n".join(out) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.source.resolve() == args.output.resolve():
        parser.error("choose a separate output file")
    compile_circuit(args.source).to_file(args.output, "kmb")
    digest = hashlib.sha256(args.output.read_bytes()).hexdigest()
    if digest != OUTPUT_SHA:
        raise ValueError(f"unexpected output digest {digest}")
    print(f"1072 instructions with clean q28; sha256={digest}")


if __name__ == "__main__":
    main()
