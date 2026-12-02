"""Fold temporary quantum ANDs in a pinned inverse-square-root phase oracle into direct CCZs."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path

import kickmix


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            lead = row.bit_length()
            if lead not in pivots:
                pivots[lead] = row
                break
            row ^= pivots[lead]
    return len(pivots)


def cubic_gates(forms):
    """Conjugate CCZ by a reversible parity computation on the three pivot wires."""
    support = indices(forms[0] | forms[1] | forms[2])
    for pivots in itertools.combinations(support, 3):
        matrix = [sum(((form >> wire) & 1) << j for j, wire in enumerate(pivots)) for form in forms]
        if binary_rank(matrix) == 3:
            break
    else:
        raise ValueError("the three linear forms must be independent")

    reverse = []
    for i in range(3):
        j = next(j for j in range(i, 3) if matrix[j] >> i & 1)
        if j != i:
            matrix[i], matrix[j] = matrix[j], matrix[i]
            reverse.append(f"SWAP q{pivots[i]} q{pivots[j]}")
        for j in range(3):
            if i != j and matrix[j] >> i & 1:
                matrix[j] ^= matrix[i]
                reverse.append(f"CX q{pivots[i]} q{pivots[j]}")

    frame = list(reversed(reverse))
    for i, form in enumerate(forms):
        for wire in indices(form):
            if wire not in pivots:
                frame.append(f"CX q{wire} q{pivots[i]}")
    gate = "CCZ " + " ".join(f"q{wire}" for wire in pivots)
    return frame + [gate] + list(reversed(frame))


def phase_gates(row):
    gates = [f"PUSH_CONDITION if b{row['guard_bit']}"]
    for monomial in row["quadratic_remainder"]:
        wires = list(indices(monomial))
        gates.append(("NEG", "Z", "CZ")[len(wires)] + "".join(f" q{wire}" for wire in wires))
    return gates + cubic_gates(row["cubic_forms"]) + ["POP_CONDITION"]


def compile_circuit(source, manifest):
    source_digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if source_digest != manifest["source_sha256"]:
        raise ValueError(f"unexpected input digest {source_digest}")
    lines = str(kickmix.Circuit.from_file(source)).splitlines()
    output = []
    previous = 0
    for row in manifest["regions"]:
        start, end = row["start"], row["end"]
        block = "\n".join(lines[start : end + 1]).encode()
        if previous > start or hashlib.sha256(block).hexdigest() != row["block_sha256"]:
            raise ValueError(f"source interval {start} through {end} failed its binding")
        output.extend(lines[previous:start])
        output.extend(phase_gates(row))
        previous = end + 1
    output.extend(lines[previous:])
    return kickmix.Circuit("\n".join(output) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--manifest", type=Path, default=Path(__file__).with_name("cubic_phase_factors.json"))
    args = parser.parse_args()
    if args.source.resolve() == args.output.resolve():
        parser.error("choose a separate output file")
    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    circuit = compile_circuit(args.source, manifest)
    circuit.to_file(args.output, "kmb")
    digest = hashlib.sha256(args.output.read_bytes()).hexdigest()
    if digest != manifest["output_sha256"]:
        raise ValueError(f"unexpected output digest {digest}")
    print(f"{len(manifest['regions'])} repair regions compiled; sha256={digest}")


if __name__ == "__main__":
    main()
