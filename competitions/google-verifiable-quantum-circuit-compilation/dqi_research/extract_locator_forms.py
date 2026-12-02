"""Extract the public 900-qubit comparator covectors used by native_locator.py directly from canonical KMX."""

import argparse
import hashlib
import json
import mmap
from pathlib import Path

from build_selector import PARENT_TEXT
from native_locator import FORMS_SHA256
from trace_native_locator import CUT, end_of_line

LAST_CCZ = 104_769_390


def cell_wires(tape, position):
    tape.seek(position)
    gates = []
    for line in range(CUT + 1, LAST_CCZ + 1):
        instruction = tape.readline()
        if instruction.startswith((b"CCX ", b"CCZ ")) and line >= 99_791_966:
            op, *args = instruction.split()
            gates.append((line, op, [int(arg[1:]) for arg in args if arg.startswith(b"q")]))
    if len(gates) != 4026 * 11:
        raise ValueError("Unexpected charged root-ladder count")
    result = {}
    for start in range(0, len(gates), 11):
        body = gates[start:start + 11]
        if [op for _, op, _ in body] != [b"CCX"]*10 + [b"CCZ"]:
            raise ValueError("Unexpected native root ladder")
        order = body[0][2][:2]
        for previous, current in zip(body, body[1:10]):
            controls = current[2][:2]
            controls.remove(previous[2][2])
            order.extend(controls)
        terminal = body[10][2].copy()
        terminal.remove(body[9][2][2])
        result[body[0][0]] = order + terminal
    return result


def extract(parent, output):
    with parent.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as tape:
        if hashlib.sha256(tape).hexdigest() != PARENT_TEXT:
            raise ValueError("Unexpected native KMX file")
        position, depth = end_of_line(tape, CUT)
        if depth:
            raise ValueError("Root-entry cut must be outside all native condition stacks")
        frames = cell_wires(tape, position)
        tape.seek(position)
        states = [[1 << j for j in range(900)] for _ in range(2)]
        outputs = [[], []]
        for line in range(CUT + 1, LAST_CCZ + 11):
            text = tape.readline()
            if line in frames:
                for state, group in zip(states, outputs):
                    group.append([state[q] for q in frames[line]])
            if not text.startswith((b"CX ", b"CCX ", b"SWAP ", b"HMR ", b"R ", b"X ")):
                continue
            parts = text.split()
            op = parts[0]
            ids = [int(part[1:]) for part in parts[1:] if part.startswith(b"q")]
            for mode, state in enumerate(states):
                if mode and b"if" in parts:
                    continue
                if op == b"CX":
                    state[ids[1]] ^= state[ids[0]]
                elif op == b"SWAP":
                    a, b = ids
                    state[a], state[b] = state[b], state[a]
                elif op in (b"HMR", b"R"):
                    state[ids[0]] = 0
                elif op == b"X":
                    state[ids[0]] ^= 1 << 900
                else:
                    state[ids[-1]] ^= 1 << 901
    left, right = outputs
    agreement = [sum(a[j] == b[j] for a, b in zip(left, right)) for j in range(13)]
    untainted = [sum(not (cell[j] >> 901) for cell in left) for j in range(13)]
    result = dict(start=CUT+1, cells=list(frames), forms=[[hex(v) for v in cell] for cell in left],
                  agreement=agreement, untainted=untainted)
    serialized = json.dumps(result).encode("ascii")
    if hashlib.sha256(serialized).hexdigest() != FORMS_SHA256:
        raise ValueError("The native comparator export changed")
    output.write_bytes(serialized)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent_kmx", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    extract(args.parent_kmx, args.output)
