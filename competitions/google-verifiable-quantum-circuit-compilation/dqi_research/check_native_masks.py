"""Replay the native root-scan phase wires and compare every leaf with its bound field character."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import numpy as np

from build_selector import PARENT_TEXT
from check_native_evaluator import circuit_coefficients
from check_native_physical_roots import CUT, SHOTS, physical_data
from check_native_width import declared_registers, fixed_mask_bits
from native_evaluator import OrganizerField, effective_mask
from native_locator import evaluate


def measured_events(parent, locator, evaluator):
    quantum_inputs, mask_wires = declared_registers(parent)
    inputs, _ = physical_data()
    q = [0] * 900
    for wire, packed in zip(quantum_inputs, np.packbits(inputs, axis=1, bitorder="little")):
        q[wire] = int.from_bytes(packed.tobytes(), "little")
    classical = fixed_mask_bits(mask_wires)
    full = (1 << SHOTS) - 1
    event_lines, types = [], []
    offsets = evaluator["frame_offsets"]
    frames = evaluator["frame_lines"]
    for site, first in enumerate(locator["first_pair_lines"]):
        lines = frames[offsets[site]:offsets[site+1]].tolist()
        event_lines.extend(lines + [int(first) + (31 if site else 10)])
        types.extend([False] * len(lines) + [True])
    event_index = 0
    next_event = event_lines[0]
    events = bytearray()
    guard_stack = []
    enabled = True
    cut = None
    with parent.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != PARENT_TEXT:
            raise ValueError("Unexpected native KMX hash")
        stream.seek(0)
        for line, source in enumerate(stream, 1):
            if line == CUT + 1:
                cut = b"".join(word.to_bytes(SHOTS // 8, "little") for word in q)
            if source.startswith(b"PUSH_CONDITION "):
                guard_stack.append(enabled)
                enabled = enabled and bool(classical[int(source.partition(b"if b")[2])])
                continue
            if source.startswith(b"POP_CONDITION"):
                enabled = guard_stack.pop()
                continue
            if not enabled and line != next_event:
                continue
            if source.startswith((b"APPEND_", b"REGISTER", b"INFO_", b"NEG", b"Z ", b"CZ ")):
                continue
            head, guarded, condition = source.partition(b" if b")
            on = enabled and (not guarded or bool(classical[int(condition)]))
            while line == next_event:
                if types[event_index]:
                    op, *wires = head.split()
                    if op != b"CCZ" or len(wires) != 3:
                        raise ValueError("Expected the native terminal CCZ")
                    a, b, c = (q[int(wire[1:])] for wire in wires)
                    events.append(int(on))
                    events.extend(c.to_bytes(SHOTS // 8, "little"))
                    events.extend((a & b & c if on else 0).to_bytes(SHOTS // 8, "little"))
                else:
                    if not guarded or not head.startswith((b"CX ", b"SWAP ")):
                        raise ValueError("Invalid masked CNOT frame")
                    events.append(int(on))
                event_index += 1
                if event_index == len(event_lines):
                    return bytes(events), cut
                next_event = event_lines[event_index]
            if not on or head.startswith(b"CCZ "):
                continue
            parts = head.split()
            op = parts[0]
            if op.startswith(b"BIT_"):
                target = int(parts[1][1:])
                if op == b"BIT_INVERT":
                    classical[target] ^= 1
                elif op in (b"BIT_STORE0", b"BIT_STORE1"):
                    classical[target] = int(op == b"BIT_STORE1")
                else:
                    raise ValueError(op)
                continue
            ids = [int(x[1:]) for x in parts[1:]]
            if op == b"CX":
                q[ids[1]] ^= q[ids[0]]
            elif op == b"CCX":
                q[ids[2]] ^= q[ids[0]] & q[ids[1]]
            elif op == b"SWAP":
                a, b = ids
                q[a], q[b] = q[b], q[a]
            elif op == b"X":
                q[ids[0]] ^= full
            elif op in (b"HMR", b"R"):
                q[ids[0]] = 0
                if op == b"HMR":
                    classical[ids[1]] = 0
            else:
                raise ValueError(f"Unexpected {op!r} at native line {line}")
    raise ValueError("Input ended before all phase leaves were reached")


def audit(locator, evaluator, events, cut):
    field = OrganizerField()
    values = np.unpackbits(np.frombuffer(cut, dtype=np.uint8).reshape(900, SHOTS // 8), axis=1, bitorder="little").T.astype(bool)
    v = circuit_coefficients(evaluator, values)
    d = circuit_coefficients(locator, values)
    position = 0
    active = live_sign_errors = emitted_sign_errors = negative = occupied = 0
    points = field.exponents[locator["host_positions"]]
    masks = []
    records = []
    for site, (start, stop) in enumerate(zip(evaluator["frame_offsets"][:-1], evaluator["frame_offsets"][1:])):
        n = int(stop - start)
        enables = events[position:position + n]
        position += n
        on = events[position]
        position += 1
        phase = np.unpackbits(np.frombuffer(events[position:position + 192], np.uint8), bitorder="little")
        position += 192
        leaf = np.unpackbits(np.frombuffer(events[position:position + 192], np.uint8), bitorder="little")
        position += 192
        masks.append(effective_mask(evaluator, site, enables, bool(on)))
        records.append((on, phase, leaf))
    if position != len(events):
        raise ValueError("Unconsumed native phase events")
    traces = np.zeros(4096, dtype=np.uint16)
    words = np.arange(4096, dtype=np.uint16)
    for j in range(12):
        traces ^= field.power(words, 1 << j)
    for start in range(0, len(points), 32):
        stop = min(len(points), start + 32)
        values = evaluate(field, points[start:stop], v)
        roots = evaluate(field, points[start:stop], d) == 0
        signs = traces[field.mul(values, np.asarray(masks[start:stop], np.uint16))]
        for j, (on, phase, leaf) in enumerate(records[start:stop]):
            if on:
                active += 1
                occupied += int(np.count_nonzero(roots[:, j]))
                live_sign_errors += int(np.count_nonzero(signs[:, j] != phase))
            expected = roots[:, j] & (signs[:, j] != 0)
            emitted_sign_errors += int(np.count_nonzero(expected != leaf))
            negative += int(np.count_nonzero(leaf))
    if live_sign_errors or emitted_sign_errors:
        raise ValueError("The trace-dual effective mask disagrees with the native phase")
    return dict(organizer_seed=67341260, shots=SHOTS, enabled_cells=active,
                phase_wire_comparisons=active * SHOTS, phase_wire_mismatches=live_sign_errors,
                native_leaf_comparisons=len(points) * SHOTS, native_leaf_mismatches=emitted_sign_errors,
                enabled_root_events=occupied, negative_native_leaf_events=negative,
                event_stream_sha256=hashlib.sha256(events).hexdigest(), cut_sha256=hashlib.sha256(cut).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("locator", "evaluator"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--parent-kmx", type=Path)
    parser.add_argument("--events", type=Path)
    parser.add_argument("--native-cut", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    with np.load(args.locator, allow_pickle=False) as a, np.load(args.evaluator, allow_pickle=False) as b:
        locator, evaluator = ({k: file[k] for k in file.files} for file in (a, b))
    if args.parent_kmx:
        events, cut = measured_events(args.parent_kmx, locator, evaluator)
    elif args.events and args.native_cut:
        events, cut = args.events.read_bytes(), args.native_cut.read_bytes()
    else:
        parser.error("provide the canonical parent KMX or the event stream and wire snapshot")
    result = json.dumps(audit(locator, evaluator, events, cut), indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(result, encoding="utf-8", newline="\n")
    print(result, end="")
