"""Compile and replay the Q900 locator divisibility marker for X² + X + 3633."""

import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from native_evaluator import OrganizerField


def certify_clean(parent):
    """Propagate {0,1,unknown} for every syndrome, public mask, and HMR outcome."""
    from check_native_width import declared_registers

    unknown = 2
    initial, masks = declared_registers(parent)
    q, b = bytearray(900), bytearray(1_000_000)
    for i in initial:
        q[i] = unknown
    for i in masks:
        b[i] = unknown

    def conjunction(x, y):
        return 0 if x == 0 or y == 0 else max(x, y)

    def xor(x, y):
        return unknown if unknown in (x, y) else x ^ y

    def merge(old, new, guard):
        return new if guard == 1 or old == new else unknown

    stack, scope = [], 1
    cut = 93_045_000
    with parent.open("rb") as src:
        for line_no, raw in enumerate(src, 1):
            if line_no > cut:
                break
            if raw.startswith(b"POP_CONDITION"):
                scope = stack.pop()
                continue
            instruction, conditional, guard = raw.partition(b" if b")
            active = conjunction(scope, b[int(guard)]) if conditional else scope
            if instruction.startswith(b"PUSH_CONDITION"):
                stack.append(scope)
                scope = active
                continue
            if active == 0 or instruction.startswith(
                (b"APPEND_", b"REGISTER", b"INFO_", b"NEG", b"Z ", b"CZ ", b"CCZ ")
            ):
                continue
            op, *words = instruction.split()
            ids = [int(word[1:]) for word in words]
            if op in (b"BIT_STORE0", b"BIT_STORE1", b"BIT_INVERT"):
                (i,) = ids
                new = xor(b[i], 1) if op == b"BIT_INVERT" else int(op[-1:])
                b[i] = merge(b[i], new, active)
            elif op in (b"X", b"R", b"HMR"):
                i = ids[0]
                q[i] = merge(q[i], xor(q[i], 1) if op == b"X" else 0, active)
                if op == b"HMR":
                    b[ids[1]] = merge(b[ids[1]], unknown, active)
            elif op in (b"CX", b"CCX"):
                control = (
                    q[ids[0]] if op == b"CX" else conjunction(q[ids[0]], q[ids[1]])
                )
                target = ids[-1]
                q[target] = merge(q[target], xor(q[target], control), active)
            elif op == b"SWAP":
                i, j = ids
                q[i], q[j] = merge(q[i], q[j], active), merge(q[j], q[i], active)
            else:
                raise ValueError(f"Unsupported operation at line {line_no}: {op!r}")
    if line_no < cut or stack or scope != 1:
        raise ValueError("Expected an unconditional top-level native cut")
    return [i for i, state in enumerate(q) if state == 0]


def remainder(polynomials):
    field = OrganizerField()
    coefficients = polynomials.copy()
    for degree in range(coefficients.shape[1] - 1, 1, -1):
        high = coefficients[:, degree]
        coefficients[:, degree - 1] ^= high
        coefficients[:, degree - 2] ^= field.mul(high, 3633)
    return coefficients[:, :2]


def compile_probe(binding):
    elements = np.arange(4096, dtype=np.uint16)
    if np.any((OrganizerField().power(elements, 2) ^ elements ^ 3633) == 0):
        raise ValueError("The selected quadratic has a root in the physical site field")
    columns = binding["wire_coefficients"]
    offset = binding["offset"]
    contributions = np.concatenate(
        [columns[:, :35], np.zeros((900, 1), np.uint16)], axis=1
    )
    constant = np.append(offset[:35], np.uint16(1)).reshape(1, 36)
    projected = remainder(contributions)
    forms = ((projected[:, :, None] >> np.arange(12)) & 1).reshape(900, 24).T
    affine = ((remainder(constant)[:, :, None] >> np.arange(12)) & 1).ravel()
    # Changing coordinate target ^= source adds the target column to the source column
    # of every observable. Keep the first finished rows unit vectors.
    pivots = []
    gates = []
    for row in forms:
        pivot = next(int(i) for i in np.flatnonzero(row) if i not in pivots)
        for source in np.flatnonzero(row):
            if source != pivot:
                gates.append(f"CX q{source} q{pivot}")
                forms[:, source] ^= forms[:, pivot]
        pivots.append(pivot)
    if not np.array_equal(forms[:, pivots], np.eye(24)) or int(forms.sum()) != 24:
        raise ValueError(
            "Remainder forms did not reduce to 24 independent physical coordinates"
        )
    for wire, bit in zip(pivots, affine):
        if not bit:
            gates.append(f"X q{wire}")
    affine_gates = gates.copy()
    # These wires lie outside both bound polynomial banks. The component requires them clean.
    clean = [int(w) for w in np.flatnonzero(~columns.any(axis=1)) if w != 438][:23]
    if len(clean) != 23:
        raise ValueError("Insufficient clean workspace in the declared layout")
    source_wires = [(pivots[0], pivots[1])]
    source_wires.extend((clean[j - 1], pivots[j + 1]) for j in range(1, 23))
    for (a, b), target in zip(source_wires, clean):
        gates.append(f"CCX q{a} q{b} q{target}")
    gates.append(f"Z q{clean[-1]}")
    for bit, ((a, b), target) in enumerate(reversed(list(zip(source_wires, clean)))):
        gates.extend([f"HMR q{target} b{bit}", f"CZ q{a} q{b} if b{bit}"])
    gates.extend(reversed(affine_gates))
    return gates, clean


def replay(binding, early, directory):
    import kickmix as km

    if early.ndim != 2 or early.shape[1] != 900:
        raise ValueError("Expected shots by 900 physical Q900 wires")
    gates, clean = compile_probe(binding)
    if np.any(early[:, clean]):
        raise ValueError("A borrowed scratch wire is occupied on this panel")
    from check_native_evaluator import circuit_coefficients

    D = circuit_coefficients(
        dict(
            host_wire_coefficients=binding["wire_coefficients"],
            host_zero_input_coefficients=binding["offset"],
        ),
        early,
    )[:, :35]
    D = np.column_stack((D, np.ones(len(early), np.uint16)))
    wanted = (remainder(D) == 0).all(axis=1)
    text = directory / "native-padding.kmx"
    text.write_bytes(("\n".join(gates) + "\n").encode())
    circuit = km.Circuit.from_file(str(text))
    packed = directory / "native-padding.kmb"
    circuit.to_file(str(packed), format="kmb")
    circuit = km.Circuit.from_file(str(packed), format="kmb")
    qs = km.array([km.q(i) for i in range(900)])
    trials = []
    for seed in (839, 1241):
        sim = km.Simulator(len(early), seed=seed, counting_operations=True)
        sim.write_across_shots(qs, np.ascontiguousarray(early.T))
        sim.do(circuit)
        if not np.array_equal(sim.read_across_shots(qs).T, early):
            raise ValueError("Marker did not restore its entire physical input")
        if not np.array_equal(sim.read_phase_flipped_across_shots(), wanted):
            raise ValueError("Marker gave an incorrect root-divisibility phase")
        trials.append(dict(seed=seed, wrong_values=0, wrong_phases=0))
    return dict(
        native_layout_qubits=900,
        declared_qubits=circuit.num_qubits,
        borrowed_clean_qubits=clean,
        measurements=23,
        ccx=23,
        total_instructions=len(gates),
        native_sha256=hashlib.sha256(packed.read_bytes()).hexdigest(),
        shots=len(early),
        positive=int(wanted.sum()),
        trials=trials,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "early_bits",
        type=Path,
        help="900 packed little-endian rows, captured at the early cut",
    )
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    packed = np.fromfile(args.early_bits, dtype=np.uint8).reshape(900, -1)
    states = np.unpackbits(packed, axis=1, bitorder="little").T.astype(bool)
    with np.load(Path(__file__).with_name("native_numerator_binding.npz")) as binding:
        with TemporaryDirectory() as directory:
            result = replay(binding, states, Path(directory))
    with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
        print(json.dumps(result, indent=2), file=out)
