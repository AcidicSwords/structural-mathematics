"""Certify an affine width obstruction on one physical transcript of the 900-qubit DQI."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np



PARENT_KMB = "3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f"
CUT = 83_134_287
SHOTS = 1536
N_INPUT = 840
N_QUBITS = 900


def declared_registers(source):
    """Read the named organizer registers in logical word and bit order."""
    buffers = {}
    registers = {}
    with source.open("rb") as tape:
        for line in tape:
            parts = line.split()
            if parts[0] == b"APPEND_TO_REGISTER":
                wire, register = parts[1:]
                buffers.setdefault(register, []).append((wire[:1], int(wire[1:])))
            elif parts[0] == b"REGISTER":
                register, name = parts[1:]
                registers[name.strip(b'"').decode("ascii")] = buffers.pop(register)
            else:
                break

    def flatten(prefix, count, kind):
        result = []
        for i in range(count):
            word = registers[f"{prefix}{i}"]
            if len(word) != 12 or any(wire_kind != kind for wire_kind, _ in word):
                raise ValueError(f"Invalid register {prefix}{i}")
            result.extend(wire_id for _, wire_id in word)
        if len(set(result)) != len(result):
            raise ValueError(f"Repeated physical wire in {prefix} registers")
        return result

    return flatten("S", 70, b"q"), flatten("E", 4095, b"b")


def fixed_mask_bits(mask_wires):
    """A single public deterministic mask for every physical syndrome and measurement history."""
    result = bytearray(1_000_000)
    state = 13_377_339
    word = (1 << 64) - 1
    for index in mask_wires:
        state = (state + 0x9E3779B97F4A7C15) & word
        value = ((state ^ (state >> 30)) * 0xBF58476D1CE4E5B9) & word
        value = ((value ^ (value >> 27)) * 0x94D049BB133111EB) & word
        result[index] = (value ^ (value >> 31)) & 1
    return result


def write_basis_projection(source, destination, cut=CUT):
    """Evaluate the classical transcript and emit its effective operations on basis values."""
    data_wires, mask_wires = declared_registers(source)
    classical = fixed_mask_bits(mask_wires)
    parent_guards = []
    enabled = True
    with source.open("rb") as tape, destination.open("wb") as out:
        for index, line in enumerate(tape, 1):
            if index > cut:
                break
            if line.startswith(b"PUSH_CONDITION "):
                parent_guards.append(enabled)
                guard = int(line.partition(b"if b")[2])
                enabled = enabled and bool(classical[guard])
            elif line.startswith(b"POP_CONDITION"):
                enabled = parent_guards.pop()
            elif enabled:
                instruction, guard, bit = line.partition(b" if b")
                if guard and not classical[int(bit)]:
                    continue
                if instruction.startswith(b"BIT_"):
                    name, wire = instruction.split()
                    target = int(wire[1:])
                    if name == b"BIT_INVERT":
                        classical[target] ^= 1
                    elif name == b"BIT_STORE0":
                        classical[target] = 0
                    elif name == b"BIT_STORE1":
                        classical[target] = 1
                    else:
                        raise ValueError(name)
                elif instruction.startswith(b"HMR "):
                    _, q, outcome = instruction.split()
                    classical[int(outcome[1:])] = 0
                    out.write(b"R " + q + b"\n")
                elif instruction.startswith((b"X ", b"CX ", b"CCX ", b"SWAP ", b"R ")):
                    out.write(instruction.rstrip() + b"\n")
                elif not instruction.startswith((b"APPEND_TO_REGISTER ", b"REGISTER ", b"INFO_TAG ",
                                                  b"Z ", b"CZ ", b"CCZ ", b"NEG")):
                    raise ValueError(f"Unexpected opcode at line {index}: {instruction[:70]!r}")
        if index < cut:
            raise ValueError("Input ends before the public witness")
    return data_wires


def physical_inputs():
    import kickmix as km
    from dqi.verify_submission_dqi import FieldTables, ProblemSpecDQI, sample_shots

    spec = ProblemSpecDQI.benchmark_instance()
    tables = FieldTables(km.GF2Field(12))
    random = np.random.default_rng(67_341_260)
    batches = [sample_shots(spec, tables, random, 256)[0] for _ in range(SHOTS // 256)]
    syndromes = np.concatenate(batches).astype(np.uint16, copy=False)
    bits = (syndromes[:, :, None] >> np.arange(12, dtype=np.uint16)) & 1
    return bits.reshape(SHOTS, N_INPUT).T.astype(bool)


def bit_rows(values):
    return [int.from_bytes(row.tobytes(), "little")
            for row in np.packbits(values, axis=1, bitorder="little")]


def echelon(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return basis


def lies_in_span(row, basis):
    while row:
        pivot = row.bit_length() - 1
        other = basis.get(pivot)
        if other is None:
            return False
        row ^= other
    return True


def count_affine_products(rows, basis):
    """One violated parity certifies exclusion. Check surviving products by exact elimination."""
    import random

    rng = random.Random(135701)
    free = sum(1 << j for j in range(SHOTS) if j not in basis)
    pivots = sorted(basis)
    checks = []
    for _ in range(64):
        probe = rng.getrandbits(SHOTS) & free
        for j in pivots:
            if (basis[j] & probe).bit_count() & 1:
                probe ^= 1 << j
        assert all(not ((row & probe).bit_count() & 1) for row in rows)
        checks.append(probe)
    matches = 0
    for i, a in enumerate(rows):
        for b in rows[:i]:
            product = a & b
            if any((product & check).bit_count() & 1 for check in checks):
                continue
            matches += lies_in_span(product, basis)
    return matches


def audit(path):
    import kickmix as km

    values = physical_inputs()
    with TemporaryDirectory() as temp:
        projection = Path(temp) / "prefix.kmx"
        input_ids = write_basis_projection(path, projection)
        circuit = km.Circuit.from_file(str(projection))
    wires = km.array([km.q(i) for i in range(N_QUBITS)])
    simulator = km.Simulator(batch_size=SHOTS, seed=12345)
    simulator.write_across_shots(km.array([km.q(i) for i in input_ids]), values)
    simulator.do(circuit)
    observed = simulator.read_across_shots(wires)
    rows = bit_rows(observed)
    bias = (1 << SHOTS) - 1
    basis = echelon([bias, *rows])
    rank = len(basis) - 1
    affine_pairs = count_affine_products(rows, basis)
    assert rank == 900 and affine_pairs == 0
    def digest(array):
        return hashlib.sha256(np.packbits(array, axis=1, bitorder="little").tobytes()).hexdigest()
    return {
        "parent_kmb_sha256": PARENT_KMB, "canonical_kmx_cut_inclusive": CUT,
        "physical_organizer_inputs": SHOTS, "fixed_input_mask_generator": "SplitMix64 low bits; seed 13377339",
        "fixed_hmr_transcript": "zero at every enabled HMR",
        "value_projection_operations": len(circuit), "qubits": circuit.num_qubits,
        "input_binding": "S0 through S69, each named register in its declared bit order",
        "raw_qubit_ids_equal_to_logical_indices": sum(i == q for i, q in enumerate(input_ids)),
        "input_sha256": digest(values), "quantum_values_sha256": digest(observed),
        "affine_rank": rank, "distinct_physical_control_pairs": len(rows) * (len(rows) - 1) // 2,
        "pair_products_in_affine_span": affine_pairs,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent_kmx", type=Path, help="canonical Kickmix text export of the pinned public KMB")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = json.dumps(audit(args.parent_kmx), indent=2) + "\n"
    if args.output:
        args.output.write_text(report, encoding="utf-8")
    print(report, end="")
