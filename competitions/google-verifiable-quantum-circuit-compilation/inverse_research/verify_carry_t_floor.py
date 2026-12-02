"""Certify the T-count lower bound for the pinned circuit's temporal carry repair."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import random
from fractions import Fraction

import kickmix
import numpy as np

from verify_integer_carry import SOURCE_SHA256


def insert_binary(basis, value):
    while value:
        key = value.bit_length()
        if key not in basis:
            basis[key] = value
            return
        value ^= basis[key]


def sample_inputs():
    generator = np.random.default_rng(883725)
    return np.unique(np.concatenate((
        np.arange(1, 1900),
        generator.integers(250, 65536, size=350),
        generator.integers(65536, 3133453, size=2300),
        np.random.default_rng(3603).integers(1, 3133453, size=5200),
    ))).astype(np.uint32)


def collect_observations(circuit, xs, start, end):
    """Trace the zero padded record. Each integer stores a wire's values across sampled inputs."""
    full = (1 << len(xs)) - 1
    register = [int(str(q)[1:]) for q in circuit.register_data["x"]]
    wires = [0] * circuit.num_qubits
    for bit, qubit in enumerate(register):
        wires[qubit] = int.from_bytes(np.packbits((xs >> bit) & 1, bitorder="little").tobytes(), "little")
    classical = [0] * circuit.num_bits
    stack = []
    active = 1
    columns = {}
    free_signs = {}
    odd_support = []
    measured = None
    previous = None
    for index, line in enumerate(str(circuit).splitlines()[:end + 1]):
        words = line.split()
        op, operands = words[0], words[1:]
        is_payment = start < index and operands[-2:] == ["if", "b2124"]
        if is_payment and op != "Z_POW":
            raise ValueError("The saved outcome also changes a non-diagonal operation")
        if start < index and not stack:
            if previous is None:
                columns[full] = 0
                insert_binary(free_signs, full)
                changed = range(len(wires))
            else:
                changed = [j for j, val in enumerate(wires) if val != previous[j]]
            for j in changed:
                val = wires[j]
                if val:
                    columns.setdefault(val, len(columns))
                insert_binary(free_signs, val)
                for other in wires:
                    insert_binary(free_signs, val & other)
            previous = wires.copy()
            if is_payment and int(4 * Fraction(operands[1])) % 2:
                odd_support.append(columns[wires[int(operands[0][1:])]])
        guard = 1
        if "if" in operands:
            guard = classical[int(operands[-1][1:])]
            operands = operands[:-2]
        if op == "PUSH_CONDITION":
            stack.append(active)
            active &= guard
            continue
        if op == "POP_CONDITION":
            active = stack.pop()
            continue
        if not (active and guard):
            continue
        qubits = [int(arg[1:]) for arg in operands if arg.startswith("q")]
        if op == "HMR":
            if index == start:
                measured = wires[qubits[0]]
            wires[qubits[0]] = 0
            classical[int(operands[1][1:])] = 0
        elif op == "BIT_INVERT":
            classical[int(operands[0][1:])] ^= 1
        elif op in ("BIT_STORE0", "BIT_STORE1"):
            classical[int(operands[0][1:])] = int(op[-1])
        elif op == "X":
            wires[qubits[0]] ^= full
        elif op == "CX":
            a, b = qubits
            wires[b] ^= wires[a]
        elif op == "CCX":
            a, b, c = qubits
            wires[c] ^= wires[a] & wires[b]
        elif op == "SWAP":
            a, b = qubits
            wires[a], wires[b] = wires[b], wires[a]
        elif op == "CSWAP":
            control, a, b = qubits
            toggle = wires[control] & (wires[a] ^ wires[b])
            wires[a] ^= toggle
            wires[b] ^= toggle
        elif op not in ("NEG", "Z", "CZ", "CCZ", "Z_POW", "APPEND_TO_REGISTER", "REGISTER"):
            raise ValueError(f"Unsupported instruction {op!r}")
    if measured is None or len(odd_support) != 7:
        raise ValueError("The carry and its seven odd phase payments were not observed")
    return list(columns), free_signs, measured, odd_support


def add_mod_eight(a, b):
    """Add bit planes that simultaneously encode phase multiples of pi/4 on every input."""
    a0, a1, a2 = a
    b0, b1, b2 = b
    low_carry = a0 & b0
    return a0 ^ b0, a1 ^ b1 ^ low_carry, a2 ^ b2 ^ (a1 & b1) ^ ((a1 ^ b1) & low_carry)


def phase_coset(columns, free_signs, measured):
    # One T costs a unit. Its double is a free S, so odd supports form a binary quotient.
    # A row holds the phase bit planes and which T columns occur with odd coefficient.
    high = {k: (value, 0) for k, value in free_signs.items()}
    middle, low, zero_cost_relations = {}, {}, {}

    def insert_even(s_bits, z_bits, odd):
        while s_bits:
            key = s_bits.bit_length()
            if key not in middle:
                middle[key] = s_bits, z_bits, odd
                return
            s, z, support = middle[key]
            z_bits ^= z ^ (s & s_bits)
            s_bits ^= s
            odd ^= support
        while z_bits:
            key = z_bits.bit_length()
            if key not in high:
                high[key] = z_bits, odd
                return
            z, support = high[key]
            z_bits ^= z
            odd ^= support
        insert_binary(zero_cost_relations, odd)

    for value in columns:
        insert_even(value, 0, 0)
    for j, value in enumerate(columns):
        planes, odd = (value, 0, 0), 1 << j
        while planes[0]:
            key = planes[0].bit_length()
            if key not in low:
                low[key] = planes, odd
                break
            other, support = low[key]
            planes = add_mod_eight(planes, other)
            odd ^= support
        if not planes[0]:
            insert_even(planes[1], planes[2], odd)

    target = 0
    while measured:
        value, support = high[measured.bit_length()]
        measured ^= value
        target ^= support
    pivots = sorted(zero_cost_relations.items(), reverse=True)

    def reduce_support(support):
        for key, row in pivots:
            if support & (1 << (key - 1)):
                support ^= row
        return support

    return [reduce_support(1 << j) for j in range(len(columns))], reduce_support(target), len(pivots)


def exclude_six(generators, target):
    # Any <=6-column solution partitions into two <=3-column subsets. A collision-free test on
    # a linear projection already proves absence in the full quotient, even if the projection has a kernel.
    random_bits = random.Random(454528)
    tags = [random_bits.getrandbits(64) for _ in generators]

    def project(value):
        image = 0
        while value:
            bit = value & -value
            image ^= tags[bit.bit_length() - 1]
            value ^= bit
        return image

    wanted = np.uint64(project(target))
    atoms = np.array([project(v) for v in generators], dtype=np.uint64)
    count = sum(math.comb(len(atoms), k) for k in range(4))
    hashes = np.empty(count, dtype=np.uint64)
    hashes[0] = 0
    cursor = 1
    for i, first in enumerate(atoms):
        hashes[cursor] = first
        cursor += 1
        for j in range(i + 1, len(atoms)):
            pair = first ^ atoms[j]
            hashes[cursor] = pair
            cursor += 1
            tail = atoms[j + 1:]
            hashes[cursor:cursor + len(tail)] = pair ^ tail
            cursor += len(tail)
    if cursor != count:
        raise RuntimeError("Incomplete phase-support enumeration")
    hashes.sort()
    for left in range(0, count, 200000):
        complements = hashes[left:left + 200000] ^ wanted
        where = np.searchsorted(hashes, complements)
        within = where < count
        if np.any(hashes[where[within]] == complements[within]):
            raise ValueError("The projection does not certify the six-T exclusion")
    return count


def prove(circuit_path):
    if hashlib.sha256(circuit_path.read_bytes()).hexdigest() != SOURCE_SHA256:
        raise ValueError("The certificate binds the pinned 36-qubit public circuit")
    circuit = kickmix.Circuit.from_file(circuit_path)
    start = str(circuit).splitlines().index("HMR q24 b2124")
    end = start + 2500
    xs = sample_inputs()
    columns, free_signs, measured, actual = collect_observations(circuit, xs, start, end)
    generators, target, kernel_dimension = phase_coset(columns, free_signs, measured)
    actual_syndrome = 0
    for j in actual:
        actual_syndrome ^= generators[j]
    if actual_syndrome != target:
        raise ValueError("The public seven T gates do not reproduce the projected target")
    return {
        "status": "PASS_SEVEN_T_MINIMUM_IN_TEMPORAL_DIAGONAL_GRAMMAR",
        "source_sha256": SOURCE_SHA256,
        "canonical_measurement_index": start,
        "last_canonical_insertion_index": end,
        "input_subset_size": len(xs),
        "input_subset_little_endian_uint32_sha256": hashlib.sha256(xs.astype("<u4").tobytes()).hexdigest(),
        "padded_history_used_for_lower_bound": "all zero (b2124 affects only phases)",
        "distinct_single_wire_and_constant_phase_columns": len(columns),
        "zero_cost_odd_support_dimension": kernel_dimension,
        "quotient_dimension": len(columns) - kernel_dimension,
        "public_seven_odd_column_indices": actual,
        "enumerated_subsets_of_size_at_most_three": exclude_six(generators, target),
        "pairs_with_required_projected_syndrome": 0,
        "minimum_odd_phase_payments": 7,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    receipt = json.dumps(prove(options.circuit), indent=2) + "\n"
    if options.output:
        options.output.write_text(receipt)
    else:
        print(receipt, end="")
