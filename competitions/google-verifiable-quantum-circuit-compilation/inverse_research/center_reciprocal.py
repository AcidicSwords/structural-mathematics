"""Compile the normalized phase at the center of each stride-eight integer-root interval."""
from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from pathlib import Path

from centered_root import Arithmetic, compile_operations, native


def divider_step(arithmetic, word, carry_adjustment=None, low_toggles=()):
    """Double a remainder modulo 2q+1, emitting the updated little-endian signed word layout."""
    gate = arithmetic.gate
    sign = word[-1]
    high = word[:-1]
    root = list(range(15, 22))
    low, upper = root[0], root[1:]
    # In the high eight locations, the additions are +(q>>1)+q0 or -(q>>1)-q0.
    # The old sign and q0 supply both the carry-in and the known high addend bit.
    gate("X", sign)
    for wire in upper:
        gate("CX", sign, wire)
    gate("CX", sign, high[-1])
    gate("X", sign)
    gate("CX", low, sign)
    gate("CX", sign, low)
    if carry_adjustment is None:
        gate("X", sign)
        arithmetic.add(upper + [low], high, sign)
        gate("X", sign)
    else:
        carry_adjustment(upper + [low], high, sign)
    gate("X", low)
    for wire in upper:
        gate("CX", low, wire)
    gate("X", low)
    gate("CX", sign, low)
    for condition in low_toggles:
        gate("CX", condition, sign)
    return [sign] + high


def unload_remainder(arithmetic, word, digits):
    records = [arithmetic.erase(q) for q in word]
    coefficients = []
    for k in range(128):
        q = 128 + k
        remainder = (256 << (digits - 1)) % (2*q + 1)
        coefficients.append((remainder - q - 1) % 512)
    # Each truth-table entry packs the nine output bits. Transform all nine into algebraic normal form.
    for bit in range(7):
        for mask in range(128):
            if mask & (1 << bit):
                coefficients[mask] ^= coefficients[mask ^ (1 << bit)]
    gate = arithmetic.gate
    low_forms = {0: None, 1: 15, 2: 16, 4: 17}
    retained = []
    for target, mask in enumerate((3, 5, 6, 7), 22):
        low_bit = mask & -mask
        a, b = low_forms[mask ^ low_bit], low_forms[low_bit]
        gate("CCX", a, b, target)
        low_forms[mask] = target
        retained.append((a, b, target))

    def visit(high_mask, high_wire, first_bit, depth):
        for low_mask, low_wire in low_forms.items():
            sign_bits = coefficients[(high_mask << 3) | low_mask]
            controls = [q for q in (high_wire, low_wire) if q is not None]
            for bit, record in enumerate(records):
                if sign_bits & (1 << bit):
                    arithmetic.sign(record, *controls)
        for bit in range(first_bit, 4):
            q = 18 + bit
            if high_wire is None:
                visit(1 << bit, q, bit + 1, depth)
            else:
                target = 26 + depth
                gate("CCX", high_wire, q, target)
                visit(high_mask | (1 << bit), target, bit + 1, depth + 1)
                arithmetic.sign(arithmetic.erase(target), high_wire, q)

    visit(0, None, 0, 0)
    for a, b, target in reversed(retained):
        arithmetic.sign(arithmetic.erase(target), a, b)


def compile_center(carry_qubits=2, digits=26):
    if not 0 <= carry_qubits <= 7 or not 1 <= digits <= 96:
        raise ValueError("Expected up to seven carry qubits and one to 96 reciprocal digits")
    arithmetic = Arithmetic(3000, range(31, 31 + carry_qubits))
    arithmetic.instructions.extend(compile_operations(6))
    word = list(range(22, 31))
    # Starting at r=256 gives w=255-q. Its high two bits are zero for every normalized root.
    for j in range(7):
        arithmetic.gate("X", word[j])
        arithmetic.gate("CX", 15 + j, word[j])
    with localcontext() as context:
        context.prec = 128
        for digit in range(1, digits + 1):
            sign = word[-1]
            arithmetic.gate("X", sign)
            angle = Decimal(2)**(-9 - digit)
            arithmetic.instructions.append(f"Z_POW q{sign} {angle:f}")
            arithmetic.gate("X", sign)
            if digit < digits:
                word = divider_step(arithmetic, word)
    unload_remainder(arithmetic, word, digits)
    arithmetic.instructions.extend(compile_operations(6, reverse=True))
    return arithmetic.instructions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--carry-qubits", type=int, default=2, choices=range(8))
    parser.add_argument("--digits", type=int, default=26)
    args = parser.parse_args()
    native(compile_center(args.carry_qubits, args.digits)).to_file(args.output, "kmb")
