"""Inject an input-dependent numerator into the centered reciprocal's existing phase digits."""
from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from pathlib import Path

from centered_root import Arithmetic, compile_operations, native
from center_reciprocal import divider_step
from scaled_center_reciprocal import algebraic_normal_form, visit_products


def dividend_step(arithmetic, word, previous, current, temp, coherent=False):
    """Use consecutive binary numerator bits while doubling the signed division remainder."""
    gate = arithmetic.gate

    def add_with_dividend(addend, high, low):
        # The new carry is majority(1-low, current, 1-previous).
        # It equals (1-low) XOR ((1 XOR current XOR low) AND (previous XOR low)).
        def enter():
            gate("CX", low, current)
            gate("X", current)
            gate("CX", low, previous)

        def leave():
            gate("CX", low, previous)
            gate("X", current)
            gate("CX", low, current)

        gate("X", temp)
        gate("CX", low, temp)
        enter()
        gate("CCX", current, previous, temp)
        leave()
        arithmetic.add(addend, high, temp)
        if coherent:
            enter()
            gate("CCX", current, previous, temp)
            leave()
            gate("CX", low, temp)
            gate("X", temp)
        else:
            record = arithmetic.erase(temp)
            arithmetic.sign(record)
            arithmetic.sign(record, low)
            enter()
            arithmetic.sign(record, current, previous)
            leave()

    return divider_step(arithmetic, word, add_with_dividend, (current, previous))


def signed_pulse_step(arithmetic, word, enable, negative, temp):
    """Add enable*(1-2*negative) to the ordinary updated signed remainder."""
    gate = arithmetic.gate

    def add_with_pulse(addend, high, low):
        # The low result toggles when enabled. The ripple carry selects 1-negative
        # when enabled and 1-low otherwise.
        gate("X", temp)
        gate("CX", low, temp)
        gate("CX", low, negative)
        gate("CCX", enable, negative, temp)
        gate("CX", low, negative)
        arithmetic.add(addend, high, temp)
        record = arithmetic.erase(temp)
        arithmetic.sign(record)
        arithmetic.sign(record, low)
        gate("CX", low, negative)
        arithmetic.sign(record, enable, negative)
        gate("CX", low, negative)

    return divider_step(arithmetic, word, add_with_pulse, (enable,))


def unload_normalized_correction(arithmetic, word, digits):
    records = [arithmetic.erase(wire) for wire in word]
    values = []
    for address in range(256):
        q, bit = 128 + address // 2, address % 2
        remainder = ((513 - 2*bit) << (digits - 2)) % (2*q + 1)
        values.append((remainder - q - 1) % 512)
    coefficients = algebraic_normal_form(values)
    low_forms = {0: None, 1: 14, 2: 15, 4: 16}
    retained = []
    for temp, mask in enumerate((3, 5, 6, 7), 22):
        leaf = mask & -mask
        first, second = low_forms[mask ^ leaf], low_forms[leaf]
        arithmetic.gate("CCX", first, second, temp)
        low_forms[mask] = temp
        retained.append((first, second, temp))

    def apply_signs(mask, high):
        for low_mask, low in low_forms.items():
            signs = coefficients[(mask << 3) | low_mask]
            controls = [wire for wire in (low, high) if wire is not None]
            for j, record in enumerate(records):
                if signs & (1 << j):
                    arithmetic.sign(record, *controls)

    visit_products(arithmetic, list(range(17, 22)), list(range(26, 30)), apply_signs, 31)
    for a, b, temp in reversed(retained):
        arithmetic.sign(arithmetic.erase(temp), a, b)


def compile_corrected_center(carry_qubits=2, digits=26):
    if not 0 <= carry_qubits <= 7 or not 2 <= digits <= 80:
        raise ValueError("Expected up to seven carry qubits and two to 80 reciprocal digits")
    arithmetic = Arithmetic(3000, range(31, 31 + carry_qubits))
    arithmetic.instructions.extend(compile_operations(7, rounds=8))
    gate = arithmetic.gate
    bit, root = 14, list(range(15, 22))
    word = list(range(22, 31))
    high = word[1:]
    # The first quotient digit is always one. After it, w equals ~(3q+2b) modulo 512.
    gate("X", word[0])
    arithmetic.instructions.append(f"Z_POW q{word[0]} 0.0009765625")
    gate("X", word[0])
    gate("CX", root[0], word[0])
    for j, wire in enumerate(root[1:]):
        gate("CX", wire, high[j])
    gate("X", high[6])
    gate("X", high[7])
    arithmetic.add(root, high, bit)
    for wire in word:
        gate("X", wire)
    for j in range(2, digits + 1):
        sign = word[-1]
        gate("X", sign)
        with localcontext() as context:
            context.prec = 100
            angle = Decimal(2)**(-9 - j)
        arithmetic.instructions.append(f"Z_POW q{sign} {angle:f}")
        gate("X", sign)
        if j < digits:
            word = divider_step(arithmetic, word)
    unload_normalized_correction(arithmetic, word, digits)
    arithmetic.instructions.extend(compile_operations(7, reverse=True, rounds=8))
    return arithmetic.instructions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--carry-qubits", type=int, default=2, choices=range(8))
    parser.add_argument("--digits", type=int, default=26)
    args = parser.parse_args()
    native(compile_corrected_center(args.carry_qubits, args.digits)).to_file(args.output, "kmb")
