"""Emit the stride-eight center phase from a raw competition input, including its normalization exponent."""
from __future__ import annotations

import argparse
from decimal import Decimal
from pathlib import Path

from centered_root import Arithmetic, compile_operations, native
from center_reciprocal import divider_step


EXPONENT = [31, 32, 33, 34]
REMAINDER = list(range(22, 31))
DIGITS = 36


def algebraic_normal_form(values):
    coefficients = list(values)
    for bit in range((len(values) - 1).bit_length()):
        for mask in range(len(values)):
            if mask & (1 << bit):
                coefficients[mask] ^= coefficients[mask ^ (1 << bit)]
    return coefficients


def visit_products(arithmetic, variables, workspace, visit, maximum):
    """Visit each requested monomial once, using temporary ANDs and measured uncomputation."""
    def walk(mask, product, start, depth):
        visit(mask, product)
        for j in range(start, len(variables)):
            after = mask | (1 << j)
            if after > maximum:
                continue
            if product is None:
                walk(after, variables[j], j + 1, depth)
            else:
                temp = workspace[depth]
                arithmetic.gate("CCX", product, variables[j], temp)
                walk(after, temp, j + 1, depth + 1)
                arithmetic.sign(arithmetic.erase(temp), product, variables[j])
    walk(0, None, 0, 0)


def normalization(reverse):
    arithmetic = Arithmetic(7000, ())
    gate = arithmetic.gate
    swaps = []
    for bit in (3, 2, 1, 0):
        shift = 2 * (1 << bit)
        for i in range(21 - shift, -1, -1):
            swaps.append(f"CSWAP q{EXPONENT[bit]} q{i} q{i+shift}")
    if reverse:
        arithmetic.instructions.extend(reversed(swaps))
        records = [arithmetic.erase(q) for q in EXPONENT]
    prefixes = list(range(22, 31)) + [35]
    temp = 36
    for j in range(1, 11):
        a, b, flag = 22 - 2*j, 23 - 2*j, prefixes[j - 1]
        gate("X", a)
        gate("X", b)
        if j == 1:
            gate("CCX", a, b, flag)
        else:
            previous = prefixes[j - 2]
            gate("CCX", previous, a, temp)
            gate("CCX", temp, b, flag)
            arithmetic.sign(arithmetic.erase(temp), previous, a)
        gate("X", b)
        gate("X", a)
        for i, qubit in enumerate(EXPONENT):
            if (j ^ (j - 1)) & (1 << i):
                if reverse:
                    arithmetic.sign(records[i], flag)
                else:
                    gate("CX", flag, qubit)
    for j in range(10, 0, -1):
        a, b = 22 - 2*j, 23 - 2*j
        record = arithmetic.erase(prefixes[j - 1])
        gate("X", a)
        gate("X", b)
        if j == 1:
            arithmetic.sign(record, a, b)
        else:
            arithmetic.instructions.append(f"CCZ q{prefixes[j-2]} q{a} q{b} if b{record}")
        gate("X", b)
        gate("X", a)
    if not reverse:
        arithmetic.instructions.extend(swaps)
    return arithmetic.instructions


def initialize_scaled_remainder(arithmetic):
    gate = arithmetic.gate
    values = [1 << (k - 2) if 2 <= k <= 10 else 0 for k in range(16)]
    coefficients = algebraic_normal_form(values)

    def load(mask, source):
        for j, dest in enumerate(REMAINDER):
            if coefficients[mask] & (1 << j):
                if source is None:
                    gate("X", dest)
                else:
                    gate("CX", source, dest)

    visit_products(arithmetic, EXPONENT, [35, 36], load, 10)
    high, zero, product = 35, 36, 37
    for q in EXPONENT[1:]:
        gate("CX", q, high)
    gate("CCX", EXPONENT[1], EXPONENT[2], high)
    gate("CCX", EXPONENT[1], EXPONENT[3], high)
    gate("X", high)
    gate("X", EXPONENT[0])
    gate("CCX", high, EXPONENT[0], zero)
    gate("X", EXPONENT[0])
    gate("X", high)

    # For k>=2 add -q-1 to the one-hot power of two, propagating directly through the output word.
    for j in range(7):
        gate("X", 15+j)
        gate("CCX", REMAINDER[j], 15+j, REMAINDER[j+1])
        gate("X", 15+j)
    for j in range(7):
        gate("CX", high, REMAINDER[j])
        gate("CCX", high, 15+j, REMAINDER[j])
    gate("CX", high, REMAINDER[8])
    # For k=0 the signed word is (q>>1) XOR -(q mod 2). For k=1 it is zero.
    gate("CCX", zero, 15, product)
    for wire in REMAINDER:
        gate("CX", product, wire)
    arithmetic.sign(arithmetic.erase(product), zero, 15)
    for j in range(6):
        gate("CCX", zero, 16+j, REMAINDER[j])
    gate("CX", zero, REMAINDER[6])
    arithmetic.instructions.append(f"Z_POW q{zero} 0.5")
    gate("CZ", zero, 15)
    gate("Z", EXPONENT[0])
    gate("CZ", high, EXPONENT[0])
    gate("X", high)
    gate("X", EXPONENT[0])
    arithmetic.sign(arithmetic.erase(zero), high, EXPONENT[0])
    gate("X", EXPONENT[0])
    gate("X", high)
    record = arithmetic.erase(high)
    for qubit in EXPONENT[1:]:
        arithmetic.sign(record, qubit)
    arithmetic.sign(record, EXPONENT[1], EXPONENT[2])
    arithmetic.sign(record, EXPONENT[1], EXPONENT[3])


def unload_scaled_remainder(arithmetic, word):
    records = [arithmetic.erase(wire) for wire in word]
    rows = []
    for q in range(128, 256):
        modulus = 2*q + 1
        row = []
        for k in range(16):
            remainder = pow(2, DIGITS + k - 3, modulus) if k <= 10 else 0
            row.append((remainder - q - 1) % 512)
        rows.append(algebraic_normal_form(row))
    coefficients = [algebraic_normal_form([row[k] for row in rows]) for k in range(11)]
    exponents = {0: None, 1: EXPONENT[0], 2: EXPONENT[1], 4: EXPONENT[2], 8: EXPONENT[3]}
    retained = []
    for temp, mask in enumerate((3, 5, 6, 7, 9, 10), 22):
        bit = mask & -mask
        a, b = exponents[mask ^ bit], exponents[bit]
        arithmetic.gate("CCX", a, b, temp)
        exponents[mask] = temp
        retained.append((a, b, temp))

    def correct(root_mask, root_wire):
        for k, exponent_wire in exponents.items():
            controls = [q for q in (exponent_wire, root_wire) if q is not None]
            for j, record in enumerate(records):
                if coefficients[k][root_mask] & (1 << j):
                    arithmetic.sign(record, *controls)

    visit_products(arithmetic, list(range(15, 22)), [28, 29, 30, 35, 36, 37], correct, 127)
    for a, b, temp in reversed(retained):
        arithmetic.sign(arithmetic.erase(temp), a, b)


def compile_scaled_center():
    arithmetic = Arithmetic(4000, range(35, 38))
    arithmetic.instructions.extend(normalization(False))
    arithmetic.instructions.extend(compile_operations(6))
    initialize_scaled_remainder(arithmetic)
    word = REMAINDER.copy()
    for j in range(1, DIGITS + 1):
        sign = word[-1]
        arithmetic.gate("X", sign)
        if j == 1:
            arithmetic.gate("Z", sign)
        else:
            angle = Decimal(2)**(1 - j)
            arithmetic.instructions.append(f"Z_POW q{sign} {angle:f}")
        arithmetic.gate("X", sign)
        if j < DIGITS:
            word = divider_step(arithmetic, word)
    unload_scaled_remainder(arithmetic, word)
    arithmetic.instructions.extend(compile_operations(6, reverse=True))
    arithmetic.instructions.extend(normalization(True))
    return arithmetic.instructions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    native(compile_scaled_center()).to_file(args.output, "kmb")
