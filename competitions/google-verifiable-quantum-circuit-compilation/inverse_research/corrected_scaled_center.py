"""Emit the first input-dependent root-bin correction at its exponent-selected phase position."""
from __future__ import annotations

import argparse
from decimal import Decimal
from itertools import combinations
from pathlib import Path

from centered_root import Arithmetic, compile_operations, native
from center_reciprocal import divider_step
from corrected_center import signed_pulse_step
from scaled_center_reciprocal import DIGITS, EXPONENT, REMAINDER, algebraic_normal_form, initialize_scaled_remainder, normalization


def exponent_flag(arithmetic, exponent, erase=False):
    gate = arithmetic.gate
    flag = 37
    # Only eleven exponent words are reachable. Find the shortest ordinary bit test for this word.
    indices = next(group for size in range(1, 5) for group in combinations(range(4), size)
                   if all(k == exponent or any((k ^ exponent) & (1 << j) for j in group) for k in range(11)))
    controls = [EXPONENT[j] for j in indices]
    for j in indices:
        if not (exponent & (1 << j)):
            gate("X", EXPONENT[j])
    if erase:
        record = arithmetic.erase(flag)
        if len(controls) == 4:
            a, b, c, d = controls
            gate("CCX", a, b, 35)
            arithmetic.instructions.append(f"CCZ q35 q{c} q{d} if b{record}")
            arithmetic.sign(arithmetic.erase(35), a, b)
        elif len(controls) == 3:
            arguments = " ".join(f"q{q}" for q in controls)
            arithmetic.instructions.append(f"CCZ {arguments} if b{record}")
        else:
            arithmetic.sign(record, *controls)
    else:
        retained = []
        product = controls[0]
        for j, control in enumerate(controls[1:-1]):
            target = 35 + j
            retained.append((product, control, target))
            gate("CCX", product, control, target)
            product = target
        gate("CCX", product, controls[-1], flag)
        for a, b, target in reversed(retained):
            arithmetic.sign(arithmetic.erase(target), a, b)
    for j in reversed(indices):
        if not (exponent & (1 << j)):
            gate("X", EXPONENT[j])


def unload_corrected_remainder(arithmetic, word):
    records = [arithmetic.erase(wire) for wire in word]
    rows = []
    for address in range(256):
        q, bit = 128 + address // 2, address % 2
        modulus = 2*q + 1
        row = []
        for k in range(16):
            if k <= 10:
                remainder = ((513 - 2*bit) * pow(2, DIGITS + k - 12, modulus)) % modulus
                row.append((remainder - q - 1) % 512)
            else:
                row.append(0)
        rows.append(algebraic_normal_form(row))
    coefficients = [algebraic_normal_form([row[k] for row in rows]) for k in range(11)]
    low = {0: None, 1: 31, 2: 32, 4: 33, 8: 34}
    retained = []
    gate = arithmetic.gate
    for target, mask in enumerate((3, 5, 6, 7, 9, 10), 22):
        bit = mask & -mask
        a, b = low[mask ^ bit], low[bit]
        gate("CCX", a, b, target)
        low[mask] = target
        retained.append((a, b, target))
    high = list(range(14, 22))
    workspace = [28, 29, 30, 35, 36, 37]

    def visit(mask, high_wire, first, depth):
        for k, low_wire in low.items():
            controls = [w for w in (high_wire, low_wire) if w is not None]
            for j, record in enumerate(records):
                if coefficients[k][mask] & (1 << j):
                    arithmetic.sign(record, *controls)
        for j in range(first, 8):
            next_wire, after = high[j], mask | (1 << j)
            if high_wire is None:
                visit(after, next_wire, j + 1, 0)
            elif depth < len(workspace):
                target = workspace[depth]
                gate("CCX", high_wire, next_wire, target)
                visit(after, target, j + 1, depth + 1)
                arithmetic.sign(arithmetic.erase(target), high_wire, next_wire)
            else:
                # The sole degree-eight term needs a seventh scratch wire. Temporarily
                # release one quadratic exponent monomial and use its two factors directly.
                if after != 255:
                    raise ValueError("Unexpected final high-address monomial")
                a, b, target = retained[0]
                arithmetic.sign(arithmetic.erase(target), a, b)
                gate("CCX", high_wire, next_wire, target)
                for k, low_wire in low.items():
                    for i, record in enumerate(records):
                        if coefficients[k][after] & (1 << i):
                            if k == 3:
                                arithmetic.instructions.append(f"CCZ q{target} q{a} q{b} if b{record}")
                            else:
                                arithmetic.sign(record, *([target] if low_wire is None else [target, low_wire]))
                arithmetic.sign(arithmetic.erase(target), high_wire, next_wire)
                gate("CCX", a, b, target)

    visit(0, None, 0, 0)
    for a, b, target in reversed(retained):
        arithmetic.sign(arithmetic.erase(target), a, b)


def compile_corrected_scaled_center():
    arithmetic = Arithmetic(4000, range(35, 38))
    gate = arithmetic.gate
    arithmetic.instructions.extend(normalization(False))
    arithmetic.instructions.extend(compile_operations(7, rounds=8))
    initialize_scaled_remainder(arithmetic)
    word = REMAINDER.copy()
    for j in range(1, DIGITS + 1):
        sign = word[-1]
        gate("X", sign)
        if j == 1:
            gate("Z", sign)
        else:
            angle = Decimal(2)**(1 - j)
            arithmetic.instructions.append(f"Z_POW q{sign} {angle:f}")
        gate("X", sign)
        if j <= 11:
            exponent_flag(arithmetic, 11 - j)
            arithmetic.carry_workspace = (35,)
            word = signed_pulse_step(arithmetic, word, 37, 14, 36)
            exponent_flag(arithmetic, 11 - j, erase=True)
            arithmetic.carry_workspace = range(35, 38)
        elif j < DIGITS:
            word = divider_step(arithmetic, word)
    unload_corrected_remainder(arithmetic, word)
    arithmetic.instructions.extend(compile_operations(7, reverse=True, rounds=8))
    arithmetic.instructions.extend(normalization(True))
    return arithmetic.instructions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    native(compile_corrected_scaled_center()).to_file(args.output, "kmb")
