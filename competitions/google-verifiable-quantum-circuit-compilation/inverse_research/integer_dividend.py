"""Build a complete inverse-square-root circuit from a fixed-point correction to a root-bin center."""
from __future__ import annotations

import argparse
from decimal import Decimal
from pathlib import Path

from centered_root import Arithmetic, compile_operations, native
from center_reciprocal import divider_step
from corrected_center import dividend_step
from scaled_center_reciprocal import EXPONENT, algebraic_normal_form, normalization, visit_products


def wires(first, count):
    return list(range(first, first + count))


# The reference gives each word a distinct location so every intermediate can be audited.
# The exact lowering pass reuses physical wires when their Boolean lifetimes end.
RESIDUAL = wires(38, 15)
COEFFICIENT = wires(53, 19)
SQUARED_CENTER = wires(72, 15)
PRODUCT = wires(87, 34)
LINEAR = PRODUCT[13:33]
QUADRATIC_INPUT = wires(121, 11)
CUBIC_INPUT = wires(132, 6)
SQUARE = wires(138, 22)
TRIPLE_SQUARE = wires(160, 22)
CUBIC = wires(182, 6)
DIVIDEND = wires(188, 39)
PARTIAL_PRODUCT = wires(227, 20)
PADDING = wires(247, 38)
CARRIES = wires(285, 16)
ZERO = 301
INITIAL_DIGIT = 302
SECOND_ZERO_DIGIT = 303
DIVISION_CARRY = 304


class IntegerDividend:
    def __init__(self):
        self.arithmetic = Arithmetic(12000, CARRIES)
        self.gate = self.arithmetic.gate

    def add_word(self, source, target, *, subtract=False, signed=False, carry_in=ZERO):
        """Accumulate a possibly shorter word into the target modulo its width."""
        count = min(len(source), len(target))
        addend = list(source[:count])
        extension = PADDING[:len(target) - count]
        if signed:
            for wire in extension:
                self.gate("CX", addend[-1], wire)
        addend.extend(extension)
        if subtract:
            for wire in target:
                self.gate("X", wire)
        self.gate("CX", addend[-1], target[-1])
        self.arithmetic.add(addend[:-1], target, carry_in)
        if subtract:
            for wire in target:
                self.gate("X", wire)
        if signed:
            for wire in reversed(extension):
                self.gate("CX", source[count - 1], wire)

    def rounded_shift(self, source, target, shift, reverse=False):
        def copy_high_bits():
            for j, wire in enumerate(target):
                self.gate("CX", source[min(j + shift, len(source) - 1)], wire)

        if reverse:
            self.add_word([], target, subtract=True, carry_in=source[shift - 1])
            copy_high_bits()
        else:
            copy_high_bits()
            self.add_word([], target, carry_in=source[shift - 1])

    def multiply(self, first, second, target, *, subtract=False, signed_second=True):
        """Accumulate the signed product and release each temporary row before the next."""
        for j, first_wire in enumerate(first):
            row = target[j:]
            if not row:
                break
            products = PARTIAL_PRODUCT[:min(len(second), len(row))]
            for second_wire, temp in zip(second, products):
                if first_wire == second_wire:
                    self.gate("CX", first_wire, temp)
                else:
                    self.gate("CCX", first_wire, second_wire, temp)
            self.add_word(products, row, signed=signed_second, subtract=subtract ^ (j == len(first) - 1))
            for second_wire, temp in zip(second, products):
                if first_wire == second_wire:
                    self.gate("CX", first_wire, temp)
                else:
                    self.arithmetic.sign(self.arithmetic.erase(temp), first_wire, second_wire)

    def lookup(self, address, values, target):
        coefficients = algebraic_normal_form(values)

        def add_outputs(mask, monomial):
            for j, wire in enumerate(target):
                if coefficients[mask] & (1 << j):
                    if monomial is None:
                        self.gate("X", wire)
                    else:
                        self.gate("CX", monomial, wire)

        visit_products(self.arithmetic, address, CARRIES, add_outputs, len(values) - 1)

    def root_lookup(self):
        values = []
        for root in range(128, 256):
            modulus = 2*root + 1
            slope = ((1 << 35) + modulus**2 // 2) // modulus**2
            center = (16*modulus**2 + 1) % (1 << 15)
            values.append(slope | (center << 19))
        self.lookup(wires(15, 7), values, COEFFICIENT + SQUARED_CENTER)

    def cubic_lookup(self):
        values = []
        for address in range(64):
            signed = (address + 32) % 64 - 32
            values.append(((5*signed**3 + 512) >> 10) % 64)
        self.lookup(CUBIC_INPUT, values, CUBIC)

    def prepare(self):
        self.root_lookup()
        self.add_word(SQUARED_CENTER, RESIDUAL)
        self.gate("X", PRODUCT[12])
        self.multiply(RESIDUAL, COEFFICIENT, PRODUCT, signed_second=False)
        self.rounded_shift(LINEAR, QUADRATIC_INPUT, 9)
        self.rounded_shift(LINEAR, CUBIC_INPUT, 15)
        self.cubic_lookup()
        self.multiply(QUADRATIC_INPUT, QUADRATIC_INPUT, SQUARE)
        self.gate("X", TRIPLE_SQUARE[9])
        self.add_word(SQUARE, TRIPLE_SQUARE)
        self.add_word(SQUARE, TRIPLE_SQUARE[1:])
        self.gate("X", DIVIDEND[27])
        self.add_word(LINEAR, DIVIDEND[:28], signed=True)
        self.add_word(TRIPLE_SQUARE[10:], DIVIDEND[:28])
        self.add_word(CUBIC, DIVIDEND[:28], signed=True)

    def release(self):
        self.add_word(CUBIC, DIVIDEND[:28], subtract=True, signed=True)
        self.add_word(TRIPLE_SQUARE[10:], DIVIDEND[:28], subtract=True)
        self.add_word(LINEAR, DIVIDEND[:28], subtract=True, signed=True)
        self.gate("X", DIVIDEND[27])
        self.add_word(SQUARE, TRIPLE_SQUARE[1:], subtract=True)
        self.add_word(SQUARE, TRIPLE_SQUARE, subtract=True)
        self.gate("X", TRIPLE_SQUARE[9])
        self.multiply(QUADRATIC_INPUT, QUADRATIC_INPUT, SQUARE, subtract=True)
        self.cubic_lookup()
        self.rounded_shift(LINEAR, CUBIC_INPUT, 15, reverse=True)
        self.rounded_shift(LINEAR, QUADRATIC_INPUT, 9, reverse=True)
        self.multiply(RESIDUAL, COEFFICIENT, PRODUCT, subtract=True, signed_second=False)
        self.gate("X", PRODUCT[12])
        self.add_word(SQUARED_CENTER, RESIDUAL, subtract=True)
        self.root_lookup()

    @staticmethod
    def scale_dividend(dividend=DIVIDEND):
        operations = []
        for j, exponent in enumerate(EXPONENT):
            order = [dividend[(i - (1 << j)) % len(dividend)] for i in range(len(dividend))]
            current = dividend.copy()
            for i, wire in enumerate(order):
                if current[i] != wire:
                    k = current.index(wire)
                    operations.append(f"CSWAP q{exponent} q{dividend[i]} q{dividend[k]}")
                    current[i], current[k] = current[k], current[i]
        return operations

    def emit_phase(self, dividend=DIVIDEND):
        arithmetic = self.arithmetic
        divider = Arithmetic(30000, ())
        remainder = wires(22, 9)
        history = []
        # Zero remainder has signed encoding -q-1. Its high bit is one and bit seven is zero.
        for i in range(7):
            self.gate("X", remainder[i])
            self.gate("CX", 15 + i, remainder[i])
        self.gate("X", remainder[8])
        previous = INITIAL_DIGIT
        for position in range(len(dividend) + 6, -1, -1):
            current = dividend[position - 7] if position >= 7 else (INITIAL_DIGIT if position % 2 == 0 else SECOND_ZERO_DIGIT)
            first = len(divider.instructions)
            if position <= 5:
                remainder = divider_step(divider, remainder)
            else:
                remainder = dividend_step(divider, remainder, previous, current, DIVISION_CARRY, coherent=True)
            stage = divider.instructions[first:]
            arithmetic.instructions.extend(stage)
            history.extend(stage)
            previous = current
            if position < 36:
                sign = remainder[-1]
                self.gate("X", sign)
                if position == 35:
                    self.gate("Z", sign)
                else:
                    angle = Decimal(2)**(position - 35)
                    arithmetic.instructions.append(f"Z_POW q{sign} {angle:f}")
                self.gate("X", sign)
        arithmetic.instructions.extend(reversed(history))
        self.gate("X", 30)
        for i in reversed(range(7)):
            self.gate("CX", 15 + i, 22 + i)
            self.gate("X", 22 + i)


def compile_integer_dividend():
    logic = IntegerDividend()
    arithmetic = logic.arithmetic
    arithmetic.instructions.extend(normalization(False))
    for j, wire in enumerate(RESIDUAL):
        logic.gate("X", wire)
        logic.gate("CX", j, wire)
    arithmetic.instructions.extend(compile_operations(6))
    logic.prepare()
    scale = logic.scale_dividend()
    arithmetic.instructions.extend(scale)
    logic.emit_phase()
    arithmetic.instructions.extend(reversed(scale))
    logic.release()
    arithmetic.instructions.extend(compile_operations(6, reverse=True))
    for j, wire in enumerate(RESIDUAL):
        logic.gate("CX", j, wire)
        logic.gate("X", wire)
    arithmetic.instructions.extend(normalization(True))
    return arithmetic.instructions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    native(compile_integer_dividend()).to_file(args.output, "kmb")
