"""Compute the full inverse phase by overwriting the root residual with quotient information."""
from __future__ import annotations

import argparse
from decimal import Decimal
from pathlib import Path

from centered_root import compile_operations, native
from center_reciprocal import divider_step
from corrected_center import dividend_step
from destructive_division import ArithmeticTrace, destructive_step, rewind
from integer_dividend import CARRIES, DIVISION_CARRY, INITIAL_DIGIT, PARTIAL_PRODUCT, QUADRATIC_INPUT, SECOND_ZERO_DIGIT, SQUARED_CENTER, ZERO, IntegerDividend, wires
from reduce_integer_dividend import Lowering, compact_records
from scaled_center_reciprocal import algebraic_normal_form, normalization, visit_products


class InPlaceDividend(IntegerDividend):
    high_root_residual = wires(0, 15)
    high_digit = QUADRATIC_INPUT[5:]
    low_digit = QUADRATIC_INPUT[:5]
    cross = wires(138, 11)
    lookup_word = wires(160, 12)

    def add_word(self, source, target, *, subtract=False, signed=False, carry_in=ZERO):
        missing = len(target) - len(source)
        if missing <= 0 or missing > len(CARRIES) or not source:
            return super().add_word(source, target, subtract=subtract, signed=signed, carry_in=carry_in)
        # Measured carry stages restore the addend immediately. One physical bit can therefore
        # supply every sign-extension or zero-extension location at those stages.
        extension = source[-1] if signed else INITIAL_DIGIT
        addend = list(source) + [extension]*missing
        first_repeated = len(source) - 1 if signed else len(source)
        measured = set(range(first_repeated, len(target) - 1))
        measured.update(range(min(first_repeated, len(CARRIES) - len(measured))))
        if subtract:
            for wire in target:
                self.gate("X", wire)
        self.gate("CX", addend[-1], target[-1])
        self.arithmetic.add(addend[:-1], target, carry_in, measured)
        if subtract:
            for wire in target:
                self.gate("X", wire)

    def root_residual(self, reverse=False):
        # The low 15 physical wires contain y = 64*(s mod 512) + n mod 64 after ROOT.
        # The desired 16m²-n is ~y + 17 + 64*(q if q odd else ~q) modulo 2^15.
        addend = SQUARED_CENTER
        frame = [f"X q{addend[i]}" for i in (0, 4, 6, 14)]
        for j in range(1, 7):
            wire = addend[6+j]
            frame.extend((f"X q{wire}", f"CX q15 q{wire}", f"CX q{15+j} q{wire}"))
        frame.extend((f"CX q15 q{addend[13]}", f"CX q15 q{addend[14]}"))
        self.arithmetic.instructions.extend(frame)
        if not reverse:
            for wire in self.high_root_residual:
                self.gate("X", wire)
        self.add_word(addend, self.high_root_residual, subtract=reverse)
        if reverse:
            for wire in self.high_root_residual:
                self.gate("X", wire)
        self.arithmetic.instructions.extend(reversed(frame))

    def unload_lookup(self, address, values, target):
        records = [self.arithmetic.erase(wire) for wire in target]
        coefficients = algebraic_normal_form(values)
        low = {0: None, 1: address[0], 2: address[1], 4: address[2]}
        retained = []
        for mask, temp in zip((3, 5, 6, 7), CARRIES):
            bit = mask & -mask
            a, b = low[mask ^ bit], low[bit]
            self.gate("CCX", a, b, temp)
            low[mask] = temp
            retained.append((a, b, temp))

        def apply_signs(mask, high):
            for index, wire in low.items():
                signs = coefficients[(mask << 3) | index]
                controls = [q for q in (wire, high) if q is not None]
                for j, record in enumerate(records):
                    if signs & (1 << j):
                        self.arithmetic.sign(record, *controls)

        visit_products(self.arithmetic, address[3:], CARRIES[4:], apply_signs, (1 << (len(address) - 3)) - 1)
        for a, b, temp in reversed(retained):
            self.arithmetic.sign(self.arithmetic.erase(temp), a, b)

    def controlled_row(self, enable, source, target, subtract):
        gate, arithmetic = self.gate, self.arithmetic
        if subtract:
            for wire in target:
                gate("X", wire)
        carries = [ZERO]
        for i in range(len(target) - 1):
            a, b, c, temp = source[i], target[i], carries[i], PARTIAL_PRODUCT[i]
            gate("CX", c, a)
            gate("CX", c, b)
            gate("CCX", a, b, temp)
            gate("CX", c, b)
            gate("CX", c, a)
            gate("CX", c, temp)
            carries.append(temp)
        carry = carries[-1]
        if len(source) >= len(target):
            a = source[len(target) - 1]
            gate("CX", carry, a)
            gate("CCX", enable, a, target[-1])
            gate("CX", carry, a)
        else:
            gate("CCX", enable, carry, target[-1])
        for i in reversed(range(len(target) - 1)):
            a, b, c, temp = source[i], target[i], carries[i], carries[i+1]
            gate("CX", c, a)
            gate("CCX", enable, a, b)
            gate("CX", c, a)
            # With b' = b XOR enable*(a XOR c), the old carry equals
            # c XOR ((a XOR c) AND (b' XOR c XOR enable)).
            record = arithmetic.erase(temp)
            arithmetic.sign(record, c)
            gate("CX", c, a)
            gate("CX", c, b)
            gate("CX", enable, b)
            arithmetic.sign(record, a, b)
            gate("CX", enable, b)
            gate("CX", c, b)
            gate("CX", c, a)
        if subtract:
            for wire in target:
                gate("X", wire)

    def cross_product(self, reverse=False):
        order = reversed(range(len(self.high_digit))) if reverse else range(len(self.high_digit))
        for j in order:
            stop = min(j + len(self.low_digit) + 1, len(self.cross))
            self.controlled_row(self.high_digit[j], self.low_digit, self.cross[j:stop],
                                reverse ^ (j == len(self.high_digit) - 1))

    def smooth(self, target, reverse=False):
        def table_term(address, values, width):
            word = self.lookup_word[:width]
            self.lookup(address, values, word)
            self.add_word(word, target, subtract=reverse)
            self.unload_lookup(address, values, word)

        signed_addresses = [(value + 32) % 64 - 32 for value in range(64)]
        table_term(self.high_digit, [3*a*a + ((5*((a + 1)//2)**3 + 512) >> 10) + 1 for a in signed_addresses], 12)
        table_term(self.low_digit, [(3*b*b + 640) // 1024 for b in range(32)], 2)
        self.cross_product()
        table_term(self.cross[:4], [3*c // 16 for c in range(16)], 2)
        high = self.cross[4:]
        self.add_word(high, target, signed=True, subtract=reverse)
        self.add_word(high, target[1:], signed=True, subtract=reverse)
        self.cross_product(reverse=True)

    def emit_phase(self, dividend):
        arithmetic, gate = self.arithmetic, self.gate
        workspace = arithmetic.carry_workspace
        arithmetic.carry_workspace = CARRIES[:7]
        remainder = wires(22, 9)
        history = []
        for i in range(7):
            gate("X", remainder[i])
            gate("CX", 15+i, remainder[i])
        gate("X", remainder[8])
        previous = INITIAL_DIGIT
        for position in range(len(dividend) + 6, -1, -1):
            current = dividend[position-7] if position >= 7 else (INITIAL_DIGIT if position % 2 == 0 else SECOND_ZERO_DIGIT)
            trace = ArithmeticTrace()
            if position <= 5:
                divider_step(trace, remainder)
                remainder = divider_step(arithmetic, remainder)
            else:
                dividend_step(trace, remainder, previous, current, DIVISION_CARRY, coherent=True)
                remainder = dividend_step(arithmetic, remainder, previous, current, DIVISION_CARRY)
            history.extend(trace.instructions)
            previous = current
            if position < 36:
                sign = remainder[-1]
                gate("X", sign)
                if position == 35:
                    gate("Z", sign)
                else:
                    angle = Decimal(2)**(position - 35)
                    arithmetic.instructions.append(f"Z_POW q{sign} {angle:f}")
                gate("X", sign)
        rewind(arithmetic, history)
        gate("X", 30)
        for i in reversed(range(7)):
            gate("CX", 15+i, 22+i)
            gate("X", 22+i)
        arithmetic.carry_workspace = workspace

    def build(self):
        arithmetic, gate = self.arithmetic, self.gate
        low, sign = list(range(14)), 14
        arithmetic.instructions.extend(normalization(False))
        arithmetic.instructions.extend(compile_operations(6))
        self.root_residual()
        for wire in low:
            gate("CX", sign, wire)
        self.add_word([], low, carry_in=sign)
        first, second = wires(38, 10), wires(48, 10)
        fresh_zeros = iter(wires(58, 6))
        initial = []
        for word in (first, second):
            initial.extend((f"X q{word[0]}", f"X q{word[9]}"))
            for j in range(7):
                initial.extend((f"X q{word[j+1]}", f"CX q{15+j} q{word[j+1]}"))
        arithmetic.instructions.extend(initial)
        history, zeros, outputs = [], [], []
        # Read 14 magnitude bits and append 23 precision bits. Two flush steps expose the
        # last quotient bit from both delayed stages. The first 19 outputs are exactly zero.
        for i in range(39):
            incoming = low[13-i] if i < 14 else zeros.pop() if zeros else next(fresh_zeros)
            trace = ArithmeticTrace()
            destructive_step(trace, first, incoming)
            first, digit = destructive_step(arithmetic, first, incoming)
            destructive_step(trace, second, digit)
            second, output = destructive_step(arithmetic, second, digit)
            history.extend(trace.instructions)
            if i < 19:
                zeros.append(output)
            else:
                outputs.append(output)
        quotient = list(reversed(outputs))
        self.add_word([], quotient[1:], carry_in=quotient[0])
        signed = quotient[1:] + [70, 71]
        for wire in signed:
            gate("CX", sign, wire)
        self.add_word([], signed, carry_in=sign)
        self.rounded_shift(signed[:20], QUADRATIC_INPUT, 9)
        dividend = signed + wires(80, 18)
        self.smooth(signed)
        extension = [f"CX q{signed[20]} q{dividend[j]}" for j in range(21, 28)] + [f"X q{dividend[27]}"]
        arithmetic.instructions.extend(extension)
        scale = self.scale_dividend(dividend)
        arithmetic.instructions.extend(scale)
        self.emit_phase(dividend)
        arithmetic.instructions.extend(reversed(scale))
        arithmetic.instructions.extend(reversed(extension))
        self.smooth(signed, reverse=True)
        self.rounded_shift(signed[:20], QUADRATIC_INPUT, 9, reverse=True)
        self.add_word([], signed, subtract=True, carry_in=sign)
        for wire in reversed(signed):
            gate("CX", sign, wire)
        self.add_word([], quotient[1:], subtract=True, carry_in=quotient[0])
        rewind(arithmetic, history)
        arithmetic.instructions.extend(reversed(initial))
        self.add_word([], low, subtract=True, carry_in=sign)
        for wire in reversed(low):
            gate("CX", sign, wire)
        self.root_residual(reverse=True)
        arithmetic.instructions.extend(compile_operations(6, reverse=True))
        arithmetic.instructions.extend(normalization(True))
        return arithmetic.instructions


def compile_inplace_dividend():
    lowering = Lowering()
    for operation in InPlaceDividend().build():
        lowering.step(operation)
    if lowering.active != set(range(22)):
        raise ValueError("The in-place inverse leaves live scratch")
    return compact_records(lowering.instructions), lowering.reductions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    operations, _ = compile_inplace_dividend()
    native(operations).to_file(args.output, "kmb")
