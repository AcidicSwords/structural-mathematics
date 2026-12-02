"""Apply the exponent after the odd division using a 26-bit cyclic quotient register."""
from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from pathlib import Path

from centered_root import native
from destructive_division import ArithmeticTrace, destructive_step, rewind
from inplace_integer_dividend import InPlaceDividend
from integer_dividend import CARRIES, IntegerDividend, wires
from reduce_integer_dividend import Lowering, compact_records
from scaled_center_reciprocal import algebraic_normal_form


class QuotientRing(InPlaceDividend):
    @staticmethod
    def scale_dividend(dividend):
        # The normalized dividend enters division directly. Its exponent acts on the quotient.
        return []

    def emit_phase(self, dividend):
        arithmetic, gate = self.arithmetic, self.gate
        workspace = arithmetic.carry_workspace
        arithmetic.carry_workspace = CARRIES[:8]
        remainder = wires(22, 9) + [72]
        initial = [f"X q{remainder[0]}", f"X q{remainder[9]}"]
        for j in range(7):
            initial.extend((f"X q{remainder[j+1]}", f"CX q{15+j} q{remainder[j+1]}"))
        arithmetic.instructions.extend(initial)
        history, available, outputs = [], [], []
        for j in range(36):
            incoming = dividend[27-j] if j < 28 else available.pop()
            trace = ArithmeticTrace()
            destructive_step(trace, remainder, incoming)
            remainder, output = destructive_step(arithmetic, remainder, incoming)
            history.extend(trace.instructions)
            if j < 9:
                available.append(output)
            else:
                outputs.append(output)
        result = list(reversed(outputs))
        digits, overflow = result[:26], result[26]
        # The eleven overflow cases have zero low bits. Saturation gives the largest 26-bit word.
        for wire in digits:
            gate("CX", overflow, wire)
        rotation = IntegerDividend.scale_dividend(digits)
        arithmetic.instructions.extend(rotation)
        for j, wire in enumerate(digits):
            arithmetic.instructions.append(f"Z_POW q{wire} {Decimal(2)**(j-35):f}")
        exponent_terms = {0: None, 1: 31, 2: 32, 4: 33, 8: 34}
        held = []
        for mask, wire in zip((3, 5, 6, 7, 9, 10), range(101, 107)):
            bit = mask & -mask
            a, b = exponent_terms[mask ^ bit], exponent_terms[bit]
            gate("CCX", a, b, wire)
            exponent_terms[mask] = wire
            held.append((a, b, wire))
        flag, selected = 107, 108
        for j in range(10):
            coefficients = algebraic_normal_form([int(k > j) for k in range(16)])
            frame = [f"X q{flag}" if wire is None else f"CX q{wire} q{flag}"
                     for mask, wire in exponent_terms.items() if coefficients[mask]]
            arithmetic.instructions.extend(frame)
            gate("CCX", flag, digits[j], selected)
            with localcontext() as context:
                context.prec = 48
                angle = Decimal(2)**(j-9)
                if j < 7:
                    angle -= Decimal(2)**(j-35)
            if j == 9:
                gate("Z", selected)
            else:
                arithmetic.instructions.append(f"Z_POW q{selected} {angle:f}")
            arithmetic.sign(arithmetic.erase(selected), flag, digits[j])
            arithmetic.instructions.extend(reversed(frame))
        for a, b, wire in reversed(held):
            arithmetic.sign(arithmetic.erase(wire), a, b)
        arithmetic.instructions.extend(reversed(rotation))
        for wire in reversed(digits):
            gate("CX", overflow, wire)
        rewind(arithmetic, history)
        arithmetic.instructions.extend(reversed(initial))
        arithmetic.carry_workspace = workspace


def compile_quotient_ring():
    lowering = Lowering()
    for operation in QuotientRing().build():
        lowering.step(operation)
    if lowering.active != set(range(22)):
        raise ValueError("The quotient ring leaves live scratch")
    return compact_records(lowering.instructions), lowering.reductions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    operations, _ = compile_quotient_ring()
    native(operations).to_file(args.output, "kmb")
