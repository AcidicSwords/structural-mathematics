"""Exchange an incoming binary numerator bit for a quotient bit in odd nonrestoring division."""
from __future__ import annotations


def destructive_step(arithmetic, remainder, incoming):
    """Return the new signed remainder layout and the outgoing quotient wire."""
    gate = arithmetic.gate
    sign = remainder[-1]
    high = remainder[:-1]
    root = list(range(15, 22))
    # t' = 2t + incoming + (m if t < 0 else -m), with m = 2q+1.
    # Its high nine bits receive q or ~q, plus the incoming bit. The low bit is 1-incoming.
    for bit in root:
        gate("X", bit)
        gate("CX", sign, bit)
    gate("X", high[-1])
    gate("CX", sign, high[-1])
    arithmetic.add(root + [sign], high, incoming)
    for bit in reversed(root):
        gate("CX", sign, bit)
        gate("X", bit)
    gate("X", incoming)
    gate("X", sign)
    return [incoming] + high, sign


class ArithmeticTrace:
    """Retain addition boundaries so a reverse pass may use measured carry subtraction."""
    def __init__(self):
        self.instructions = []

    def gate(self, opcode, *wires):
        self.instructions.append((opcode, wires))

    def add(self, source, target, carry_in):
        self.instructions.append(("ADD", (source, target, carry_in)))


def rewind(arithmetic, history):
    for opcode, arguments in reversed(history):
        if opcode == "ADD":
            source, target, carry_in = arguments
            for wire in target:
                arithmetic.gate("X", wire)
            arithmetic.add(source, target, carry_in)
            for wire in target:
                arithmetic.gate("X", wire)
        else:
            arithmetic.gate(opcode, *arguments)
