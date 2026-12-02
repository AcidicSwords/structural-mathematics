"""Compile the normalized mantissa into its seven root bits and an odd-centered signed remainder."""
from __future__ import annotations

import argparse
from pathlib import Path

class Arithmetic:
    """Emit native gates, measured sign repairs and a ripple add with reusable carry workspace."""

    def __init__(self, first_record, carry_workspace):
        self.instructions = []
        self.next_record = first_record
        self.carry_workspace = carry_workspace

    def gate(self, name, *qubits):
        operands = " ".join(f"q{q}" for q in qubits)
        self.instructions.append(f"{name} {operands}")

    def erase(self, qubit):
        record = self.next_record
        self.next_record += 1
        self.instructions.append(f"HMR q{qubit} b{record}")
        return record

    def sign(self, record, *qubits):
        name = ("NEG", "Z", "CZ")[len(qubits)]
        operands = "".join(f" q{q}" for q in qubits)
        self.instructions.append(f"{name}{operands} if b{record}")

    def add(self, addend, target, carry_in, measured_indices=None):
        # The top location has no carry-out. Extra clean qubits hold measured temporary ANDs.
        # The other stages store and restore the majority in an addend bit.
        gate = self.gate
        carries = [carry_in]
        if measured_indices is None:
            measured_indices = range(min(len(addend), len(self.carry_workspace)))
        indices = sorted(measured_indices)
        if len(indices) > len(self.carry_workspace) or len(set(indices)) != len(indices) or any(i < 0 or i >= len(addend) for i in indices):
            raise ValueError("Invalid measured-carry positions for the supplied addend and workspace")
        measured = dict(zip(indices, self.carry_workspace))
        for i, a in enumerate(addend):
            b, c = target[i], carries[-1]
            if i in measured:
                t = measured[i]
                gate("CX", c, a)
                gate("CX", c, b)
                gate("CCX", a, b, t)
                gate("CX", c, b)
                gate("CX", c, a)
                gate("CX", c, t)
                carries.append(t)
            else:
                gate("CX", a, b)
                gate("CX", a, c)
                gate("CCX", b, c, a)
                carries.append(a)
        gate("CX", carries[-1], target[-1])
        for i in reversed(range(len(addend))):
            a, b, c, t = addend[i], target[i], carries[i], carries[i + 1]
            if i in measured:
                gate("CX", c, t)
                record = self.erase(t)
                gate("CX", c, a)
                gate("CX", c, b)
                self.sign(record, a, b)
                gate("CX", c, b)
                gate("CX", c, a)
                gate("CX", a, b)
                gate("CX", c, b)
            else:
                gate("CCX", b, c, a)
                gate("CX", a, c)
                gate("CX", c, b)


def compile_operations(carry_qubits: int, reverse: bool = False, coherent: bool = False, rounds: int = 7) -> list[str]:
    if rounds not in (7, 8) or not 0 <= carry_qubits < rounds:
        raise ValueError("Expected seven or eight radix-four rounds and fewer carry qubits than rounds")
    if coherent and (carry_qubits or reverse):
        raise ValueError("The unitary reference uses zero extra carry qubits in the forward direction")
    arithmetic = Arithmetic(1000, range(24, 24 + carry_qubits))
    gate, erase, sign, add = arithmetic.gate, arithmetic.erase, arithmetic.sign, arithmetic.add

    def decrement_pair(low, high):
        gate("X", low)
        gate("CX", low, high)

    def increment_pair(low, high):
        gate("CX", low, high)
        gate("X", low)

    if not reverse:
        decrement_pair(20, 21)
    indices = range(rounds - 1, -1, -1) if reverse else range(rounds)
    for j in indices:
        root = list(range(22 - j, 22))
        residual = list(range(20 - 2*j, 22 - j))
        digit_low, digit_high = 18 - 2*j, 19 - 2*j
        odd, carry = 22, 23
        low, high = residual[0], residual[1:]
        if reverse:
            gate("X", high[-1])
            gate("X", odd)
            gate("CCX", digit_low, digit_high, odd)
            gate("X", low)
            gate("CCX", low, odd, carry)
            gate("X", low)
            for q in high:
                gate("X", q)
        else:
            gate("CX", digit_low, odd)
            gate("CX", digit_high, odd)
            gate("CCX", digit_low, digit_high, odd)
            gate("CCX", low, odd, carry)
            gate("CX", odd, low)
            decrement_pair(digit_low, digit_high)

        # For q=2R+b the signed radix-four update adds 3 + 8*(R XOR -b).
        # The leading one of q is implicit. The final root wire is both an addend bit and a sign.
        if root:
            b, earlier = root[0], root[1:]
            gate("CX", b, high[-1])
            for q in earlier:
                gate("CX", b, q)
            gate("X", b)
            add(earlier + [b], high, carry)
            gate("X", b)
            for q in earlier:
                gate("CX", b, q)
        else:
            gate("X", high[-1])
            add([], high, carry)

        if reverse:
            for q in high:
                gate("X", q)
            increment_pair(digit_low, digit_high)
            gate("CX", odd, low)
            sign(erase(carry), low, odd)
            record = erase(odd)
            sign(record, digit_low)
            sign(record, digit_high)
            sign(record, digit_low, digit_high)
        else:
            if coherent:
                gate("X", low)
                gate("CCX", low, odd, carry)
                gate("X", low)
                gate("X", odd)
                gate("CCX", digit_low, digit_high, odd)
            else:
                record = erase(carry)
                sign(record, odd)
                sign(record, low, odd)
                record = erase(odd)
                sign(record)
                sign(record, digit_low, digit_high)
            gate("X", high[-1])
    if reverse:
        increment_pair(20, 21)
    return arithmetic.instructions


def native(operations):
    import kickmix

    register = [f"APPEND_TO_REGISTER q{i} r0" for i in range(22)] + ['REGISTER r0 "x"']
    return kickmix.Circuit("\n".join(register + operations) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--carry-qubits", type=int, default=3, choices=range(7))
    parser.add_argument("--reverse", action="store_true")
    args = parser.parse_args()
    native(compile_operations(args.carry_qubits, args.reverse)).to_file(args.output, "kmb")
