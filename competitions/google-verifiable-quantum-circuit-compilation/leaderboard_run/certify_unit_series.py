"""Certify every input and measurement sign of an emitted forward series multiplier."""

import argparse
import hashlib
import json
from pathlib import Path

from unit_series import BITS, COMP_POLY, pmul, set_bits


def certificate(path, length):
    if length < 1:
        raise ValueError("A series must have at least one coefficient")
    nu, nx = BITS * (length - 1), BITS * length
    operands = nu + nx
    umask = (1 << nu) - 1
    xmask = (1 << nx) - 1
    quantum = [1 << i for i in range(operands)]
    cost = erased = 0
    pending = None
    registers = {name: [] for name in ("r0", "r1")}
    names = {}

    def bilinear(a, b):
        if a & ~umask or b & ~(xmask << nu):
            raise ValueError("This control pair is outside the proved bilinear fragment")
        bits = b >> nu
        value = 0
        for i in set_bits(a):
            value ^= bits << (i * nx)
        return value << operands

    with path.open(encoding="ascii") as stream:
        for line_number, line in enumerate(stream, 1):
            parts = line.split()
            if not parts:
                continue
            gate = parts[0]
            if gate == "APPEND_TO_REGISTER":
                _, wire, register = parts
                if not wire.startswith("q") or register not in registers:
                    raise ValueError(f"Invalid quantum input at line {line_number}")
                registers[register].append(int(wire[1:]))
                continue
            if gate == "REGISTER":
                _, register, name = parts
                if register in names:
                    raise ValueError(f"Duplicate register name at line {line_number}")
                names[register] = name.strip('"')
                continue
            conditional = parts[-2:] == ["if", "b0"]
            body = parts[1:-2] if conditional else parts[1:]
            arity = {"CX": 2, "CCX": 3, "Z": 1, "CZ": 2, "HMR": 1}.get(gate)
            if gate == "HMR" and body[-1:] == ["b0"]:
                body = body[:-1]
            elif gate == "HMR":
                raise ValueError(f"Invalid measurement destination at line {line_number}")
            if arity != len(body) or not all(v.startswith("q") and v[1:].isdigit() for v in body):
                raise ValueError(f"Unsupported instruction at line {line_number}")
            if pending is not None and not conditional:
                if pending:
                    raise ValueError(f"Unrepaired measurement sign before line {line_number}")
                pending = None
            wires = [int(v[1:]) for v in body]
            if len(set(wires)) != len(wires):
                raise ValueError(f"Repeated quantum wire at line {line_number}")
            while len(quantum) <= max(wires):
                quantum.append(0)
            if conditional:
                if pending is None:
                    raise ValueError("Feedback without a preceding measurement")
                if gate == "Z":
                    pending ^= quantum[wires[0]]
                elif gate == "CZ":
                    pending ^= bilinear(quantum[wires[0]], quantum[wires[1]])
                else:
                    raise ValueError(f"Unsupported feedback at line {line_number}")
            elif gate == "CX":
                a, z = wires
                quantum[z] ^= quantum[a]
            elif gate == "CCX":
                a, b, z = wires
                quantum[z] ^= bilinear(quantum[a], quantum[b])
                cost += 1
            elif gate == "HMR" and parts[-1] == "b0":
                z, = wires
                pending, quantum[z] = quantum[z], 0
                erased += 1
            else:
                raise ValueError(f"Unsupported gate at line {line_number}")
    if pending:
        raise ArithmeticError("Unrepaired final measurement sign")
    expected_names = {"r1": "data"}
    if nu:
        expected_names["r0"] = "unit_tail"
    if names != expected_names or registers != {"r0": list(range(nu)), "r1": list(range(nu, operands))}:
        raise ValueError("Register interface disagrees with the independent operand variables")
    if quantum[:nu] != [1 << i for i in range(nu)] or any(quantum[operands:]):
        raise ArithmeticError("Changed a coefficient or left a temporary register occupied")

    expected = [1 << (nu + j) for j in range(nx)]
    for i in range(nu):
        k, bit_u = divmod(i, BITS)
        for j in range(nx):
            word_x, bit_x = divmod(j, BITS)
            output = k + 1 + word_x
            if output < length:
                value = pmul(1 << bit_u, 1 << bit_x, COMP_POLY)
                monomial = 1 << (operands + nx * i + j)
                for b in set_bits(value):
                    expected[BITS * output + b] ^= monomial
    if quantum[nu:operands] != expected:
        raise ArithmeticError("Native output polynomials differ from truncated convolution")
    return {
        "status": "PASS_ALL_INPUTS_AND_MEASUREMENT_RECORDS",
        "input_kmx_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "degree_of_truncation": length, "independent_operand_bits": operands,
        "binary_bilinear_monomials": nu * nx, "emitted_qubits": len(quantum),
        "measured_bits_with_identically_zero_sign_residual": erased, "charged_CCX": cost,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--length", type=int, default=17)
    args = parser.parse_args()
    print(json.dumps(certificate(args.circuit, args.length), indent=2))
