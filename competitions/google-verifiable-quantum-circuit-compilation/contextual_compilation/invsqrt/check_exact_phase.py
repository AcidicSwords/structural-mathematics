"""Exact whole-domain phase accuracy for one fixed raw measurement record.

The record is identically zero. Pair this result with the independent
all-record polynomial certificate on the SAME circuit bytes to cover every
record. This pass alone is not a coherent-channel certificate or official score.

Quantum bits are packed exact truth tables. Phase is a bit-sliced integer
modulo a common dyadic denominator. Acceptance uses only integer inequalities;
floating point appears solely in the reported worst-error diagnostic.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import importlib.metadata
import io
import json
import math
from pathlib import Path
import platform
import re
import sys
import time

import kickmix as km
import numpy as np

SOURCE_PATH = Path(__file__)
SOURCE_BYTES = SOURCE_PATH.read_bytes()
MAX_X = 3_133_452
REL_SCALE = 1 << 24


class Refused(ValueError):
    pass


class DyadicPhase:
    """Bit planes of a vector of integers modulo 2**width."""

    def __init__(self, width, domain):
        self.width = width
        self.domain = domain
        self.bits = [0] * width

    def add(self, mask, amount):
        if mask & ~self.domain:
            raise Refused("phase mask outside domain")
        amount %= 1 << self.width
        while amount:
            bit = (amount & -amount).bit_length() - 1
            amount &= amount - 1
            carry = mask
            while carry and bit < self.width:
                old = self.bits[bit]
                self.bits[bit] ^= carry
                carry &= old
                bit += 1

    def words(self, count):
        """Return little-endian uint64 words of every exact phase numerator."""
        byte_count = (count + 7) // 8
        result = [np.zeros(count, dtype=np.uint64)
                  for _ in range((self.width + 63) // 64)]
        for bit, mask in enumerate(self.bits):
            if not mask:
                continue
            packed = np.frombuffer(mask.to_bytes(byte_count, "little"), dtype=np.uint8)
            values = np.unpackbits(packed, bitorder="little")[:count].astype(np.uint64)
            result[bit // 64] |= values << np.uint64(bit % 64)
        return result


def execute_zero_record(text, *, qubit_count, bit_count, input_qubits,
                        minimum=1, maximum=MAX_X):
    if not 1 <= minimum <= maximum < 1 << len(input_qubits):
        raise Refused("invalid positive input domain")
    if len(set(input_qubits)) != len(input_qubits):
        raise Refused("duplicate input wires")
    if any(type(q) is not int or not 0 <= q < qubit_count for q in input_qubits):
        raise Refused("invalid input quantum wire")
    instructions = [line.split() for line in text.splitlines() if line.strip()]
    phase_width = 1
    for tokens in instructions:
        if tokens[0] == "Z_POW":
            if len(tokens) < 3:
                raise Refused("malformed rotation")
            angle = Fraction(tokens[2]) / 2
            d = angle.denominator
            if d & (d - 1):
                raise Refused("non-dyadic angle")
            phase_width = max(phase_width, d.bit_length() - 1)
    if phase_width > 256:
        raise Refused("phase denominator exceeds declared 256-bit budget")
    count = maximum - minimum + 1
    domain = (1 << count) - 1
    xs = np.arange(minimum, maximum + 1, dtype=np.uint64)
    quantum = [0] * qubit_count
    original = {}
    for bit, q in enumerate(input_qubits):
        packed = np.packbits((xs >> np.uint64(bit)) & 1, bitorder="little")
        original[q] = int.from_bytes(packed.tobytes(), "little")
        quantum[q] = original[q]
    classical = [0] * bit_count
    phase = DyadicPhase(phase_width, domain)
    stack = []
    active = 1
    counts = Counter()
    executed_hmr = 0

    def wire(token, prefix, bound):
        if not re.fullmatch(prefix + r"[0-9]+", token):
            raise Refused("invalid wire")
        value = int(token[1:])
        if value >= bound:
            raise Refused("wire outside declared range")
        return value

    for tokens in instructions:
        op, args = tokens[0], tokens[1:]
        counts[op] += 1
        if op in {"REGISTER", "APPEND_TO_REGISTER", "INFO_TAG"}:
            continue
        local = 1
        if "if" in args:
            pos = args.index("if")
            if pos != len(args) - 2:
                raise Refused("malformed condition")
            local = classical[wire(args[-1], "b", bit_count)]
            args = args[:pos]
        if op == "PUSH_CONDITION":
            if args:
                raise Refused("push arity")
            stack.append(active)
            active &= local
            continue
        if op == "POP_CONDITION":
            if args or "if" in tokens or not stack:
                raise Refused("pop arity or stack")
            active = stack.pop()
            continue
        condition = active & local
        if op in {"BIT_STORE0", "BIT_STORE1", "BIT_INVERT"}:
            if len(args) != 1:
                raise Refused("classical arity")
            b = wire(args[0], "b", bit_count)
            if condition:
                classical[b] = {"BIT_STORE0": 0, "BIT_STORE1": 1,
                                "BIT_INVERT": 1 ^ classical[b]}[op]
            continue
        if op in {"Z", "CZ", "CCZ", "NEG", "Z_POW"}:
            arity = {"Z": 1, "CZ": 2, "CCZ": 3, "NEG": 0, "Z_POW": 2}[op]
            if len(args) != arity:
                raise Refused("phase arity")
            qargs = args[:1] if op == "Z_POW" else args
            mask = domain if condition else 0
            for arg in qargs:
                mask &= quantum[wire(arg, "q", qubit_count)]
            angle = Fraction(args[1]) if op == "Z_POW" else Fraction(1)
            amount = angle * (1 << phase_width) / 2
            if amount.denominator != 1:
                raise Refused("phase denominator mismatch")
            phase.add(mask, int(amount))
            continue
        arities = {"X": 1, "CX": 2, "CCX": 3, "SWAP": 2,
                   "CSWAP": 3, "HMR": 2, "R": 1}
        if op not in arities or len(args) != arities[op]:
            raise Refused(f"unsupported instruction: {op}")
        qs = [wire(a, "q", qubit_count)
              for a in (args[:-1] if op == "HMR" else args)]
        if len(set(qs)) != len(qs):
            raise Refused("aliased quantum operands")
        if op == "HMR":
            b = wire(args[-1], "b", bit_count)
            if condition:
                quantum[qs[0]] = 0
                classical[b] = 0
                executed_hmr += 1
            continue
        if not condition:
            continue
        if op == "X":
            quantum[qs[0]] ^= domain
        elif op == "CX":
            quantum[qs[1]] ^= quantum[qs[0]]
        elif op == "CCX":
            quantum[qs[2]] ^= quantum[qs[0]] & quantum[qs[1]]
        elif op == "SWAP":
            quantum[qs[0]], quantum[qs[1]] = quantum[qs[1]], quantum[qs[0]]
        elif op == "CSWAP":
            c, a, b = qs
            change = quantum[c] & (quantum[a] ^ quantum[b])
            quantum[a] ^= change
            quantum[b] ^= change
        elif op == "R" and quantum[qs[0]]:
            raise Refused("dirty reset")
    if stack:
        raise Refused("unclosed conditions")
    for q, value in enumerate(quantum):
        if value != original.get(q, 0):
            raise Refused(f"quantum output mismatch on q{q}")
    return phase, {"phase_denominator_bits": phase_width,
                   "executed_measurements_on_fixed_record": executed_hmr,
                   "operation_counts": dict(sorted(counts.items()))}


def check_file(path, *, minimum=1, maximum=MAX_X, width=22):
    started = time.perf_counter()
    raw = Path(path).read_bytes()
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    registers = circuit.register_data
    if (set(registers) != {"x"} or len(registers["x"]) != width
            or any(not re.fullmatch(r"q[0-9]+", str(q)) for q in registers["x"])):
        raise Refused("expected exactly one named quantum input register x")
    canonical = str(circuit)
    phase, meta = execute_zero_record(canonical, qubit_count=circuit.num_qubits,
                                     bit_count=circuit.num_bits,
                                     input_qubits=[int(str(q)[1:]) for q in registers["x"]],
                                     minimum=minimum, maximum=maximum)
    execute_seconds = time.perf_counter() - started
    words = phase.words(maximum - minimum + 1)
    denominator = 1 << phase.width
    lower = (denominator * (REL_SCALE - 1)) ** 2
    upper = (denominator * (REL_SCALE + 1)) ** 2
    worst, worst_x = 0.0, 0
    for x, values in zip(range(minimum, maximum + 1), zip(*words), strict=True):
        numerator = sum(int(value) << (64 * k) for k, value in enumerate(values))
        # x=1's accepted interval crosses the zero/one-turn cut.
        if x == 1 and numerator < denominator // 2:
            numerator += denominator
        measured = numerator * numerator * x * REL_SCALE * REL_SCALE
        if not lower <= measured <= upper:
            raise Refused(f"phase outside required interval at x={x}")
        ratio = abs((numerator / denominator) * math.sqrt(x) - 1) * REL_SCALE
        if ratio > worst:
            worst, worst_x = ratio, x
    if Path(path).read_bytes() != raw or SOURCE_PATH.read_bytes() != SOURCE_BYTES:
        raise Refused("source changed while checking")
    return {"status": "PASS_EXACT_FIXED_RECORD_PHASE", "official_verifier": False,
            "input_count": maximum - minimum + 1, "minimum_x": minimum,
            "maximum_x": maximum, "domain_exhaustive": True,
            "raw_measurement_record": "all zeros at every syntactic HMR site",
            "measurement_outcomes_exhaustive": False, "input_restored": True,
            "scratch_clean": True, "phase_acceptance_arithmetic": "exact integer inequalities",
            "worst_error_over_tolerance_diagnostic": worst, "worst_x": worst_x,
            "circuit_sha256": hashlib.sha256(raw).hexdigest(),
            "canonical_text_sha256": hashlib.sha256(canonical.encode()).hexdigest(),
            "checker_sha256": hashlib.sha256(SOURCE_BYTES).hexdigest(),
            "kickmix_version": importlib.metadata.version("kickmix"),
            "kickmix_module_sha256": hashlib.sha256(Path(km.__file__).read_bytes()).hexdigest(),
            "numpy_version": np.__version__, "python": sys.version,
            "platform": platform.platform(), "execution_seconds": execute_seconds,
            "seconds": time.perf_counter() - started, **meta,
            "scope": "Exact phase, input and scratch checks on the complete stated integer domain for the all-zero raw record. All-record coverage requires a separately verified same-artifact record-independence certificate. No synthesized-gate or official-score claim."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    for protected in (args.circuit, SOURCE_PATH):
        if args.output.resolve() == protected.resolve() or (args.output.exists() and args.output.samefile(protected)):
            parser.error("output aliases an input")
    result = check_file(args.circuit)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("status", "input_count", "phase_denominator_bits",
                                           "worst_error_over_tolerance_diagnostic", "seconds")}, indent=2))
