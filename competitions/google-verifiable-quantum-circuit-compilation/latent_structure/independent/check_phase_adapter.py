#!/usr/bin/env python3
"""Independent exact replay of serialized DQI phase components.

No generator, old verifier, Kickmix simulator, NumPy, or upstream arithmetic
is imported. Coefficients are truth tables on ALL 4096 x inputs. Indeterminates
are the 12 quantum coefficient bits and fresh raw HMR outcomes. Every value is
a canonical multilinear polynomial over F2. Thus coefficient equality checks
all assignments to both kinds of indeterminates, including record reuse.

The deterministic oracle computes polynomial-field inverses using Euclid,
independently of the generator's tower formula and its exponentiation oracle.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import time

HERE = Path(__file__).resolve().parent
ARTIFACTS = HERE.parent / "dqi/evidence"
FIELD_POLYNOMIAL = 0x1053
LANES = 4096
FULL = (1 << LANES) - 1
ZERO: dict[int, int] = {}
ONE = {0: FULL}


def add(a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
    c = a.copy()
    for key, value in b.items():
        result = c.get(key, 0) ^ value
        if result:
            c[key] = result
        else:
            c.pop(key, None)
    return c


def times(a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
    c: dict[int, int] = {}
    for key, value in a.items():
        for other, coefficient in b.items():
            product = value & coefficient
            if product:
                monomial = key | other  # Boolean variables satisfy t*t=t.
                result = c.get(monomial, 0) ^ product
                if result:
                    c[monomial] = result
                else:
                    c.pop(monomial, None)
    return c


def truth(bit: int) -> int:
    return sum(1 << x for x in range(LANES) if (x >> bit) & 1)


def remainder(a: int, modulus: int = FIELD_POLYNOMIAL) -> int:
    while a.bit_length() >= modulus.bit_length():
        a ^= modulus << (a.bit_length() - modulus.bit_length())
    return a


def multiply(a: int, b: int) -> int:
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        b >>= 1
    return remainder(value)


def inverse(a: int) -> int:
    if a == 0:
        return 0
    u, v, left, right = a, FIELD_POLYNOMIAL, 1, 0
    while u != 1:
        if u == 0:
            raise ValueError("Field polynomial did not give an inverse")
        shift = u.bit_length() - v.bit_length()
        if shift < 0:
            u, v, left, right = v, u, right, left
            shift = -shift
        u ^= v << shift
        left ^= right << shift
    value = remainder(left)
    if multiply(a, value) != 1:
        raise AssertionError("Euclidean inverse failed its independent product check")
    return value


INV = [inverse(x) for x in range(LANES)]
INV_TRUTH = [sum(1 << x for x, value in enumerate(INV) if (value >> i) & 1)
             for i in range(12)]


def run(text: str, *, quantum: bool, zero_phase: bool = False, mask: int = 1,
        classical_inputs: bool = False, zero_mask_input: bool = False) -> dict:
    if quantum and classical_inputs or zero_mask_input and not classical_inputs:
        raise ValueError("Incompatible input interfaces")
    tokens = [line.split() for line in text.splitlines() if line.strip()]
    qcount = 1 + max(int(arg[1:]) for row in tokens for arg in row
                     if arg.startswith("q") and arg[1:].isdigit())
    bcount = 1 + max(int(arg[1:]) for row in tokens for arg in row
                     if arg.startswith("b") and arg[1:].isdigit())
    inputs = 24 if quantum else 12
    q = [{0: truth(i)} for i in range(12)]
    if quantum:
        q.extend({1 << i: FULL} for i in range(12))
    q.extend({} for _ in range(qcount - inputs))
    initial = [row.copy() for row in q]
    bits = [{} for _ in range(bcount)]
    if classical_inputs:
        for i in range(12 + int(zero_mask_input)):
            bits[i] = {1 << i: FULL}
    phase: dict[int, int] = {}
    active, stack = ONE, []
    measurements = 0
    max_terms = 0
    statistics: Counter = Counter()
    for lineno, row in enumerate(tokens, 1):
        op, args = row[0], row[1:]
        if op in {"REGISTER", "APPEND_TO_REGISTER", "INFO_TAG"}:
            continue
        statistics[op] += 1
        guard = ONE
        if "if" in args:
            at = args.index("if")
            if at != len(args) - 2 or not args[-1].startswith("b"):
                raise ValueError((lineno, "Unsupported guard"))
            guard = bits[int(args[-1][1:])]
            args = args[:at]
        condition = times(active, guard)
        if op == "PUSH_CONDITION":
            stack.append(active)
            active = condition
            continue
        if op == "POP_CONDITION":
            active = stack.pop()
            continue
        if op in {"BIT_STORE0", "BIT_STORE1", "BIT_INVERT"}:
            b = int(args[0][1:])
            if op == "BIT_STORE0":
                bits[b] = times(add(ONE, condition), bits[b])
            elif op == "BIT_STORE1":
                bits[b] = add(bits[b], times(condition, add(ONE, bits[b])))
            else:
                bits[b] = add(bits[b], condition)
            continue
        if op == "HMR":
            if condition != ONE or len(args) != 2:
                raise ValueError("This independent audit admits only unconditional HMR")
            t, b = int(args[0][1:]), int(args[1][1:])
            record = {1 << (12 + int(zero_mask_input) + measurements): FULL}
            measurements += 1
            phase = add(phase, times(record, q[t]))
            q[t] = {}
            bits[b] = record
            continue
        if any(not arg.startswith("q") for arg in args):
            raise ValueError((lineno, "Expected quantum operands", op, args))
        wires = [int(arg[1:]) for arg in args]
        if op == "X":
            q[wires[0]] = add(q[wires[0]], condition)
        elif op in {"CX", "CCX"}:
            term = condition
            for i in wires[:-1]:
                term = times(term, q[i])
            q[wires[-1]] = add(q[wires[-1]], term)
        elif op == "SWAP":
            i, j = wires
            delta = times(condition, add(q[i], q[j]))
            q[i], q[j] = add(q[i], delta), add(q[j], delta)
        elif op in {"Z", "CZ", "CCZ", "NEG"}:
            term = condition
            for i in wires:
                term = times(term, q[i])
            phase = add(phase, term)
        elif op == "R":
            if times(condition, q[wires[0]]):
                raise AssertionError((lineno, "Reset of a dirty workspace"))
        else:
            raise ValueError((lineno, "Unsupported operation", op))
        max_terms = max(max_terms, len(phase), *(len(value) for value in q))
    if stack:
        raise ValueError("Unbalanced condition stack")
    if q != initial:
        raise AssertionError("Quantum input/restoration or clean workspace failed")
    if quantum or classical_inputs:
        expected = {1 << i: value for i, value in enumerate(INV_TRUTH) if value}
        if zero_phase:
            expected = add(expected, {0: 1})
        if zero_mask_input:
            expected = add(expected, {1 << 12: 1})
        if classical_inputs and bits[:12 + int(zero_mask_input)] != [
                {1 << i: FULL} for i in range(12 + int(zero_mask_input))]:
            raise AssertionError("Symbolic classical input registers were not restored")
    else:
        value = 0
        for i in range(12):
            if (mask >> i) & 1:
                value ^= INV_TRUTH[i]
        if zero_phase:
            value ^= 1  # Only lane x=0.
        expected = {0: value} if value else {}
        if bits[:12] != [ONE if (mask >> i) & 1 else {} for i in range(12)]:
            raise AssertionError("Classical coefficient register was not restored")
        if zero_phase and bits[12] != ONE:
            raise AssertionError("Classical zero-mask input was not restored")
    residual = add(phase, expected)
    if residual:
        monomial, value = next(iter(residual.items()))
        x = (value & -value).bit_length() - 1
        raise AssertionError({"phase_residual_at_x": x, "symbolic_monomial": hex(monomial)})
    return {"status": "PASS", "field_inputs": LANES,
            "coefficient_assignments": 4096 if quantum or classical_inputs else 1,
            "optional_zero_mask_assignments": 2 if zero_mask_input else 1,
            "raw_measurement_versions": measurements,
            "raw_measurement_assignments": str(1 << measurements),
            "full_basis_and_record_cases_covered": str(LANES * (4096 if quantum or classical_inputs else 1)
                                                       * (2 if zero_mask_input else 1) * (1 << measurements)),
            "coefficient_basis_is_symbolic_not_sampling": quantum or classical_inputs,
            "all_record_polynomial_coefficients_exact": True,
            "restores_all_inputs_and_cleans_workspace": True,
            "qubits": qcount, "private_qubits": qcount - inputs,
            "ccx": statistics["CCX"], "ccz": statistics["CCZ"],
            "toffoli_like": statistics["CCX"] + statistics["CCZ"],
            "max_simultaneous_polynomial_terms": max_terms}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "phase_adapter_audit.json")
    args = parser.parse_args()
    start = time.perf_counter()
    cases = {}
    options = [("phase32", {}), ("phase32_zero", {"zero_phase": True}),
               ("phase62_quantum", {"quantum": True}), ("phase33", {}),
               ("phase63_quantum", {"quantum": True}), ("phase34_public", {}),
               ("phase64_quantum_public", {"quantum": True}),
               ("phase32_classical_inputs", {"classical_inputs": True}),
               ("phase32_classical_inputs_zero", {"classical_inputs": True, "zero_mask_input": True})]
    sources = {}
    for name, settings in options:
        path = ARTIFACTS / (name + ".kmx")
        raw = path.read_bytes()
        sources[name] = raw
        result = run(raw.decode(), **{"quantum": False, **settings})
        result["sha256"] = hashlib.sha256(raw).hexdigest()
        cases[name] = result
        print(name, result["toffoli_like"], "PASS", flush=True)
    broken = [
        ("deterministic_phase", "phase32", "\nZ q0\n", False),
        ("input_restoration", "phase32", "\nX q0\n", False),
        ("dirty_workspace", "phase32", "\nX q32\n", False),
        ("coefficient_sensitive_phase", "phase62_quantum", "\nCZ q0 q12\n", True),
        ("record_sensitive_phase", "phase62_quantum", "\nZ q0 if b0\n", True),
    ]
    refused = []
    for label, base, mutation, quantum in broken:
        try:
            run(sources[base].decode() + mutation, quantum=quantum)
        except AssertionError:
            refused.append(label)
        else:
            raise AssertionError("Accepted deliberate corruption " + label)
    for name, raw in sources.items():
        if (ARTIFACTS / (name + ".kmx")).read_bytes() != raw:
            raise RuntimeError("Circuit changed during independent audit")
    report = {"status": "PASS_INDEPENDENT_SYMBOLIC_PHASE_ADAPTER_AUDIT",
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "field_polynomial": hex(FIELD_POLYNOMIAL),
              "field_inverse_method": "polynomial extended Euclidean algorithm; each nonzero product checked",
              "field_inverse_table_sha256": hashlib.sha256(b"".join(x.to_bytes(2, "little") for x in INV)).hexdigest(),
              "cases": cases, "deliberate_corruptions_refused": refused,
              "elapsed_seconds": time.perf_counter() - start,
              "scope": "Exact serialized component semantics on every basis input and raw record branch, including coherent phases. Not a full decoder or official competition verifier result. No generator/upstream/other checker imported."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(report["status"])


if __name__ == "__main__":
    main()
