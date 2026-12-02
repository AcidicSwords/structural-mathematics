"""Exact all-measurement-outcome check for a restricted Kickmix fragment.

Quantum basis trajectories must be independent of all classical measurement
records. Classical bits and every phase-control condition must remain affine
over F2 in fresh HMR outcomes. Arbitrary non-linear quantum Boolean arithmetic
is allowed. Every admissible basis input is evaluated in parallel as one Python
integer truth table. This is neither the official verifier nor a phase-accuracy
test: a separate check of the deterministic phase is still required.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import importlib.metadata
import io
import json
from pathlib import Path
import platform
import re
import sys
import time

SOURCE_BYTES = Path(__file__).read_bytes()


class Refused(ValueError):
    pass


def affine_and(a: int, b: int) -> int:
    """Exact Boolean conjunction, refusing a non-affine result.

Bit zero is the constant; other bits denote independent outcome variables.
Two nonzero distinct linear parts are independent over F2, so their product
has a nonzero quadratic part. Equal linear parts use l*l=l.
"""
    x, y = a & ~1, b & ~1
    if not x:
        return b if a & 1 else 0
    if not y:
        return a if b & 1 else 0
    if x == y:
        return ((a & 1) & (b & 1)) | (x if ((a ^ b) & 1) == 0 else 0)
    raise Refused("measurement-record condition has a non-affine product")


def variable_truth(bit: int, length: int) -> int:
    half = 1 << bit
    period = 2 * half
    result = ((1 << half) - 1) << half
    while period < length:
        result |= result << period
        period *= 2
    return result & ((1 << length) - 1)


def first_set(mask: int) -> int:
    return (mask & -mask).bit_length() - 1


def analyze(canonical_text: str, *, qubit_count: int, bit_count: int,
            input_qubits: list[int], minimum: int, maximum: int,
            checked_macro_handler=None) -> dict:
    if (type(minimum) is not int or type(maximum) is not int or
            not 0 <= minimum <= maximum < (1 << len(input_qubits))):
        raise Refused("invalid or empty admissible input interval")
    if not input_qubits or len(set(input_qubits)) != len(input_qubits):
        raise Refused("empty or duplicate input register")
    if any(type(q) is not int or not 0 <= q < qubit_count for q in input_qubits):
        raise Refused("invalid input register index")
    started = time.perf_counter()
    domain = ((1 << (maximum + 1)) - 1) ^ ((1 << minimum) - 1)
    qubits = [0] * qubit_count
    original = {}
    for bit, qubit in enumerate(input_qubits):
        original[qubit] = variable_truth(bit, maximum + 1) & domain
        qubits[qubit] = original[qubit]
    cbits = [0] * bit_count
    stack = []
    active = 1
    coefficients: dict[int, int] = {}
    measured = 0
    reset_count = 0
    peak_coefficients = 0
    op_counts = Counter()
    macro_reports = []
    skip_until = -1
    ignored = {"REGISTER", "APPEND_TO_REGISTER", "INFO_TAG"}

    def read_cbit(index):
        if cbits[index] is None:
            raise Refused(f"discarded macro output b{index} is read before overwrite")
        return cbits[index]

    def read_id(token: str, prefix: str, bound: int) -> int:
        if not re.fullmatch(prefix + r"[0-9]+", token):
            raise Refused(f"expected a {prefix} wire, found {token!r}")
        index = int(token[1:])
        if index >= bound:
            raise Refused(f"wire index out of range: {token}")
        return index

    def phase(control: int, mask: int) -> None:
        # The constant term belongs to the deterministic phase and is checked
        # separately. Each nonconstant coefficient must vanish exactly.
        bits = control & ~1
        while bits:
            low = bits & -bits
            symbol = low.bit_length() - 1
            value = coefficients.get(symbol, 0) ^ mask
            if value:
                coefficients[symbol] = value
            else:
                coefficients.pop(symbol, None)
            bits ^= low

    lines = canonical_text.splitlines()
    for line_no, line in enumerate(lines, 1):
        if line_no - 1 <= skip_until:
            continue
        tokens = line.split()
        if not tokens:
            continue
        op = tokens[0]
        if checked_macro_handler is not None and not stack:
            # Only the contextual wrapper supplies this callback. It invokes
            # the exact local checker itself; serialized summaries are never
            # accepted as proof. The strict command-line checker leaves it None.
            summary = checked_macro_handler(lines, line_no - 1, qubits, domain)
            if summary is not None:
                cert, sign = summary
                if cert["start_index"] != line_no - 1 or cert["end_index"] < line_no:
                    raise Refused("invalid checked macro interval")
                guard = read_cbit(cert["condition_bit"])
                phase(guard, sign)
                for b in cert["written_cbits"]:
                    cbits[b] = None
                measured += cert["fresh_outcomes"]
                skip_until = cert["end_index"]
                macro_reports.append(cert)
                for inner in lines[line_no - 1:skip_until + 1]:
                    if inner.split():
                        op_counts[inner.split()[0]] += 1
                peak_coefficients = max(peak_coefficients, len(coefficients))
                continue
        op_counts[op] += 1
        if op in ignored:
            continue
        operands = tokens[1:]
        local = 1
        if "if" in operands:
            position = operands.index("if")
            if position != len(operands) - 2:
                raise Refused(f"line {line_no}: malformed condition")
            local = read_cbit(read_id(operands[-1], "b", bit_count))
            operands = operands[:position]
        if op == "PUSH_CONDITION":
            if operands:
                raise Refused("PUSH_CONDITION has unexpected operands")
            stack.append(active)
            active = affine_and(active, local)
            continue
        if op == "POP_CONDITION":
            if operands or "if" in tokens or not stack:
                raise Refused("unbalanced or conditioned POP_CONDITION")
            active = stack.pop()
            continue
        control = affine_and(active, local)
        if op in {"BIT_STORE0", "BIT_STORE1", "BIT_INVERT"}:
            if len(operands) != 1:
                raise Refused("classical operation arity mismatch")
            b = read_id(operands[0], "b", bit_count)
            if op == "BIT_INVERT":
                cbits[b] = read_cbit(b) ^ control
            elif op == "BIT_STORE0":
                cbits[b] = 0 if control == 1 else affine_and(read_cbit(b), control ^ 1)
            else:
                cbits[b] = 1 if control == 1 else read_cbit(b) ^ affine_and(read_cbit(b) ^ 1, control)
            continue
        if op in {"Z", "CZ", "CCZ", "NEG"}:
            arity = {"Z": 1, "CZ": 2, "CCZ": 3, "NEG": 0}[op]
            if len(operands) != arity:
                raise Refused("phase operation arity mismatch")
            qs = [read_id(t, "q", qubit_count) for t in operands]
            mask = domain
            for q in qs:
                mask &= qubits[q]
            phase(control, mask)
            peak_coefficients = max(peak_coefficients, len(coefficients))
            continue
        if op == "Z_POW":
            if len(operands) != 2:
                raise Refused("Z_POW arity mismatch")
            q = read_id(operands[0], "q", qubit_count)
            exponent = Fraction(operands[1])
            if exponent.denominator == 1:
                if exponent.numerator % 2:
                    phase(control, qubits[q])
            elif control not in {0, 1}:
                raise Refused("outcome-controlled nonintegral Z_POW is outside the affine sign fragment")
            continue
        if op not in {"X", "CX", "CCX", "SWAP", "CSWAP", "R", "HMR"}:
            raise Refused(f"unsupported operation {op!r} on line {line_no}")
        if control not in {0, 1}:
            raise Refused(f"line {line_no}: quantum trajectory depends on a measurement record")
        arity = {"X": 1, "CX": 2, "CCX": 3, "SWAP": 2,
                 "CSWAP": 3, "R": 1, "HMR": 2}[op]
        if len(operands) != arity:
            raise Refused("quantum operation arity mismatch")
        qs = [read_id(t, "q", qubit_count) for t in
              (operands[:-1] if op == "HMR" else operands)]
        if len(set(qs)) != len(qs):
            raise Refused("aliased quantum gate operands are outside the checked fragment")
        b = read_id(operands[-1], "b", bit_count) if op == "HMR" else None
        if control == 0:
            continue
        if op == "X":
            qubits[qs[0]] ^= domain
        elif op == "CX":
            qubits[qs[1]] ^= qubits[qs[0]]
        elif op == "CCX":
            qubits[qs[2]] ^= qubits[qs[0]] & qubits[qs[1]]
        elif op == "SWAP":
            qubits[qs[0]], qubits[qs[1]] = qubits[qs[1]], qubits[qs[0]]
        elif op == "CSWAP":
            c, a, bq = qs
            delta = qubits[c] & (qubits[a] ^ qubits[bq])
            qubits[a] ^= delta
            qubits[bq] ^= delta
        elif op == "R":
            reset_count += 1
            if qubits[qs[0]]:
                raise Refused(f"dirty reset at line {line_no}, x={first_set(qubits[qs[0]])}")
        elif op == "HMR":
            measured += 1
            if qubits[qs[0]]:
                coefficients[measured] = qubits[qs[0]]
            cbits[b] = 1 << measured
            qubits[qs[0]] = 0
            peak_coefficients = max(peak_coefficients, len(coefficients))
    if stack:
        raise Refused("unterminated condition stack")
    for q, expected in original.items():
        if qubits[q] != expected:
            raise Refused(f"input q{q} not restored at x={first_set(qubits[q] ^ expected)}")
    for q in set(range(qubit_count)) - set(input_qubits):
        if qubits[q]:
            raise Refused(f"scratch q{q} dirty at x={first_set(qubits[q])}")
    if coefficients:
        symbol = min(coefficients)
        raise Refused(f"uncancelled outcome {symbol} at x={first_set(coefficients[symbol])}")
    return {
        "status": "PASS_EXACT_ALL_MEASUREMENT_OUTCOMES",
        "minimum_x": minimum, "maximum_x": maximum,
        "input_count": maximum - minimum + 1,
        "domain_exhaustive": True, "measurement_outcomes_exhaustive": True,
        "fresh_hmr_outcomes": op_counts.get("HMR", 0),
        "fresh_symbolic_outcome_variables": measured,
        "outcome_space_size": f"2^{measured}",
        "clean_reset_occurrences": reset_count,
        "input_restored": True, "scratch_clean": True,
        "measurement_dependent_phase_coefficients": 0,
        "peak_live_phase_coefficients": peak_coefficients,
        "quantum_trajectory_record_independent": not bool(macro_reports),
        "certified_boundary_trajectory_record_independent": True,
        "phase_accuracy_checked": False,
        "official_verifier": False,
        "operation_counts": dict(sorted(op_counts.items())),
        "contextual_macros": macro_reports,
        "seconds": time.perf_counter() - started,
        "scope": ("Exact truth-table execution on the stated basis domain and symbolic affine phase cancellation for every HMR record. "
                  + ("Internal macro trajectories may depend on records; each admitted macro is checked separately and its complete live boundary is preserved. "
                     if macro_reports else "Input restoration makes each intermediate erasure injective on the reachable basis support. ")
                  + "Establishes coherent implementation of the record-independent diagonal phase, not its accuracy against inverse square root."),
    }


def check_file(path: Path, *, minimum=1, maximum=3_133_452, width=22) -> dict:
    import kickmix as km
    raw = path.read_bytes()
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    registers = circuit.register_data
    if set(registers) != {"x"} or len(registers["x"]) != width:
        raise Refused(f"expected exactly one {width}-qubit register named x")
    if any(not re.fullmatch(r"q[0-9]+", str(wire)) for wire in registers["x"]):
        raise Refused("input register x contains a non-quantum wire")
    # Canonical serialization is supplied by the same pinned parser used to
    # execute the actual binary artifact. The independent semantic interpreter
    # below consumes its complete instruction stream, not a rebuilt generator.
    canonical = str(circuit)
    input_qubits = [int(str(q)[1:]) for q in registers["x"]]
    result = analyze(canonical, qubit_count=circuit.num_qubits,
                     bit_count=circuit.num_bits, input_qubits=input_qubits,
                     minimum=minimum, maximum=maximum)
    if path.read_bytes() != raw:
        raise Refused("circuit bytes changed during verification")
    if Path(__file__).read_bytes() != SOURCE_BYTES:
        raise Refused("checker source changed during verification")
    result.update({
        "circuit_sha256": hashlib.sha256(raw).hexdigest(),
        "canonical_text_sha256": hashlib.sha256(canonical.encode()).hexdigest(),
        "checker_sha256": hashlib.sha256(SOURCE_BYTES).hexdigest(),
        "kickmix_version": importlib.metadata.version("kickmix"),
        "kickmix_module_sha256": hashlib.sha256(Path(km.__file__).read_bytes()).hexdigest(),
        "python": sys.version,
        "platform": platform.platform(),
    })
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    protected = [args.circuit, Path(__file__)]
    if any(args.output.resolve() == path.resolve() or
           args.output.exists() and args.output.samefile(path) for path in protected):
        parser.error("output aliases circuit or checker input")
    result = check_file(args.circuit)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ["status", "input_count", "fresh_hmr_outcomes",
                                           "peak_live_phase_coefficients", "seconds"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
