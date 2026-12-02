"""All-record Kickmix interpreter using Boolean and Z/8 polynomial functions.

This experimental extension permits measurement-conditioned bit trajectories.
Quantum Boolean values are multilinear polynomials in fresh record variables,
with exact full-input truth-table coefficients. Record-dependent phases are
integer multilinear polynomials modulo eight quarter-half-turn units. A cap
causes refusal, never a sampling fallback. Deterministic fine-angle phases are
left to a separate source-bound phase-accuracy check.
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import importlib.metadata
import io
import itertools
import json
from pathlib import Path
import platform
import re
import sys
import time

from check_all_branches import Refused, variable_truth, first_set

SOURCE_PATH = Path(__file__)
SOURCE_BYTES = SOURCE_PATH.read_bytes()
BASE_PATH = SOURCE_PATH.with_name("check_all_branches.py")
BASE_BYTES = BASE_PATH.read_bytes()


class Engine:
    def __init__(self, domain, max_terms=2048, max_seconds=180):
        self.domain = domain
        self.max_terms = max_terms
        self.max_seconds = max_seconds
        self.started = time.perf_counter()
        self.phase = {}
        self.peak_quantum_terms = 0
        self.peak_classical_terms = 0
        self.peak_phase_terms = 0
        self.max_record_degree = 0
        self.products = 0

    def cap(self, p, classical=False):
        if len(p) > self.max_terms:
            raise Refused(f"record-polynomial term cap exceeded: {len(p)}")
        if classical:
            self.peak_classical_terms = max(self.peak_classical_terms, len(p))
        else:
            self.peak_quantum_terms = max(self.peak_quantum_terms, len(p))
        if p:
            self.max_record_degree = max(self.max_record_degree, max(m.bit_count() for m in p))
        return p

    def qxor(self, a, b):
        c = a.copy()
        for m, v in b.items():
            value = c.get(m, 0) ^ v
            if value:
                c[m] = value
            else:
                c.pop(m, None)
        return self.cap(c)

    def qmul(self, a, b):
        if a == b:
            return a
        if len(a) * len(b) > 50000:
            raise Refused("single Boolean product exceeds pair budget")
        c = {}
        for m, v in a.items():
            for n, w in b.items():
                value = v & w
                if value:
                    key = m | n
                    value ^= c.get(key, 0)
                    if value:
                        c[key] = value
                    else:
                        c.pop(key, None)
        self.products += len(a) * len(b)
        return self.cap(c)

    def cmul(self, a, b):
        if a == b:
            return a
        result = set()
        for m in a:
            for n in b:
                k = m | n
                if k in result:
                    result.remove(k)
                else:
                    result.add(k)
        return self.cap(frozenset(result), classical=True)

    def controlled(self, condition, quantum):
        if condition == frozenset({0}):
            return quantum
        result = {}
        for m in condition:
            for n, value in quantum.items():
                key = m | n
                value ^= result.get(key, 0)
                if value:
                    result[key] = value
                else:
                    result.pop(key, None)
        return self.cap(result)

    def add_coefficient(self, monomial, mask, amount):
        # The constant record monomial is the deterministic phase phi(x).
        if monomial == 0 or not mask or amount % 8 == 0:
            return
        bits = list(self.phase.get(monomial, (0, 0, 0)))
        amount %= 8
        for bit in range(3):
            if not (amount >> bit & 1):
                continue
            carry = mask
            for higher in range(bit, 3):
                previous = bits[higher]
                bits[higher] ^= carry
                carry &= previous
        if any(bits):
            self.phase[monomial] = tuple(bits)
        else:
            self.phase.pop(monomial, None)
        self.peak_phase_terms = max(self.peak_phase_terms, len(self.phase))
        self.max_record_degree = max(self.max_record_degree, monomial.bit_count())
        if len(self.phase) > self.max_terms:
            raise Refused("phase-polynomial term cap exceeded")

    def add_phase(self, boolean, amount):
        """Lift an F2 parity expression exactly to Z/8, then add amount times it.

        XOR(t_i) = sum(t_i) - 2 sum(t_i*t_j) + 4 sum(t_i*t_j*t_k)
        modulo eight. Products of four terms have coefficient divisible by8.
        Terms themselves may contain arbitrary record monomials and x masks.
        """
        amount %= 8
        terms = list(boolean.items())
        for monomial, mask in terms:
            self.add_coefficient(monomial, mask, amount)
        if amount % 4:
            for (m, v), (n, w) in itertools.combinations(terms, 2):
                self.add_coefficient(m | n, v & w, -2 * amount)
        if amount % 2:
            if len(terms) > 100:
                raise Refused("cubic parity-lift term cap exceeded")
            for (m, v), (n, w), (k, z) in itertools.combinations(terms, 3):
                self.add_coefficient(m | n | k, v & w & z, 4 * amount)


def analyze(canonical_text, *, qubit_count, bit_count, input_qubits,
            minimum, maximum, max_terms=2048, max_seconds=180):
    if not 0 <= minimum <= maximum < 1 << len(input_qubits):
        raise Refused("invalid or empty input domain")
    if len(set(input_qubits)) != len(input_qubits):
        raise Refused("duplicate input wires")
    domain = ((1 << (maximum + 1)) - 1) ^ ((1 << minimum) - 1)
    e = Engine(domain, max_terms, max_seconds)
    quantum = [{} for _ in range(qubit_count)]
    original = {}
    for i, q in enumerate(input_qubits):
        value = variable_truth(i, maximum + 1) & domain
        original[q] = {0: value} if value else {}
        quantum[q] = original[q]
    classical = [frozenset() for _ in range(bit_count)]
    one = frozenset({0})
    active = one
    stack = []
    outcomes = 0
    resets = 0
    counts = Counter()

    def wire(token, prefix, bound):
        if not re.fullmatch(prefix + r"[0-9]+", token):
            raise Refused(f"invalid {prefix} wire")
        value = int(token[1:])
        if value >= bound:
            raise Refused("wire out of range")
        return value

    for line_no, line in enumerate(canonical_text.splitlines(), 1):
        if line_no % 256 == 0 and time.perf_counter() - e.started > max_seconds:
            raise Refused(f"execution budget exhausted at line {line_no}")
        t = line.split()
        if not t:
            continue
        op, args = t[0], t[1:]
        counts[op] += 1
        if op in {"REGISTER", "APPEND_TO_REGISTER", "INFO_TAG"}:
            continue
        local = one
        if "if" in args:
            i = args.index("if")
            if i != len(args) - 2:
                raise Refused("malformed condition")
            local = classical[wire(args[-1], "b", bit_count)]
            args = args[:i]
        if op == "PUSH_CONDITION":
            if args:
                raise Refused("push arity")
            stack.append(active)
            active = e.cmul(active, local)
            continue
        if op == "POP_CONDITION":
            if args or "if" in t or not stack:
                raise Refused("pop arity or balance")
            active = stack.pop()
            continue
        condition = e.cmul(active, local)
        if op in {"BIT_STORE0", "BIT_STORE1", "BIT_INVERT"}:
            if len(args) != 1:
                raise Refused("classical arity")
            b = wire(args[0], "b", bit_count)
            if op == "BIT_INVERT":
                classical[b] ^= condition
            elif op == "BIT_STORE0":
                classical[b] = e.cmul(classical[b], one ^ condition)
            else:
                classical[b] ^= e.cmul(one ^ classical[b], condition)
            e.cap(classical[b], classical=True)
            continue
        if op in {"Z", "CZ", "CCZ", "NEG", "Z_POW"}:
            arity = {"Z": 1, "CZ": 2, "CCZ": 3, "NEG": 0, "Z_POW": 2}[op]
            if len(args) != arity:
                raise Refused("phase arity")
            qargs = args[:1] if op == "Z_POW" else args
            value = {0: domain}
            for arg in qargs:
                value = e.qmul(value, quantum[wire(arg, "q", qubit_count)])
            value = e.controlled(condition, value)
            angle = Fraction(args[1]) if op == "Z_POW" else Fraction(1)
            if not any(m for m in value):
                continue  # deterministic phase is separately checked
            amount = 4 * angle
            if amount.denominator != 1:
                raise Refused(f"line {line_no}: record-dependent fine angle outside Z/8 fragment")
            e.add_phase(value, int(amount))
            continue
        arities = {"X": 1, "CX": 2, "CCX": 3, "SWAP": 2,
                   "CSWAP": 3, "HMR": 2, "R": 1}
        if op not in arities or len(args) != arities[op]:
            raise Refused(f"unsupported opcode/arity at line {line_no}: {op}")
        qs = [wire(a, "q", qubit_count) for a in (args[:-1] if op == "HMR" else args)]
        if len(set(qs)) != len(qs):
            raise Refused("aliased quantum operands")
        if op == "X":
            quantum[qs[0]] = e.qxor(quantum[qs[0]], {m: domain for m in condition})
        elif op == "CX":
            quantum[qs[1]] = e.qxor(quantum[qs[1]], e.controlled(condition, quantum[qs[0]]))
        elif op == "CCX":
            change = e.controlled(condition, e.qmul(quantum[qs[0]], quantum[qs[1]]))
            quantum[qs[2]] = e.qxor(quantum[qs[2]], change)
        elif op in {"SWAP", "CSWAP"}:
            a, b = qs[-2:]
            change = e.qxor(quantum[a], quantum[b])
            if op == "CSWAP":
                change = e.qmul(change, quantum[qs[0]])
            change = e.controlled(condition, change)
            quantum[a] = e.qxor(quantum[a], change)
            quantum[b] = e.qxor(quantum[b], change)
        elif op == "R":
            resets += 1
            if e.controlled(condition, quantum[qs[0]]):
                raise Refused(f"dirty reset at line {line_no}")
        elif op == "HMR":
            b = wire(args[-1], "b", bit_count)
            fresh = 1 << outcomes
            outcomes += 1
            erased = e.controlled(condition, quantum[qs[0]])
            sign = {m | fresh: value for m, value in erased.items()}
            e.add_phase(sign, 4)
            quantum[qs[0]] = e.qxor(quantum[qs[0]], erased)
            classical[b] = e.cmul(classical[b], one ^ condition) ^ e.cmul(frozenset({fresh}), condition)
            e.cap(classical[b], classical=True)
    if stack:
        raise Refused("unclosed condition stack")
    for q in range(qubit_count):
        expected = original.get(q, {})
        if quantum[q] != expected:
            residual = e.qxor(quantum[q], expected)
            m, mask = next(iter(residual.items()))
            raise Refused(f"quantum output mismatch q{q}, record-monomial={hex(m)}, x={first_set(mask)}")
    if e.phase:
        m, masks = next(iter(e.phase.items()))
        raise Refused(f"record phase remains, monomial={hex(m)}, x={first_set(masks[0] | masks[1] | masks[2])}")
    return {"status": "PASS_EXACT_RECORD_POLYNOMIALS", "minimum_x": minimum,
            "maximum_x": maximum, "input_count": maximum - minimum + 1,
            "domain_exhaustive": True, "measurement_outcomes_exhaustive": True,
            "symbolic_fresh_hmr_variables": outcomes,
            "record_space": f"2^{outcomes} padded raw outcome assignments",
            "conditional_measurements": True,
            "clean_resets": resets, "input_restored": True, "scratch_clean": True,
            "measurement_dependent_phase_coefficients": 0,
            "phase_ring": "Z/8 in quarter-half-turn units; deterministic fine-angle phase separate",
            "phase_accuracy_checked": False, "official_verifier": False,
            "peak_quantum_terms_per_wire": e.peak_quantum_terms,
            "peak_classical_terms_per_bit": e.peak_classical_terms,
            "peak_phase_monomials": e.peak_phase_terms,
            "largest_intermediate_record_degree": e.max_record_degree,
            "quantum_polynomial_pair_products": e.products,
            "operation_counts": dict(sorted(counts.items())),
            "seconds": time.perf_counter() - e.started,
            "scope": "Exact full-domain Boolean data and Z/8 phase-polynomial execution, including conditional data and measurements. Every final record-dependent coefficient vanishes. Fine-angle deterministic phase accuracy remains a separate same-artifact obligation."}


def check_file(path, *, minimum=1, maximum=3133452, width=22, max_terms=2048, max_seconds=180):
    import kickmix as km
    raw = Path(path).read_bytes()
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    regs = circuit.register_data
    if set(regs) != {"x"} or len(regs["x"]) != width or any(not re.fullmatch(r"q[0-9]+", str(q)) for q in regs["x"]):
        raise Refused("invalid named quantum input register")
    canonical = str(circuit)
    result = analyze(canonical, qubit_count=circuit.num_qubits,
                     bit_count=circuit.num_bits,
                     input_qubits=[int(str(q)[1:]) for q in regs["x"]],
                     minimum=minimum, maximum=maximum,
                     max_terms=max_terms, max_seconds=max_seconds)
    if Path(path).read_bytes() != raw or SOURCE_PATH.read_bytes() != SOURCE_BYTES or BASE_PATH.read_bytes() != BASE_BYTES:
        raise Refused("input or checker source changed during execution")
    result.update({"circuit_sha256": hashlib.sha256(raw).hexdigest(),
                   "canonical_text_sha256": hashlib.sha256(canonical.encode()).hexdigest(),
                   "checker_sha256": hashlib.sha256(SOURCE_BYTES).hexdigest(),
                   "base_helper_sha256": hashlib.sha256(BASE_BYTES).hexdigest(),
                   "kickmix_version": importlib.metadata.version("kickmix"),
                   "kickmix_module_sha256": hashlib.sha256(Path(km.__file__).read_bytes()).hexdigest(),
                   "python": sys.version, "platform": platform.platform()})
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    for protected in (args.circuit, SOURCE_PATH, BASE_PATH):
        if args.output.resolve() == protected.resolve() or args.output.exists() and args.output.samefile(protected):
            parser.error("output aliases an input")
    report = check_file(args.circuit)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ["status", "input_count", "symbolic_fresh_hmr_variables", "peak_quantum_terms_per_wire", "peak_phase_monomials", "largest_intermediate_record_degree", "seconds"]}, indent=2))
