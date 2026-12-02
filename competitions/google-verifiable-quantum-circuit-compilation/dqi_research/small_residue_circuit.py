"""Native GF(8) demonstration of the split residue phase on the complete degree-two input domain."""

import json
import numpy as np
import kickmix as km

from residue_observer import Field

FIELD = Field(3, 0b1011)
DEGREE = 3
ORDER = 8
LOCATOR_DEGREE = 2
ZERO = None
ONE = -1
CONSTANT_WORD = [ONE, ZERO, ZERO]
WORDS = ORDER - 1


def wire_monomial(a, b):
    if a is ZERO or b is ZERO:
        return None
    return tuple(sorted({q for q in (a, b) if q != ONE}))


def product_rows(pairs):
    """The ANF of each output bit, including Boolean square and duplicate cancellation."""
    rows = [set() for _ in range(DEGREE)]
    for left, right in pairs:
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                monomial = wire_monomial(a, b)
                if monomial is None:
                    continue
                product = int(FIELD.multiply(1 << i, 1 << j))
                for k, row in enumerate(rows):
                    if product >> k & 1:
                        row.symmetric_difference_update({monomial})
    return rows


class Builder:
    def __init__(self):
        self.lines = []
        self.next_wire = 2 * DEGREE * LOCATOR_DEGREE
        self.random_record = WORDS * DEGREE
        self.final_contraction_gates = 0

    def allocate_word(self):
        indices = list(range(self.next_wire, self.next_wire + DEGREE))
        self.next_wire += DEGREE
        return indices

    def write(self, target, rows):
        for q, row in zip(target, rows, strict=True):
            for monomial in sorted(row):
                controls = " ".join(f"q{k}" for k in (*monomial, q))
                self.lines.append("C" * len(monomial) + "X " + controls)

    def erase(self, target, rows):
        for q, row in zip(target, rows, strict=True):
            self.lines.append(f"HMR q{q} b{self.random_record}")
            for monomial in sorted(row):
                gate = {0: "NEG", 1: "Z", 2: "CZ"}[len(monomial)]
                operands = "".join(f" q{k}" for k in monomial)
                self.lines.append(f"{gate}{operands} if b{self.random_record}")

    def phase(self, low, high, mask_word):
        for i, a in enumerate(low):
            for j, b in enumerate(high):
                if b is ZERO:
                    continue
                value = int(FIELD.multiply(1 << i, FIELD.frobenius(1 << j, 2)))
                for bit in range(DEGREE):
                    if FIELD.trace(FIELD.multiply(value, 1 << bit)):
                        gate = f"Z q{a}" if b == ONE else f"CZ q{a} q{b}"
                        self.lines.append(f"{gate} if b{mask_word * DEGREE + bit}")
                        self.final_contraction_gates += 1


def build():
    b = Builder()
    a = [list(range(3)), list(range(3, 6))]
    denominator = [CONSTANT_WORD, list(range(6, 9)), list(range(9, 12))]
    reciprocal = [CONSTANT_WORD, denominator[1]]
    cleanup = []
    for k in range(2, 4):
        pairs = [(denominator[d], reciprocal[k - d]) for d in range(1, min(2, k) + 1)]
        rows = product_rows(pairs)
        word = b.allocate_word()
        b.write(word, rows)
        reciprocal.append(word)
        cleanup.append((word, rows))

    low = b.allocate_word()
    for i in range(4):
        pairs = [(a[j], denominator[i - j]) for j in range(2) if 0 <= i - j <= 2]
        rows = product_rows(pairs)
        b.write(low, rows)
        for j, high in enumerate(reciprocal):
            if i + 2 * j < WORDS:
                b.phase(low, high, i + 2 * j)
        b.erase(low, rows)
    for word, rows in reversed(cleanup):
        b.erase(word, rows)
    return km.Circuit("\n".join(b.lines)), b.final_contraction_gates


def verify():
    circuit, phase_gates = build()
    inputs = np.arange(1 << 12, dtype=np.uint16)
    vals = [(inputs >> (3 * j)) & 7 for j in range(4)]
    a0, a1, b1, b2 = vals
    # Independent long-division coefficients of (a0+a1*T)/(1+b1*T+b2*T^2).
    series = [a0, a1 ^ FIELD.multiply(b1, a0)]
    for _ in range(2, WORDS):
        series.append(FIELD.multiply(b1, series[-1]) ^ FIELD.multiply(b2, series[-2]))
    masks = [0] + [1 << i for i in range(WORDS * DEGREE)]
    rng = np.random.default_rng(417054)
    masks += [int(w) for w in rng.integers(0, 1 << (WORDS * DEGREE), size=8)]
    for index, mask in enumerate(masks):
        sim = km.Simulator(len(inputs), seed=8173 + index)
        sim.use_same_registers_as(circuit)
        for i in range(12):
            sim.write_across_shots(km.q(i), (inputs >> i & 1).astype(bool))
        for i in range(WORDS * DEGREE):
            sim.write_across_shots(km.b(i), np.full(len(inputs), bool(mask >> i & 1), dtype=bool))
        sim.do(circuit)
        value = np.zeros(len(inputs), np.uint16)
        for j, term in enumerate(series):
            value ^= FIELD.multiply(term, mask >> (3 * j) & 7)
        expected = np.zeros(len(inputs), np.uint16)
        for j in range(DEGREE):
            expected ^= FIELD.frobenius(value, 1 << j)
        if not np.array_equal(sim.read_phase_flipped_across_shots(), expected.astype(bool)):
            raise AssertionError(f"Wrong phase at mask {mask}")
        wire_values = sim.read_across_shots([km.q(i) for i in range(circuit.num_qubits)])
        if np.any(wire_values[12:]) or any(
            not np.array_equal(wire_values[i], (inputs >> i & 1).astype(bool)) for i in range(12)
        ):
            raise AssertionError("Input restoration or workspace cleanup failed")
    return dict(field="GF(8)", locator_degree=2, input_states=len(inputs), masks=len(masks),
                trajectories=len(inputs) * len(masks), mask_basis_vectors=WORDS * DEGREE,
                instructions=len(circuit), num_qubits=circuit.num_qubits,
                static_ccx_ccz=circuit.operation_statistics().num_toffoli_like,
                final_contraction_classically_conditioned_z_or_cz=phase_gates,
                phase_errors=0, value_errors=0)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
