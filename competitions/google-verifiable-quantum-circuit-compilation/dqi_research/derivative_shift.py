"""Generate and replay a reversible derivative-quotient root scan over GF(64)."""

import json
import hashlib
from pathlib import Path
import numpy as np

BITS = 6
FIELD_SIZE = 64
DEGREE = 7


def mul(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        a <<= 1
        if a & FIELD_SIZE:
            a ^= 0x43
        b >>= 1
    return z


def power(a, n):
    value = 1
    while n:
        if n & 1:
            value = mul(value, a)
        a = mul(a, a)
        n >>= 1
    return value


def ev(row, x):
    value = 0
    for z in reversed(row):
        value = mul(value, x) ^ int(z)
    return value


class Emit:
    """Emit reversible gates. A field word is a list of little-endian wire IDs."""

    def __init__(self):
        self.gates = []
        self.width = 0

    def word(self, n=BITS):
        z = list(range(self.width, self.width + n))
        self.width += n
        return z

    def gate(self, o, *args):
        self.gates.append(o + " " + " ".join("q" + str(j) for j in args))

    def const(self, z, c):
        for j in range(BITS):
            if c >> j & 1:
                self.gate("X", z[j])

    def linear(self, z, u, images):
        for i, c in enumerate(images):
            for j in range(BITS):
                if c >> j & 1:
                    self.gate("CX", u[i], z[j])

    def product(self, z, a, b):
        for i in range(BITS):
            for h in range(BITS):
                c = mul(1 << i, 1 << h)
                for j in range(BITS):
                    if c >> j & 1:
                        self.gate("CCX", a[i], b[h], z[j])

    def div(self, v, locator, quot=False):
        """Divide by a monic locator in place, retaining eliminated words for uncomputation."""
        for j in range(len(v) - 1, DEGREE - 1, -1):
            for i in range(DEGREE):
                self.product(v[j - DEGREE + i], v[j], locator[i])
        return v[DEGREE:] if quot else v[:DEGREE]

    def evaluate(self, z, coefficients, beta, scale=1):
        """Add scale times a polynomial evaluated at a public site to an empty field word."""
        for j, u in enumerate(coefficients):
            sc = mul(power(beta, j), scale)
            self.linear(z, u, [mul(sc, 1 << i) for i in range(BITS)])


def circuit(m, control=False):
    """Prepare H, apply the public masked root phase, then reverse all preparation gates."""
    e = (FIELD_SIZE - 1 + m) // 2
    bits = bin(e)[2:]
    start = next(j for j in range(1, len(bits) + 1) if int(bits[:j], 2) >= DEGREE) - 1
    emitter = Emit()
    locator = [emitter.word() for _ in range(DEGREE)]
    numerator = [emitter.word() for _ in range(DEGREE)]
    initial_degree = int(bits[:start], 2)
    residue = [emitter.word() for _ in range(initial_degree + 1)]
    emitter.const(residue[-1], 1)
    for b in bits[start:]:
        shift = int(b)
        dividend = [emitter.word() for j in range(2 * len(residue) - 1 + shift)]
        for j, u in enumerate(residue):
            emitter.linear(
                dividend[2 * j + shift], u, [mul(1 << i, 1 << i) for i in range(BITS)]
            )
        residue = emitter.div(dividend, locator)
    dividend = [emitter.word() for j in range(max(2 * len(residue) - 1, m + 1))]
    for j, u in enumerate(residue):
        emitter.linear(dividend[2 * j], u, [mul(1 << i, 1 << i) for i in range(BITS)])
    emitter.const(dividend[m], 1)
    quotient = emitter.div(dividend, locator, quot=True)
    prep = emitter.gates.copy()
    base = emitter.width
    for x in range(1, FIELD_SIZE):
        emitter.width = base
        d = emitter.word()
        n = emitter.word()
        h = emitter.word()
        a = emitter.word()
        chain = emitter.word(BITS - 1)
        cell_start = len(emitter.gates)
        emitter.evaluate(d, locator, x)
        emitter.const(d, power(x, DEGREE) ^ 63)
        emitter.evaluate(n, numerator, x)
        emitter.evaluate(
            h, quotient, x, 1 if control else power(x, (1 - m) % (FIELD_SIZE - 1))
        )
        emitter.product(a, n, h)
        emitter.gate("CCX", d[0], d[1], chain[0])
        for j in range(2, BITS):
            emitter.gate("CCX", chain[j - 2], d[j], chain[j - 1])
        block = emitter.gates[cell_start:]
        for i in range(BITS):
            emitter.gates.append(f"CZ q{chain[-1]} q{a[i]} if b{(x - 1) * BITS + i}")
        emitter.gates.extend(reversed(block))
    emitter.gates.extend(reversed(prep))
    return emitter, dict(
        m=m,
        exponent=e,
        start=initial_degree,
        shifts=bits[start:],
        preparation_ccx=sum(z.startswith("CCX") for z in prep),
        total_ccx=sum(z.startswith("CCX") for z in emitter.gates),
    )


def verify(directory):
    """Compare native phase, input, mask and scratch against independently calculated expectations."""
    import kickmix as km

    rng = np.random.default_rng(91573)
    input_words = []
    mask_words = []
    expect = []
    weights = []
    seen = 0
    for weight in range(DEGREE + 1):
        for ii in range(19):
            sites = list(
                map(
                    int,
                    rng.choice(np.arange(1, FIELD_SIZE), size=weight, replace=False),
                )
            )
            locator = [1]
            for x in sites + [0] * (DEGREE - weight):
                old = locator
                locator = [0] * (len(old) + 1)
                for j, y in enumerate(old):
                    locator[j] ^= mul(y, x)
                    locator[j + 1] ^= y
            numerator = list(map(int, rng.integers(FIELD_SIZE, size=DEGREE)))
            mask = list(map(int, rng.integers(FIELD_SIZE, size=FIELD_SIZE - 1)))
            value = 0
            for x in sites:
                deriv = ev(
                    [locator[j] if j % 2 == 1 else 0 for j in range(1, DEGREE + 1)], x
                )
                amplitude = mul(ev(numerator, x), power(deriv, FIELD_SIZE - 2))
                value ^= (amplitude & mask[x - 1]).bit_count() % 2
            input_words.append(locator[:-1] + numerator)
            mask_words.append(mask)
            expect.append(value)
            weights.append(weight)
            seen += weight
    v = np.array(input_words)
    masks = np.array(mask_words)

    def bits(a):
        return (
            ((a[:, :, None] >> np.arange(BITS)) & 1).reshape(len(input_words), -1).T
        ).astype(bool)

    input_bits = bits(v)
    mask_bits = bits(masks)
    report = []
    for m, control in [(7, False), (9, False), (9, True)]:
        emitter, data = circuit(m, control)
        raw = ("\n".join(emitter.gates) + "\n").encode()
        path = directory / f"reduced-m{m}-{int(control)}.kmx"
        path.write_bytes(raw)
        c = km.Circuit.from_file(str(path))
        qubits = km.array([km.q(i) for i in range(c.num_qubits)])
        bits_register = km.array([km.b(i) for i in range(c.num_bits)])
        counts = []
        for seed in [17, 379]:
            sim = km.Simulator(len(input_words), counting_operations=True, seed=seed)
            sim.write_across_shots(
                km.array([km.q(i) for i in range(2 * BITS * DEGREE)]), input_bits
            )
            sim.write_across_shots(bits_register, mask_bits)
            sim.do(c)
            returned = sim.read_across_shots(qubits)
            phase = sim.read_phase_flipped_across_shots().astype(int)
            errors = phase != expect
            assert (
                not np.any(returned[2 * BITS * DEGREE :])
                and np.array_equal(returned[: 2 * BITS * DEGREE], input_bits)
                and np.array_equal(sim.read_across_shots(bits_register), mask_bits)
            )
            assert bool(np.any(errors)) == control
            counts.append(
                dict(
                    seed=seed,
                    phase_errors=int(errors.sum()),
                    value_errors=0,
                    per_weight=[
                        int(errors[np.asarray(weights) == weight].sum())
                        for weight in range(DEGREE + 1)
                    ],
                )
            )
        data.update(
            control=control,
            qubits=c.num_qubits,
            ops=len(emitter.gates),
            cases=len(input_words),
            root_amplitudes=seen,
            sha256=hashlib.sha256(raw).hexdigest(),
            runs=counts,
        )
        print(data, flush=True)
        report.append(data)
    return report


if __name__ == "__main__":
    from argparse import ArgumentParser
    from tempfile import TemporaryDirectory

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        results = verify(Path(tmp))
    with args.receipt.open("x", encoding="utf-8", newline="\n") as output:
        print(json.dumps(results, indent=2), file=output)
