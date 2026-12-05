"""Reversible arithmetic selector for the 30-angle folded inverse-root readout."""

import argparse
from decimal import Decimal, localcontext
from hashlib import sha256
from io import BytesIO
from math import isqrt
from pathlib import Path
from random import Random
import json

import kickmix as km
import numpy as np
from invsqrt import verify_submission_invsqrt as host

from folded_angles import COUNT, PERIOD, STEP

K = PERIOD // STEP
C = (16 << 128) // STEP**2
MEASURE = 0


def bit(q):
    """Affine forms encode the constant at bit zero, wire q at bit q+1."""
    return 1 << (q + 1)


def emit_xor(form, dest):
    result = []
    if form & 1:
        result.append(f"X q{dest}")
    form >>= 1
    while form:
        one = form & -form
        result.append(f"CX q{one.bit_length() - 1} q{dest}")
        form ^= one
    return result


class Circuit:
    def __init__(self):
        self.lines = [f"APPEND_TO_REGISTER q{i} r0" for i in range(22)]
        self.lines.append('REGISTER r0 "x"')
        self.next = 22
        self.left, self.right = self.new(2)
        self.carries = self.new(37)

    def new(self, n=1):
        wires = list(range(self.next, self.next + n))
        self.next += n
        return wires

    def xor(self, form, target):
        self.lines.extend(emit_xor(form, target))

    def linear_phase(self, form, gate, measured=False):
        if not form:
            return
        guard = " if b0" if measured else ""
        if not form & 1 and form.bit_count() == 1:
            wire = form.bit_length() - 2
            self.lines.append(gate.replace("WIRE", f"q{wire}") + guard)
            return
        ops = emit_xor(form, self.left)
        self.lines.extend(
            [*ops, gate.replace("WIRE", f"q{self.left}") + guard, *reversed(ops)]
        )

    def product(self, a, b, target=None):
        """Accumulate a*b in a data wire, or condition its sign on an HMR result."""
        affine = None
        if a == 0 or b == 0 or a ^ b == 1:
            affine = 0
        elif a == 1 or a == b:
            affine = b
        elif b == 1:
            affine = a
        if affine is not None:
            if target is None:
                self.linear_phase(affine, "Z WIRE", True)
            else:
                self.xor(affine, target)
            return
        ops = []
        qs = []
        for f, tmp in ((a, self.left), (b, self.right)):
            if not f & 1 and f.bit_count() == 1:
                qs.append(f.bit_length() - 2)
            else:
                ops.extend(emit_xor(f, tmp))
                qs.append(tmp)
        u, v = qs
        gate = f"CZ q{u} q{v} if b0" if target is None else f"CCX q{u} q{v} q{target}"
        self.lines.extend([*ops, gate, *reversed(ops)])

    def add(self, data, operand, incoming):
        """In-place fixed-width addition. Corrected HMR releases each temporary carry."""
        assert len(data) == len(operand) and len(data) - 1 <= len(self.carries)
        carries, stored = [incoming], []
        for i in range(len(data) - 1):
            a, b, c = operand[i], bit(data[i]), carries[i]
            if a == c:
                carries.append(a)
                continue
            self.product(a ^ b, a ^ c, self.carries[i])
            self.xor(a, self.carries[i])
            carries.append(bit(self.carries[i]))
            stored.append(i)
        for w, a, c in zip(data, operand, carries, strict=True):
            self.xor(a ^ c, w)
        for i in reversed(stored):
            a, s, c = operand[i], bit(data[i]), carries[i]
            self.lines.append(f"HMR q{self.carries[i]} b{MEASURE}")
            self.linear_phase(a, "Z WIRE", True)
            self.product(a ^ c, s ^ c)

    def sign_copy(self, src, dst):
        self.xor(1 ^ bit(src), dst)

    def stages(self, pairs):
        """Non-restoring divide C by x (one incoming bit), or sqrt (two incoming bits)."""
        divide = len(pairs[0]) == 1
        rem = self.new(23 if divide else 2)
        digits = []
        history = []
        for j, group in enumerate(pairs):
            sign = rem[-1]
            self.lines.append(f"X q{sign}")
            if j:
                digits.append(sign)
            t = bit(sign)
            if divide:
                lows = self.new(1)
                self.xor(group[0], lows[0])
                prep = [(group[0], lows[0])]
            else:
                # Consume the two quotient wires directly. Undoing this root step
                # gives their original values back before division is reversed.
                assert all(f.bit_count() == 1 and not f & 1 for f in group)
                lows = [f.bit_length() - 2 for f in group]
                prep = []
            rem = [*lows, *rem[:-1]]
            if divide:
                terms = [bit(i) for i in range(22)] + [0]
            else:
                terms = [1, 1 ^ t, *(bit(w) for w in reversed(digits)), 0]
            operand = [v ^ t for v in terms]
            self.add(rem, operand, t)
            history.append((prep, sign, rem, operand))
        endbit = self.new()[0]
        self.sign_copy(rem[-1], endbit)
        return digits + [endbit], (history, rem[-1], endbit)

    def rewind(self, saved):
        history, end_sign, endbit = saved
        self.sign_copy(end_sign, endbit)
        for prep, sign, rem, operand in reversed(history):
            self.add(rem, [f ^ 1 for f in operand], 1 ^ bit(sign))
            for src, w in prep:
                self.xor(src, w)
            self.lines.append(f"X q{sign}")


class Labels:
    """Small XOR/AND program for coarse phase, rounding and folding."""

    def __init__(self, builder):
        self.b = builder
        self.products = {}
        self.erasures = []

    def mul(self, a, b):
        if not a or not b or a ^ b == 1:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        key = tuple(sorted([a, b]))
        if key not in self.products:
            w = self.b.new()[0]
            self.b.product(a, b, w)
            self.erasures.append((a, b, w))
            self.products[key] = bit(w)
        return self.products[key]

    def operand(self, g):
        # q=floor(8/sqrt(x)). All nontrivial thresholds are powers of two or one less.
        high = [0] * 22 + [1]
        for i in reversed(range(1, 22)):
            high[i] = self.mul(high[i + 1], 1 ^ bit(i))
        low = [1]
        for i in range(6):
            low.append(self.mul(low[-1], 1 ^ bit(i)))

        def power_bound(i):
            return self.mul(high[i + 1], 1 ^ self.mul(bit(i), 1 ^ low[i]))

        flags = [
            power_bound(6),
            power_bound(4),
            high[3],
            power_bound(2),
            power_bound(1),
            high[1],
            high[1],
            high[1],
        ]
        fine = 1 ^ high[19]
        half = self.mul(fine, bit(g[0]) ^ bit(g[1]))
        coarse = [half] * 3
        operand = [(2 >> i) & 1 for i in range(32)]

        def correct(forms, bits, flag):
            for i in range(len(forms)):
                if bits >> i & 1:
                    forms[i] ^= flag

        # Accumulating four times the wrapped-candidate offset directly on G
        # makes the desired index its upper 30 bits after a single addition.
        previous = 2
        for q, flag in enumerate(flags, 1):
            value = 2 + (q << 26) - 2 * q
            correct(operand, previous ^ value, flag)
            correct(coarse, q ^ (q - 1), flag)
            previous = value
        correct(operand, 2 ^ 1, fine)
        correct(operand, 1 ^ (5 - (1 << 26)), half)
        return operand, coarse

    def erase(self):
        for a, b, w in reversed(self.erasures):
            self.b.lines.append(f"HMR q{w} b0")
            self.b.product(a, b)


def compile_selector():
    b = Circuit()
    divide_bits = [(int(c),) for c in bin(C)[2:]]
    quotient, division = b.stages(divide_bits)
    assert len(quotient) % 2 == 0
    root, sqrt = b.stages(
        [
            (bit(lo), bit(hi))
            for hi, lo in zip(quotient[::2], quotient[1::2], strict=True)
        ]
    )
    labels = Labels(b)
    g = list(reversed(root))[:32]
    operand, coarse = labels.operand(g)
    b.add(g, operand, 0)
    address = [bit(w) for w in g[2:]] + coarse
    with localcontext() as ctx:
        ctx.prec = 100
        for i, form in enumerate(address[:30]):
            b.linear_phase(
                form, f"Z_POW WIRE {Decimal(STEP << i) / Decimal(1 << 63):f}"
            )
    for form, gate in zip(
        address[30:], ("Z_POW WIRE 0.25", "Z_POW WIRE 0.5", "Z WIRE"), strict=True
    ):
        b.linear_phase(form, gate)
    b.add(g, [v ^ 1 for v in operand], 1)
    labels.erase()
    b.rewind(sqrt)
    b.rewind(division)
    circuit = km.Circuit("\n".join(b.lines))
    output = BytesIO()
    circuit.to_file(output, format="kmb")
    return output.getvalue(), len(labels.erasures)


def model(x):
    g, q = isqrt(C // x), isqrt(64 // x)
    h = g - (4 * K + 2) * q
    fine = x >= (1 << 19)
    v = h + 2 - fine
    half = fine and (v >> 1) & 1
    index = ((v >> 2) + (K + 1) * half) % COUNT
    return (index * STEP + ((q - half) % 8) * PERIOD) % (1 << 64)


def full_oracle(spec):
    minimum = 1 << 64
    witness = 0
    for start in range(1, spec.max_x + 1, 65536):
        xs = np.arange(start, min(start + 65536, spec.max_x + 1), dtype=np.uint64)
        target, tol = host.reference_values(spec, xs)
        expected = np.fromiter(
            (model(int(x)) for x in xs), dtype=np.uint64, count=len(xs)
        )
        error = np.abs((expected - target).view(np.int64)).view(np.uint64)
        assert np.all(error < tol)
        margin = tol - error
        i = int(margin.argmin())
        if int(margin[i]) < minimum:
            minimum, witness = int(margin[i]), int(xs[i])
    return dict(
        inputs=spec.max_x, minimum_margin_units=minimum, minimum_margin_x=witness
    )


def run(circ, spec, xs, seed):
    xreg, work = host.validate_registers(circ, spec)
    sim = km.Simulator(len(xs), counting_operations=True, seed=seed)
    bits = host.to_bits(xs, spec.width)
    sim.write_across_shots(xreg, bits)
    sim.do(circ)
    assert np.array_equal(bits, sim.read_across_shots(xreg))
    assert not sim.read_across_shots(work).any()
    actual = np.fromiter(
        (host.half_turns_to_units(sim.read_shot_phase(i)) for i in range(len(xs))),
        dtype=np.uint64,
        count=len(xs),
    )
    expected = np.fromiter((model(int(x)) for x in xs), dtype=np.uint64, count=len(xs))
    assert np.array_equal(actual, expected), [
        (int(x), int(a), int(b))
        for x, a, b in zip(xs, actual, expected, strict=True)
        if a != b
    ][:3]
    return sim.operation_statistics().num_toffoli_like


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("receipt", type=Path)
    p.add_argument("--emit", type=Path, required=True)
    p.add_argument("--native-all", action="store_true")
    args = p.parse_args()
    if args.emit.exists() or args.receipt.exists():
        raise FileExistsError("Choose fresh paths")
    raw, bill = compile_selector()
    args.emit.write_bytes(raw)
    circ = km.Circuit.from_file(str(args.emit), format="kmb")
    spec = host.ProblemSpecInvSqrt.for_n_p(10)
    oracle = full_oracle(spec)
    rng = Random(381352)
    labels = {
        1,
        2,
        3,
        4,
        7,
        8,
        15,
        16,
        17,
        63,
        64,
        65,
        66,
        spec.max_x,
        oracle["minimum_margin_x"],
    }
    labels.update(2**i + d for i in range(1, 22) for d in (-1, 0, 1))
    labels.update(rng.sample(range(1, spec.max_x + 1), 512))
    samples = np.array(sorted(labels), dtype=np.uint64)
    paid = circ.operation_statistics().num_toffoli_like
    for seed in (381352, 381353):
        assert run(circ, spec, samples, seed) == paid * len(samples)
    full = 0
    if args.native_all:
        for i in range(1, spec.max_x + 1, 2048):
            xs = np.arange(i, min(i + 2048, spec.max_x + 1), dtype=np.uint64)
            assert run(circ, spec, xs, i) == paid * len(xs)
            full += len(xs)
    result = dict(
        kmb_sha256=sha256(raw).hexdigest(),
        host_verifier_sha256=sha256(Path(host.__file__).read_bytes()).hexdigest(),
        fine_rotations=30,
        t_gates=1,
        physical_qubits=circ.num_qubits,
        instructions=len(circ),
        executed_charged_per_input=paid,
        label_and_products=bill,
        integer_phase_oracle=oracle,
        native_directed_inputs=len(samples),
        native_directed_seeds=[381352, 381353],
        native_all_inputs=full,
    )
    with args.receipt.open("x", encoding="utf-8", newline="\n") as fp:
        json.dump(result, fp, indent=2)
        fp.write("\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
