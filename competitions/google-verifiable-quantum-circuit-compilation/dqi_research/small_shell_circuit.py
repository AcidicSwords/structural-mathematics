"""Compile the complete GF(8), t=3 shell transfer with its coherent two-bit selector."""

import argparse
from hashlib import sha256
from io import BytesIO
from itertools import combinations, product
import json
from pathlib import Path

import kickmix as km
import numpy as np
from shell_translation import Field, moments

F = Field(3, 0b1011)
T = 3
MASK_BITS = 21


def packed(words):
    return sum(int(v) << (3 * i) for i, v in enumerate(words))


def bits(values, n):
    a = np.array(values, dtype=np.uint32)
    return ((a[None, :] >> np.arange(n, dtype=np.uint32)[:, None]) & 1).astype(bool)


def oracle():
    table = {}
    for w in range(T + 1):
        for sites in combinations(range(7), w):
            for amps in product(range(1, 8), repeat=w):
                e = {int(F.exp[x]): a for x, a in zip(sites, amps, strict=True)}
                address = packed(moments(F, e, 6))
                payload = sum(a << (3 * x) for x, a in zip(sites, amps, strict=True))
                assert address not in table
                table[address] = (payload, w)
    return table


class Builder:
    def __init__(self):
        self.width = 18
        self.lines = []

    def alloc(self, n=1):
        start = self.width
        self.width += n
        return list(range(start, self.width))

    def add(self, *lines):
        self.lines.extend(lines)

    def copy_parity(self, word, parity, target):
        for i, q in enumerate(word):
            if parity >> i & 1:
                self.add(f"CX q{q} q{target}")

    def binary_product(self, x, y, out, temp):
        # Trace interpolation on the seven nonzero GF(8) points.
        for j in range(7):
            mult = int(F.exp[j])
            parity = sum(F.trace(F.multiply(mult, 1 << i)) << i for i in range(3))
            value = int(F.exp[-2 * j % 7])
            targets = [q for i, q in enumerate(out) if value >> i & 1]
            before = len(self.lines)
            self.copy_parity(x, parity, temp[0])
            self.copy_parity(y, parity, temp[1])
            for q in targets[1:]:
                self.add(f"CX q{targets[0]} q{q}")
            prep = self.lines[before:]
            self.add(f"CCX q{temp[0]} q{temp[1]} q{targets[0]}", *reversed(prep))

    def linear(self, x, out, fn):
        for i, q in enumerate(x):
            val = int(fn(1 << i))
            for j, z in enumerate(out):
                if val >> j & 1:
                    self.add(f"CX q{q} q{z}")

    def zero_flag(self, wires):
        # Store intermediate conjunctions for reversible cleanup.
        for q in wires:
            self.add(f"X q{q}")
        parent = wires[0]
        for q in wires[1:]:
            target = self.alloc()[0]
            self.add(f"CCX q{parent} q{q} q{target}")
            parent = target
        for q in wires:
            self.add(f"X q{q}")
        return parent

    def decoder(self, word):
        flags = self.alloc()
        self.add(f"X q{flags[0]}")
        for level, wire in enumerate(word):
            extra = self.alloc(len(flags))
            for old, new in zip(flags, extra, strict=True):
                if level:
                    self.add(f"CCX q{old} q{wire} q{new}")
                else:
                    self.add(f"CX q{wire} q{new}")
                self.add(f"CX q{new} q{old}")
            flags += extra
        return flags


def compile_oracle(table):
    b = Builder()
    s = [list(range(3 * i, 3 * i + 3)) for i in range(6)]
    groups = [(0, 1), (2, 3)]
    shifts = [moments(F, {int(F.exp[i]): 1 for i in g}, 6) for g in groups]
    temp = b.alloc(2)
    minors = [b.alloc(3) for _ in range(3)]
    # The 3x2 Hankel matrix of the first four moments has rank >=2 precisely
    # when a minor is nonzero. Two square terms are binary linear.
    entries = [[(0, 2), (1, 1)], [(0, 3), (1, 2)], [(1, 3), (2, 2)]]
    for out, pairs in zip(minors, entries, strict=True):
        for i, j in pairs:
            if i == j:
                b.linear(s[i], out, lambda v: F.multiply(v, v))
            else:
                b.binary_product(s[i], s[j], out, temp)
    flat = sum(minors, [])
    cold = b.zero_flag(flat)
    delta = shifts[0]
    for out, pairs in zip(minors, entries, strict=True):
        for i, j in pairs:
            b.linear(s[i], out, lambda v: F.multiply(v, delta[j]))
            b.linear(s[j], out, lambda v: F.multiply(v, delta[i]))
            const = int(F.multiply(delta[i], delta[j]))
            for k, v in enumerate(out):
                if const >> k & 1:
                    b.add(f"X q{v}")
    after = b.zero_flag(flat)
    second = b.alloc()[0]
    b.add(f"CCX q{cold} q{after} q{second}", f"CX q{second} q{cold}")
    controls = [cold, second]
    selector = list(b.lines)
    before = len(b.lines)
    for flag, shift in zip(controls, shifts, strict=True):
        for j in range(18):
            if packed(shift) >> j & 1:
                b.add(f"CX q{flag} q{j}")
    translate = b.lines[before:]
    before = len(b.lines)
    lo = b.decoder(range(9))
    hi = b.decoder(range(9, 18))
    address = b.lines[before:]
    for syndrome, (payload, w) in table.items():
        if w < 2:
            continue
        for j in range(MASK_BITS):
            if payload >> j & 1:
                b.add(f"CZ q{lo[syndrome & 511]} q{hi[syndrome >> 9]} if b{j}")
    b.add(*reversed(address), *reversed(translate))
    for flag, group in zip(controls, groups, strict=True):
        for site in group:
            b.add(f"Z q{flag} if b{3 * site}")
    b.add(*reversed(selector))
    stream = BytesIO()
    km.Circuit("\n".join(b.lines)).to_file(stream, format="kmb")
    raw = stream.getvalue()
    return (
        km.Circuit.from_file(BytesIO(raw), format="kmb"),
        sha256(raw).hexdigest(),
        dict(
            qubits=b.width,
            serialized_ops=len(b.lines),
            paid=sum(x.startswith("CCX ") for x in b.lines),
            selector_forward_paid=sum(x.startswith("CCX ") for x in selector),
        ),
    )


def verify():
    table = oracle()
    circuit, digest, resources = compile_oracle(table)
    q = km.array([km.q(i) for i in range(18)])
    work = km.array([km.q(i) for i in range(18, circuit.num_qubits)])
    b = km.array([km.b(i) for i in range(MASK_BITS)])
    rows = list(table)
    payloads = np.array([table[x][0] for x in rows], dtype=np.uint32)
    shots = 0
    for start in range(0, len(rows), 512):
        subset = rows[start : start + 512]
        initial = bits(subset, 18)
        expected = bits(payloads[start : start + len(subset)], MASK_BITS)
        for j in range(MASK_BITS):
            sim = km.Simulator(len(subset), counting_operations=False)
            masks = np.zeros((MASK_BITS, len(subset)), dtype=bool)
            masks[j] = 1
            sim.write_across_shots(q, initial)
            sim.write_across_shots(b, masks)
            sim.do(circuit)
            assert np.array_equal(sim.read_across_shots(q), initial)
            assert not sim.read_across_shots(work).any()
            assert np.array_equal(sim.read_across_shots(b), masks)
            assert np.array_equal(sim.read_phase_flipped_across_shots(), expected[j])
            shots += len(subset)
    return dict(
        kmb_sha256=digest,
        resources=resources,
        valid_errors=len(table),
        shell_entries=sum(w >= 2 for _, w in table.values()),
        native_input_basis_mask_pairs=shots,
        free_external_labels=0,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    if args.output.exists():
        raise ValueError("Use a fresh result")
    result = verify()
    with args.output.open("x", encoding="utf-8", newline="\n") as fp:
        json.dump(result, fp, indent=2)
        fp.write("\n")
    print(result)
