"""Measure affine and quadratic spans on every reachable ANGLE address and traversal."""

import argparse
import hashlib
import io
from itertools import combinations
import json
from pathlib import Path
import zipfile

import numpy as np


class Span:
    """A row echelon basis for packed GF(2) truth columns."""

    def __init__(self, values=()):
        self.rows = {}
        for value in values:
            self.add(value)

    def add(self, value):
        while value:
            pivot = value.bit_length()
            if pivot not in self.rows:
                self.rows[pivot] = value
                return True
            value ^= self.rows[pivot]
        return False

    def project_mod(self, value):
        for pivot in sorted(self.rows, reverse=True):
            if value >> (pivot - 1) & 1:
                value ^= self.rows[pivot]
        return value


def quadratic_envelope(inputs, outputs):
    """Close under the intersection of the quadratic span with the output span."""
    current = Span(inputs)
    envelope = Span(inputs + outputs)
    dimensions = [len(current.rows)]
    while len(current.rows) < len(envelope.rows):
        residuals = {}
        for left, right in combinations(list(current.rows.values()), 2):
            original = left & right
            residual = envelope.project_mod(original)
            while residual:
                pivot = residual.bit_length()
                if pivot not in residuals:
                    residuals[pivot] = (residual, original)
                    break
                prepared, preimage = residuals[pivot]
                residual ^= prepared
                original ^= preimage
            if not residual:
                current.add(original)
        if len(current.rows) == dimensions[-1]:
            break
        dimensions.append(len(current.rows))
    return dimensions, len(envelope.rows)


def pack(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")


def test_relaxation():
    """The span of two products may carry a target no single product reaches."""
    addresses = np.arange(16)
    x = [pack((addresses >> i) & 1) for i in range(4)]
    inputs = x + [(1 << len(addresses)) - 1]
    target = (x[0] & x[1]) ^ (x[2] & x[3])
    steps, dimension = quadratic_envelope(inputs, [target])
    if steps != [5, 6] or dimension != 6:
        raise ValueError("The quadratic relaxation missed the two-product sum")
    affine = [0]
    for bit in inputs:
        affine += [v ^ bit for v in affine]
    space = Span(inputs)
    if any(
        space.project_mod((a & b) ^ target) == 0 for a, b in combinations(affine, 2)
    ):
        raise ValueError("Unexpected one-product solution to the four-bit example")


def simulate(operations, address, incoming, bits, width):
    selection = [pack((address >> j) & 1) for j in range(bits)]
    values = selection + list(incoming) + [0] * (width - bits - len(incoming))
    ones = (1 << len(address)) - 1
    products = []
    for name, q in operations:
        if name == "CCX":
            left, right, dest = q
            term = values[left] & values[right]
            products.append(term)
            values[dest] ^= term
        elif name == "CX":
            left, dest = q
            values[dest] ^= values[left]
        elif name == "X":
            values[q[0]] ^= ones
        elif name == "HMR":
            values[q[0]] = 0
    if values[:bits] != selection or any(values[bits + len(incoming) :]):
        raise ValueError("Selection or clean-workspace boundary failed")
    return (
        values[bits : bits + len(incoming)],
        products,
        selection + list(incoming) + [ones],
    )


def native_ops(raw):
    registers = {}
    labels = {}
    operations = []
    for line in raw.decode().splitlines():
        op, *args = line.split()
        if op == "REGISTER":
            labels[args[0]] = args[1].strip('"')
        elif op == "APPEND_TO_REGISTER":
            registers.setdefault(args[1], []).append(int(args[0][1:]))
        elif op in {"X", "CX", "CCX", "HMR"}:
            if "if" in args:
                raise ValueError("Expected fixed value schedule in this portfolio")
            operations.append(
                (op, [int(arg[1:]) for arg in args if arg.startswith("q")])
            )
        elif op not in {"Z", "CZ"}:
            raise ValueError(f"Unsupported operation {op}")
    layout = {labels[key]: value for key, value in registers.items()}
    if layout.pop("selection") != list(range(11)):
        raise ValueError("Unexpected selection register")
    if layout != {f"word_{j}": list(range(11 + 7 * j, 18 + 7 * j)) for j in range(5)}:
        raise ValueError("Unexpected word register layout")
    return operations


def native_report(archive):
    import kickmix

    test_relaxation()

    with archive.open("rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
    rows = []
    with zipfile.ZipFile(archive) as z:
        with np.load(
            io.BytesIO(z.read("dfthcsos/submission.npz")), allow_pickle=False
        ) as params:
            r, b, _ = params["W"].shape
            addresses = np.arange(params["U"].shape[-1] + r * b)
        prior = [0] * 35
        for k in range(15):
            raw = z.read(f"dfthcsos/angle_k_{k}.kmb")
            circuit = kickmix.Circuit.from_file(io.BytesIO(raw), "kmb")
            kmx = io.BytesIO()
            circuit.to_file(kmx, format="kmx")
            ops = native_ops(kmx.getvalue())
            forward, _, _ = simulate(ops, addresses, prior, 11, 128)
            # The second half of every truth column represents the reverse incoming window.
            incoming = [a | (b << len(addresses)) for a, b in zip(prior, forward)]
            expected = [b | (a << len(addresses)) for a, b in zip(prior, forward)]
            actual, products, inputs = simulate(
                ops, np.tile(addresses, 2), incoming, 11, 128
            )
            if actual != expected:
                raise ValueError(
                    f"Reachable two-direction interface differs in batch {k}"
                )
            closure, output_dim = quadratic_envelope(inputs, actual)
            history = Span(inputs + products)
            if any(history.project_mod(value) for value in actual):
                raise ValueError("An output lies outside the value-history span")
            gain = len(history.rows) - closure[0]
            if gain != len(products):
                raise ValueError(f"Dependent charged product in batch {k}")
            rows.append(
                {
                    "batch": k,
                    "kmb_sha256": hashlib.sha256(raw).hexdigest(),
                    "initial_affine_dimension": closure[0],
                    "charged_products": len(products),
                    "history_rank_increment": gain,
                    "output_rank_increment": output_dim - closure[0],
                    "quadratic_envelope_iterations": closure,
                    "output_envelope_dimension": output_dim,
                    "fixed_schedule_output_lower_bound": output_dim
                    - closure[0]
                    + int(closure[-1] < output_dim),
                }
            )
            prior = forward
    return {
        "archive_sha256": digest,
        "contexts_per_window": 2 * len(addresses),
        "windows": rows,
        "native_products": sum(r["charged_products"] for r in rows),
        "native_history_rank_increment": sum(r["history_rank_increment"] for r in rows),
        "joint_output_rank_increment": sum(r["output_rank_increment"] for r in rows),
        "output_only_fixed_schedule_lower_bound": sum(
            r["fixed_schedule_output_lower_bound"] for r in rows
        ),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("portfolio", type=Path)
    args = p.parse_args()
    print(json.dumps(native_report(args.portfolio), indent=2))
