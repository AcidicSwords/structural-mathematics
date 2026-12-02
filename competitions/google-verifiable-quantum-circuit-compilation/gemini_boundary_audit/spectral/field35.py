"""Exact GF(4096) 5-by-7 Fourier chart and locator feedback certificate.

This emits only a fixed, in-place CNOT coordinate transform.  It does not
compile a complete DQI phase oracle.  See README.md for the resource scope.
All field arithmetic for the construction is integer carryless arithmetic.
The independent transform check uses a separately constructed log table.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
from pathlib import Path

MODULUS = 0x1053
BITS = 12
SIZE = 35


def multiply(a: int, b: int) -> int:
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 4096:
            a ^= MODULUS
    return out


def power(a: int, n: int) -> int:
    out = 1
    while n:
        if n & 1:
            out = multiply(out, a)
        a = multiply(a, a)
        n >>= 1
    return out


def xor_sum(values):
    out = 0
    for value in values:
        out ^= int(value)
    return out


def order_mod_two(n):
    r, k = 2 % n, 1
    while r != 1:
        r = (2 * r) % n
        k += 1
    return k


def linear_matrix(size: int, root: int):
    """Binary rows of evaluation at 1,root,...,root**(size-1)."""
    rows = [0] * (BITS * size)
    for k in range(size):
        for j in range(size):
            c = power(root, j * k)
            for bit in range(BITS):
                value = multiply(c, 1 << bit)
                for outbit in range(BITS):
                    if (value >> outbit) & 1:
                        rows[BITS*k+outbit] |= 1 << (BITS*j+bit)
    return rows


def synthesize(rows):
    """Gauss-Jordan synthesis of an invertible F2 map without helpers."""
    rows = list(rows)
    gates = []
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i] >> col & 1), None)
        if pivot is None:
            raise ValueError("Singular binary coordinate map")
        if pivot != col:
            rows[pivot], rows[col] = rows[col], rows[pivot]
            gates.extend(((pivot, col), (col, pivot), (pivot, col)))
        for row in range(len(rows)):
            if row != col and (rows[row] >> col) & 1:
                rows[row] ^= rows[col]
                gates.append((col, row))
    if rows != [1 << i for i in range(len(rows))]:
        raise AssertionError("Elimination failed")
    return list(reversed(gates))


def swap_words(a, b):
    return [(BITS*a+i, BITS*b+i) for i in range(BITS)] + [
        (BITS*b+i, BITS*a+i) for i in range(BITS)] + [
        (BITS*a+i, BITS*b+i) for i in range(BITS)]


def permutation(targets):
    """Physical swaps to put original word targets[i] at position i."""
    owners = list(range(len(targets)))
    gates = []
    for i, target in enumerate(targets):
        j = owners.index(target)
        if i != j:
            gates.extend(swap_words(i, j))
            owners[i], owners[j] = owners[j], owners[i]
    return gates


def factored_transform(root):
    # Input map j=7*j1+5*j2; output map k=21*k1+15*k2 (mod35).
    input_order = [(7*i+5*j) % SIZE for i in range(5) for j in range(7)]
    output_labels = [(21*i+15*j) % SIZE for i in range(5) for j in range(7)]
    gates = permutation(input_order)
    permutation_count = len(gates)
    five = synthesize(linear_matrix(5, power(root, 7)))
    seven = synthesize(linear_matrix(7, power(root, 5)))
    for j in range(7):
        wires = [BITS*(7*i+j)+b for i in range(5) for b in range(BITS)]
        gates.extend((wires[c], wires[t]) for c, t in five)
    for i in range(5):
        wires = [BITS*(7*i+j)+b for j in range(7) for b in range(BITS)]
        gates.extend((wires[c], wires[t]) for c, t in seven)
    end = permutation([output_labels.index(i) for i in range(SIZE)])
    gates.extend(end)
    return gates, dict(length5_CX=len(five), length7_CX=len(seven),
                       permutations_CX=permutation_count+len(end))


def gate_rows(gates, width=SIZE*BITS):
    rows = [1 << i for i in range(width)]
    for c, t in gates:
        if c == t or not (0 <= c < width and 0 <= t < width):
            raise ValueError("Invalid CNOT")
        rows[t] ^= rows[c]
    return rows


def apply(rows, value):
    return sum(((row & value).bit_count() & 1) << i for i, row in enumerate(rows))


def pack(words):
    return sum(int(x) << (BITS*i) for i, x in enumerate(words))


def unpack(value):
    return [(value >> (BITS*i)) & 4095 for i in range(SIZE)]


def companion(coefficients, vector):
    """Multiply by X modulo X**35+sum coefficients[i]*X**i."""
    tail = vector[-1]
    return [multiply(coefficients[i], tail) ^ (vector[i-1] if i else 0)
            for i in range(SIZE)]


def evaluate(coefficients, x):
    value = 0
    for c in reversed(coefficients):
        value = multiply(value, x) ^ int(c)
    return value


def reference_transform(words, root, exp, log):
    def mul(a, b):
        return 0 if a == 0 or b == 0 else exp[(log[a]+log[b]) % 4095]
    roots = [exp[(log[root]*k) % 4095] for k in range(SIZE)]
    return [xor_sum(mul(int(c), exp[(log[x]*j) % 4095])
                    for j, c in enumerate(words)) for x in roots]


def source_cases(competition, capture):
    import numpy as np
    binding_path = competition / "dqi_research/native_numerator_binding.npz"
    mask_path = competition / "observer_compilation/dqi/native_mask_coefficients.npz"
    expected = {
        binding_path: "51ef7b6b90ac1189c8aecf9fa2e54fff1e1d0592e8feacdd53d1f9c89faa80e2",
        mask_path: "bf6f36fa11be580942853f490aa59645679d6da255e1640237cb0da9bb1ef3d8",
        capture: "7b5985078112399e5253a942456b5e7b2ec941b85eda0e5e954f088a5c4105c7",
    }
    for path, digest in expected.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Native source binding mismatch: {path.name}")
    binding = np.load(binding_path, allow_pickle=False)
    raw = np.frombuffer(capture.read_bytes(), np.uint8).reshape(900, 192)
    bits = np.unpackbits(raw, axis=1, bitorder="little").T.astype(bool)
    values = np.broadcast_to(binding["offset"], (1536, 70)).copy()
    for wire, row in enumerate(binding["wire_coefficients"]):
        values[bits[:, wire]] ^= row
    cases = [(f"native-{shot}", list(map(int, values[shot, :35])),
              list(map(int, values[shot, 35:]))) for shot in (0, 1, 2, 3, 64, 127, 511, 1535)]
    return cases, dict(source_hashes={p.name: h for p, h in expected.items()},
                       native_shots=8)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--circuit", type=Path, required=True)
    parser.add_argument("--competition", type=Path)
    parser.add_argument("--capture", type=Path)
    args = parser.parse_args()
    if args.receipt.exists() or args.circuit.exists():
        raise FileExistsError("Refusing to overwrite retained evidence")
    if bool(args.competition) != bool(args.capture):
        raise ValueError("Both native competition and capture paths are required together")

    # Independently establish the primitive field cycle by repeated x action.
    exp, log, value = [], [-1]*4096, 1
    for i in range(4095):
        assert value and log[value] == -1
        exp.append(value)
        log[value] = i
        value <<= 1
        if value & 4096:
            value ^= MODULUS
    assert value == 1 and all(x >= 0 for x in log[1:])
    root = power(2, 4095//SIZE)
    assert power(root, 35) == 1 and power(root, 5) != 1 and power(root, 7) != 1
    assert (order_mod_two(5), order_mod_two(7), order_mod_two(35)) == (4, 3, 12)
    assert power(power(root, 7), 16) == power(root, 7)
    assert power(power(root, 5), 8) == power(root, 5)

    gates, pieces = factored_transform(root)
    rows = gate_rows(gates)
    # Independent logs -> full 35-point sum -> basis image, for every input bit.
    for bit in range(420):
        words = [0]*35
        words[bit//12] = 1 << (bit % 12)
        expected = pack(reference_transform(words, root, exp, log))
        assert apply(rows, 1 << bit) == expected
    inverse_rows = gate_rows(list(reversed(gates)))
    for bit in range(420):
        assert apply(inverse_rows, apply(rows, 1 << bit)) == 1 << bit
    damaged = gates.copy()
    del damaged[len(damaged)//2]
    assert gate_rows(damaged) != rows

    rng = random.Random(20261202)
    cases = [(f"arbitrary-{j}", [rng.randrange(4096) for _ in range(35)],
              [rng.randrange(4096) for _ in range(35)]) for j in range(12)]
    cases += [("zero-constant", [0]+[0]*33+[1], [rng.randrange(4096) for _ in range(35)]),
              ("cyclic", [1]+[0]*34, [rng.randrange(4096) for _ in range(35)])]
    source = {}
    if args.capture:
        native, source = source_cases(args.competition, args.capture)
        cases.extend(native)
    roots = [power(root, k) for k in range(35)]
    checks = []
    # Reference and spectral trajectories retain the same locator at all steps.
    for name, d, initial in cases:
        z = unpack(apply(rows, pack(initial)))
        reference = initial[:]
        observed = [0]*35
        spectral_observed = [0]*35
        mu = [rng.randrange(4096) for _ in range(41)]
        d_at = [evaluate(d+[1], x) for x in roots]
        for i in range(41):
            for j in range(35):
                observed[j] ^= multiply(mu[i], reference[j])
                spectral_observed[j] ^= multiply(mu[i], z[j])
            feedback = xor_sum(multiply(x, zk) for x, zk in zip(roots, z))
            assert feedback == reference[34]
            z = [multiply(x, zk) ^ multiply(dk, feedback)
                 for x, zk, dk in zip(roots, z, d_at)]
            reference = companion(d, reference)
            assert z == unpack(apply(rows, pack(reference)))
        receiver = xor_sum(multiply(x, zk) for x, zk in zip(roots, spectral_observed))
        assert receiver == observed[34]
        checks.append(dict(case=name,steps=41,field_coordinates_checked=41*35,
                           receiver_agrees=True))
    # Concrete failure if the locator-dependent rank-one term is discarded.
    bad_d, bad_v = [0]*35, [0]*34+[1]
    true_out = companion(bad_d, bad_v)
    cyclic_out = [bad_v[-1]]+bad_v[:-1]
    assert true_out != cyclic_out  # X**35=0 versus X**35=1.
    # A physical RS breaker: D=X**35+2**35 splits into 35 distinct
    # nonzero roots 2*mu_35 inside the organizer field, unlike X**35+2.
    coset_constant = power(2, 35)
    good_d = [coset_constant]+[0]*34
    assert companion(good_d, bad_v) != cyclic_out
    physical_roots = [multiply(2, x) for x in roots]
    assert len(set(physical_roots)) == 35
    assert all(evaluate(good_d+[1], x) == 0 for x in physical_roots)

    lines = ["# Exact fixed GF(4096) 35-point DFT; 420 qubits; zero helpers."]
    lines.extend(f"CX q{c} q{t}" for c, t in gates)
    data = ("\n".join(lines)+"\n").encode()
    args.circuit.parent.mkdir(parents=True, exist_ok=True)
    args.circuit.write_bytes(data)
    receipt = dict(status="PASS", field_modulus=hex(MODULUS), root35=root,
                   binary_orders={"5":4,"7":3,"35":12},
                   root5=power(root,7),root7=power(root,5),
                   transform=dict(qubits=420,extra_qubits=0,CCX=0,CX=len(gates),
                                  **pieces,binary_basis_checks=420,inverse_basis_checks=420,
                                  corrupted_gate_detected=True),
                   spectral_feedback_checks=checks, source=source,
                   failures_if_feedback_deleted=["X^35", "X^35+alpha^35 (35 distinct nonzero field roots)"],
                   physical_breaker=dict(constant=coset_constant,roots=physical_roots),
                   producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   circuit_sha256=hashlib.sha256(data).hexdigest(),
                   scope="Exact fixed CNOT chart and reference feedback identity; no full DQI circuit or charged-cost improvement")
    args.receipt.parent.mkdir(parents=True,exist_ok=True)
    args.receipt.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(dict(status="PASS",CX=len(gates),extra_qubits=0,
                         primitive35_root=root,cases=len(cases),source=source)))


if __name__ == "__main__":
    main()
