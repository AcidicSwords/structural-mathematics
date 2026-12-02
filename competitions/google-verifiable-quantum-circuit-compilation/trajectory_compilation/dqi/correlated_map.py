"""Recover an exact field chart for a real correlated DQI quadratic block.

The certificate is an all-input tensor equality, not a sampled relation and
not an improved circuit.  The optional affine snapshot separately proves the
linear entry constraints known by the full-source trajectory tracker.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from history_fit import extract, combo
from native_pencils import Basis, positions, inverse, compose, apply
from native_pencils import polynomial_divide, polynomial_multiply, gcd


MEASURED = [223, 448, 349, 320, 325, 119, 590, 783, 401, 416, 345, 591,
            23, 51, 101, 324, 539, 530, 306, 599, 645, 719, 445, 718]


def columns_to_rows(columns, size):
    return [sum(((column >> i) & 1) << j for j, column in enumerate(columns))
            for i in range(size)]


def recover(block):
    terms, directions = extract(block)
    if len(terms) != 126:
        raise ValueError("This chart expects the actual three 42-CCX groups")
    groups = []
    for offset in (0, 42, 84):
        group = terms[offset:offset + 42]
        bases = [Basis(t[j] for t in group) for j in range(3)]
        if [len(b.raw) for b in bases] != [12, 12, 12]:
            raise ValueError("A native group is not a 12-bit field tensor")
        local = [tuple(b.coordinates(x) for b, x in zip(bases, t)) for t in group]
        groups.append((bases, local))
    assert all(g[1] == groups[0][1] for g in groups)

    matrices = [[0] * 12 for _ in range(12)]
    for a, b, c in groups[0][1]:
        for i in positions(a):
            for j in positions(c):
                matrices[i][j] ^= b
    first_inverse = inverse(matrices[0])
    normalized = [compose(first_inverse, m) for m in matrices]
    for generator in normalized[1:]:
        krylov, value = [], 1
        for _ in range(12):
            krylov.append(value)
            value = apply(generator, value)
        if len(Basis(krylov).raw) == 12:
            break
    else:
        raise ValueError("No cyclic generator in the chosen tensor slices")
    modulus = (1 << 12) ^ Basis(krylov).coordinates(value)

    def mul(a, b):
        return polynomial_divide(polynomial_multiply(a, b), modulus)[1]

    xpower = 2
    for i in range(1, 13):
        xpower = mul(xpower, xpower)
        if i in (4, 6):
            assert gcd(xpower ^ 2, modulus) == 1
    assert xpower == 2  # Rabin's irreducibility test for degree12.

    right_map = inverse(columns_to_rows(krylov, 12))
    left_map = columns_to_rows(
        [apply(right_map, apply(a, 1)) for a in normalized], 12)
    output_map = compose(right_map, first_inverse)
    left_inverse, right_inverse = inverse(left_map), inverse(right_map)
    for i in range(12):
        for j in range(12):
            a, b = apply(left_inverse, 1 << i), apply(right_inverse, 1 << j)
            z = 0
            for s in positions(a):
                z ^= apply(matrices[s], b)
            assert apply(output_map, z) == mul(1 << i, 1 << j)

    words, result_directions = [], []
    output_inverse = inverse(output_map)
    for bases, _ in groups:
        words.extend([[combo(bases[0].raw, row) for row in left_map],
                      [combo(bases[1].raw, row) for row in right_map]])
        result_directions.append([
            combo(bases[2].raw, apply(output_inverse, 1 << i)) for i in range(12)])
    independent = Basis(sum(words[:4], []))
    assert len(independent.raw) == 48
    coefficients = []
    for target in (4, 5):
        rows = [independent.coordinates(w) for w in words[target]]
        entries = []
        for source in range(4):
            columns = [sum(((row >> (12 * source + j)) & 1) << i
                           for i, row in enumerate(rows)) for j in range(12)]
            coefficient = columns[0]
            assert all(columns[j] == mul(coefficient, 1 << j) for j in range(12))
            entries.append(coefficient)
        coefficients.append(entries)
    k = coefficients[0][1]
    assert coefficients == [[1, k, 0, k], [1, 0, 1, 1]]
    kinverse, power, exponent = 1, k, 4094
    while exponent:
        if exponent & 1:
            kinverse = mul(kinverse, power)
        power = mul(power, power)
        exponent >>= 1
    assert mul(k, kinverse) == 1
    square_coefficient = mul(1 ^ k, mul(kinverse, kinverse))

    def native_value(value):
        a, b, c, d = value
        return (mul(a, b), mul(c, d), mul(a ^ mul(k, b ^ d), a ^ c ^ d))

    def convolution_value(value):
        a, b, c, d = value
        u0, u1, v0, v1 = a, c ^ d, b, mul(kinverse, c) ^ mul(1 ^ kinverse, d)
        p0, p1, p2 = mul(u0, v0), mul(u0, v1) ^ mul(u1, v0), mul(u1, v1)
        return (p0, p2 ^ mul(square_coefficient, mul(u1, u1)) ^ mul(v1, v1),
                mul(k, p0 ^ p1 ^ p2) ^ mul(u0 ^ u1, u0 ^ u1))

    # Both maps have Boolean degree<=2; the zero, basis, and pair probes
    # therefore determine the entire map, including its free affine part.
    assert native_value((0, 0, 0, 0)) == convolution_value((0, 0, 0, 0))
    for i in range(48):
        for j in range(i, 48):
            value = [0] * 4
            value[i // 12] ^= 1 << (i % 12)
            if j != i:
                value[j // 12] ^= 1 << (j % 12)
            assert native_value(value) == convolution_value(value)
    controls = sum(words[:4], [])
    assert all((u & w).bit_count() % 2 == 0
               for u in controls for bank in result_directions for w in bank)
    assert len(Basis(sum(result_directions, [])).raw) == 36

    linear = [1 << i for i in range(900)]
    for line in block.read_bytes().splitlines():
        t = line.split()
        if t[0] == b"CX":
            a, b = (int(x[1:]) for x in t[1:])
            linear[b] ^= linear[a]
    report = {
        "scope": "Exact all-input quadratic map in a common CNOT frame; no lower-cost circuit claimed",
        "field_modulus_hex": hex(modulus),
        "field_irreducibility": "Rabin: q12=x; gcd(q4+x,p)=gcd(q6+x,p)=1",
        "field_multiplication_basis_pairs_checked": 144,
        "three_native_group_tensors_identical": True,
        "independent_input_bits": 48,
        "independent_output_directions": 36,
        "k_hex": hex(k),
        "map": ["a*b", "c*d", "(a+k*b+k*d)*(a+c+d)"],
        "native_ccx": 126,
        "convolution_chart": {
            "input_map": ["u0=a", "u1=c+d", "v0=b", "v1=k^-1*c+(1+k^-1)*d"],
            "inverse_input_map": ["a=u0", "b=v0", "c=(1+k^-1)*u1+v1", "d=k^-1*u1+v1"],
            "products": ["p0=u0*v0", "p1=u0*v1+u1*v0", "p2=u1*v1"],
            "native_output_map": ["p0", "p2+(1+k)/k^2*u1^2+v1^2", "k*(p0+p1+p2)+(u0+u1)^2"],
            "k_inverse_hex": hex(kinverse),
            "square_coefficient_hex": hex(square_coefficient),
            "binary_degree_two_determining_probes": 1177,
            "cost_scope": "Square terms are binary-linear; this proves no improvement over the current126CCXs by itself",
        },
        "input_covectors_hex": [[hex(v) for v in word] for word in words[:4]],
        "result_directions_hex": [[hex(v) for v in bank] for bank in result_directions],
        "final_cnot_matrix_rows_hex": [hex(v) for v in linear],
        "matrix_order": "original block = final_CNOT_matrix after the displayed three-product shear",
    }
    return report, terms


def affine_chart(block, snapshot, terms):
    data = json.loads(snapshot.read_text())
    if data["snapshot_line"] != 128792609:
        raise ValueError("Wrong affine snapshot cut")
    rows = [sum(1 << j for j in row) for row in data["snapshot_formal_supports"]]
    support = sorted({i for term in terms for value in term for i in positions(value)})
    basis = Basis([1] + [rows[i] for i in support])
    linear = [basis.coordinates(rows[i]) if i in support else 0 for i in range(900)]
    nonlinear = [0] * 900
    initial = linear.copy()
    count = 0
    for line in block.read_bytes().splitlines():
        t = line.split()
        q = [int(x[1:]) for x in t[1:]]
        if t[0] == b"CX":
            a, b = q
            linear[b] ^= linear[a]
            nonlinear[b] ^= nonlinear[a]
        else:
            a, b, c = q
            assert not nonlinear[a] and not nonlinear[b]
            u, v = linear[a], linear[b]
            # Affine part of the Boolean product; diagonal x_i^2=x_i.
            linear[c] ^= (u & v) ^ (v if u & 1 else 0) ^ (u if v & 1 else 0)
            nonlinear[c] ^= 1 << count
            count += 1
    survivors = [i for i in support if i not in MEASURED]
    return {
        "snapshot_sha256": hashlib.sha256(snapshot.read_bytes()).hexdigest(),
        "snapshot_pre_line": data["snapshot_line"],
        "boundary_note": "The snapshot precedes a diagonal CZ; basis values at block entry are unchanged",
        "physical_support": support,
        "entry_affine_dimension": len(basis.raw) - 1,
        "entry_nonzero_physical_wires": sum(bool(rows[i]) for i in support),
        "entry_affine_rows_hex": [hex(initial[i]) for i in support],
        "entry_formal_coordinate_basis_hex": [hex(v) for v in basis.raw],
        "measured_qubits": MEASURED,
        "measured_values_are_linear": all(nonlinear[i] == 0 for i in MEASURED),
        "measured_linear_rank": len(Basis(linear[i] >> 1 for i in MEASURED).raw),
        "surviving_qubits": survivors,
        "surviving_affine_part_rank": len(Basis(linear[i] >> 1 for i in survivors).raw),
        "surviving_nonlinear_direction_rank": len(Basis(nonlinear[i] for i in survivors).raw),
        "scope": "Exact conservative affine history; no nonlinear input independence is inferred",
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("block", type=Path)
    p.add_argument("--current-block", type=Path, required=True)
    p.add_argument("--snapshot", type=Path)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    if args.block.read_bytes() != args.current_block.read_bytes():
        raise ValueError("Parent and current-candidate literal windows differ")
    report, terms = recover(args.block)
    report["source"] = {
        "current_kmb_sha256": "aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d",
        "current_kmx_sha256": "4f5499a873ca89704f6c37b2016ef8786f739e3d9bc04a13f61a27b56c0e0e85",
        "current_first_line": 128792610, "current_last_line": 128797606,
        "parent_first_line": 113582729, "parent_last_line": 113587725,
        "literal_window_sha256": hashlib.sha256(args.block.read_bytes()).hexdigest(),
        "parent_current_windows_equal": True,
    }
    if args.snapshot:
        report["affine_history"] = affine_chart(args.block, args.snapshot, terms)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in (
        "scope", "field_modulus_hex", "k_hex", "map", "native_ccx")}, indent=2))


if __name__ == "__main__":
    main()
