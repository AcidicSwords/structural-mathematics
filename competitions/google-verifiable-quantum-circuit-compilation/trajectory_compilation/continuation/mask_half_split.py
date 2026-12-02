"""Source-bound six-plus-six algebra for the actual DQI scan receiver.

This is an exact classical algebra/certificate probe, not a quantum circuit.
The universal identity is proved in the companion note; finite polynomial
checks here catch implementation mistakes and validate the coefficient order.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from itertools import combinations
from pathlib import Path
import sys

import numpy as np


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--capture", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    competition = args.repo / "competitions/google-verifiable-quantum-circuit-compilation"
    expected_sources = {
        "observer_compilation/dqi/native_mask_coefficients.npz": "bf6f36fa11be580942853f490aa59645679d6da255e1640237cb0da9bb1ef3d8",
        "dqi_research/native_numerator_binding.npz": "51ef7b6b90ac1189c8aecf9fa2e54fff1e1d0592e8feacdd53d1f9c89faa80e2",
        "contextual_compilation/dqi/verify_dqi_bridges.py": "63f1fd5a16f4725d31198b3d9948426bbda876b7cd92aae96b7990793a994dec",
        "observer_compilation/dqi/cartier.py": "89914ba1e68be388927374c50deb5d87881a265e49438701acaa1e07700f383e",
        "leaderboard_run/unit_series.py": "ce10225b7e3391417959afce4310f1a8bdff44d79e9df76d0712a07ef4671f28",
    }
    for relative, expected in expected_sources.items():
        if sha(competition / relative) != expected:
            raise ValueError(f"Pinned source differs: {relative}")
    sys.path.insert(0, str(competition / "observer_compilation/dqi"))
    from cartier import F

    mask_path = competition / "observer_compilation/dqi/native_mask_coefficients.npz"
    bind_path = competition / "dqi_research/native_numerator_binding.npz"
    masks = np.load(mask_path, allow_pickle=False)
    coeff = np.r_[masks["M_coefficients"], np.uint16(0)]
    if coeff.shape != (4096,) or int(coeff.max()) >= 4096:
        raise ValueError("The actual coefficient mask must have4095 field elements")
    logs = np.asarray(F.log, dtype=np.int32)
    exps = np.asarray(F.exp, dtype=np.uint16)
    indexes = np.arange(4096, dtype=np.uint16)
    multiplication = exps[(logs[:, None] + logs[None, :]) % 4095]
    multiplication[0, :] = 0
    multiplication[:, 0] = 0
    frob64 = np.asarray([F.power(int(v), 64) for v in indexes], dtype=np.uint16)

    def rank(matrix, want_inverse=False):
        a = np.asarray(matrix, dtype=np.uint16).copy()
        rows, columns = a.shape
        inverse = np.eye(rows, dtype=np.uint16) if want_inverse else None
        pivots = []
        determinant = 1
        r = 0
        for column in range(columns):
            nz = np.flatnonzero(a[r:, column])
            if not len(nz):
                continue
            pivot = r + int(nz[0])
            a[[r, pivot]] = a[[pivot, r]]
            if inverse is not None:
                inverse[[r, pivot]] = inverse[[pivot, r]]
            value = int(a[r, column])
            determinant = F.mul(determinant, value)
            a[r] = multiplication[F.inv(value), a[r]]
            if inverse is not None:
                inverse[r] = multiplication[F.inv(value), inverse[r]]
            active = np.flatnonzero(a[:, column])
            active = active[active != r]
            factors = a[active, column].copy()
            a[active] ^= multiplication[factors[:, None], a[r, None, :]]
            if inverse is not None:
                inverse[active] ^= multiplication[factors[:, None], inverse[r, None, :]]
            pivots.append(column)
            r += 1
            if r == rows:
                break
        return r, pivots, determinant, inverse

    cut_ranks = []
    for cut in range(1, 12):
        rows, cols = 1 << cut, 1 << (12-cut)
        matrix = coeff.reshape(cols, rows).T
        rank_value, pivots, determinant, inverse = rank(matrix, cut == 6)
        item = dict(low_bits=cut, rows=rows, columns=cols, rank=rank_value)
        if cut == 6:
            assert rank_value == 64
            product = np.zeros((64, 64), dtype=np.uint16)
            for k in range(64):
                product ^= multiplication[matrix[:, k, None], inverse[k, None, :]]
            assert np.array_equal(product, np.eye(64, dtype=np.uint16))
            item.update(determinant=determinant,
                        inverse=inverse.tolist(),
                        exact_right_inverse_checked=True)
        cut_ranks.append(item)

    def partition_matrix(left_bits):
        left_bits = tuple(left_bits)
        right_bits = tuple(i for i in range(12) if i not in left_bits)
        rows = np.asarray([sum(((r >> j) & 1) << bit for j, bit in enumerate(left_bits))
                           for r in range(64)], dtype=np.uint16)
        columns = np.asarray([sum(((c >> j) & 1) << bit for j, bit in enumerate(right_bits))
                              for c in range(64)], dtype=np.uint16)
        return coeff[rows[:, None] | columns[None, :]], right_bits

    balanced = []
    for remaining in combinations(range(1,12),5):
        left_bits = (0,)+remaining
        matrix, right_bits = partition_matrix(left_bits)
        rank_value, pivots, determinant, _ = rank(matrix)
        balanced.append(dict(left_bits=left_bits, right_bits=right_bits,
                             rank=rank_value,
                             determinant=determinant if rank_value==64 else 0))
    assert len(balanced)==462
    min_rank = min(item["rank"] for item in balanced)
    witness_partition = next(item for item in balanced if item["rank"]==min_rank)
    witness_matrix, _ = partition_matrix(witness_partition["left_bits"])
    witness_rref = witness_matrix.copy()
    witness_rows = list(range(64))
    selected_rows = []
    selected_columns = []
    r = 0
    for column in range(64):
        nz = np.flatnonzero(witness_rref[r:,column])
        if not len(nz):
            continue
        p = r+int(nz[0])
        witness_rref[[r,p]] = witness_rref[[p,r]]
        witness_rows[r],witness_rows[p] = witness_rows[p],witness_rows[r]
        selected_rows.append(witness_rows[r])
        selected_columns.append(column)
        witness_rref[r] = multiplication[F.inv(int(witness_rref[r,column])),witness_rref[r]]
        for i in range(64):
            if i!=r and witness_rref[i,column]:
                witness_rref[i] ^= multiplication[int(witness_rref[i,column]),witness_rref[r]]
        r+=1
    minor = witness_matrix[np.ix_(selected_rows,selected_columns)]
    minor_rank,_,minor_det,minor_inverse = rank(minor,True)
    assert minor_rank==min_rank
    product=np.zeros((min_rank,min_rank),dtype=np.uint16)
    for k in range(min_rank):
        product ^= multiplication[minor[:,k,None],minor_inverse[k,None,:]]
    assert np.array_equal(product,np.eye(min_rank,dtype=np.uint16))
    kernel=[]
    for free in (c for c in range(64) if c not in selected_columns):
        vector=np.zeros(64,dtype=np.uint16)
        vector[free]=1
        for i,pivot in enumerate(selected_columns):
            vector[pivot]=witness_rref[i,free]
        assert not np.any(np.bitwise_xor.reduce(multiplication[witness_matrix,vector[None,:]],axis=1))
        kernel.append(vector.tolist())
    balanced_certificate=dict(
        partition_count=len(balanced),
        scope="All unordered6/6 partitions of the12 monomial-exponent bits, up to permutations within either side; no affine/nonlinear coordinate changes",
        rank_histogram={str(r):sum(item["rank"]==r for item in balanced) for r in sorted({item["rank"] for item in balanced})},
        minimum_rank=min_rank,
        minimum_witness=dict(partition=witness_partition,minor_rows=selected_rows,
                             minor_columns=selected_columns,minor_determinant=minor_det,
                             minor_inverse=minor_inverse.tolist(),
                             right_kernel_basis=kernel),
        partitions=balanced)

    def multiply(a, b, limit=None):
        length = len(a)+len(b)-1
        if limit is not None:
            length = min(length, limit)
        out = np.zeros(length, dtype=np.uint16)
        for i, value in enumerate(b[:length]):
            if value:
                stop = min(len(a), length-i)
                out[i:i+stop] ^= multiplication[int(value), a[:stop]]
        return out

    def power_of_two(a, exponent):
        out = np.zeros((len(a)-1)*exponent+1, dtype=np.uint16)
        out[::exponent] = np.asarray([F.power(int(c), exponent) for c in a], np.uint16)
        return out

    def sixth_factor(b):
        # b^63 = b^7 * (b^7)^8; three nonlinear polynomial products.
        b3 = multiply(b, power_of_two(b, 2))
        b7 = multiply(b3, power_of_two(b, 4))
        b63 = multiply(b7, power_of_two(b7, 8))
        assert len(b63) == 2206
        return b63

    def series_division(a, b):
        out = np.zeros(4096, dtype=np.uint16)
        for k in range(4096):
            length = min(k, 35)
            if length:
                out[k] = np.bitwise_xor.reduce(multiplication[b[1:length+1], out[k-length:k][::-1]])
            if k < len(a):
                out[k] ^= a[k]
        return out

    expected_capture = "7b5985078112399e5253a942456b5e7b2ec941b85eda0e5e954f088a5c4105c7"
    if sha(args.capture) != expected_capture:
        raise ValueError("Wrong source capture")
    raw = np.frombuffer(args.capture.read_bytes(), np.uint8).reshape(900, 192)
    bits = np.unpackbits(raw, axis=1, bitorder="little").T.astype(bool)
    binding = np.load(bind_path, allow_pickle=False)
    values = np.broadcast_to(binding["offset"], (1536, 70)).copy()
    for wire, coefficients in enumerate(binding["wire_coefficients"]):
        values[bits[:, wire]] ^= coefficients

    cases = []
    for shot in (0, 1, 2, 3, 64, 127, 511, 1535):
        d = np.r_[values[shot, :35], np.uint16(1)]
        n = values[shot, 35:]
        cases.append((f"native-{shot}", n[::-1], d[::-1], shot))
    rng = np.random.default_rng(20261202)
    for i in range(8):
        a = rng.integers(0, 4096, 35, dtype=np.uint16)
        b = np.r_[np.uint16(1), rng.integers(0, 4096, 35, dtype=np.uint16)]
        cases.append((f"arbitrary-monic-{i}", a, b, None))
    for i in range(3):
        a = np.zeros(35, dtype=np.uint16)
        a[i] = np.uint16(i+1)
        b = np.zeros(36, dtype=np.uint16)
        b[0] = 1
        if i:
            b[i] = np.uint16(0x123)
        cases.append((f"degenerate-{i}", a, b, None))

    checks = []
    for label, a, b, shot in cases:
        c = sixth_factor(b)
        low = multiply(a, c)
        out = np.zeros(4096, dtype=np.uint16)
        # In mod t^4096 only c_0,...,c_63 can enter c(t)^64.
        for j, coefficient in enumerate(frob64[c[:64]]):
            shift = 64*j
            stop = min(len(low), 4096-shift)
            out[shift:shift+stop] ^= multiplication[int(coefficient), low[:stop]]
        reference = series_division(a, b)
        assert np.array_equal(out, reference), label
        scalar = int(np.bitwise_xor.reduce(multiplication[coeff, out]))
        phase = F.trace(scalar)
        if shot is not None:
            assert phase == int(masks["native_scan_phase"][shot])
        checks.append(dict(label=label, coefficients_checked=4096,
                           phase=phase, native_scan_checked=shot is not None))

    report = dict(
        scope="Exact algebra and actual-mask ranks; no quantum circuit or cost gain",
        field_modulus=hex(F.modulus),
        mask_file_sha256=sha(mask_path),
        mask_coefficients_sha256=hashlib.sha256(coeff[:4095].astype("<u2").tobytes()).hexdigest(),
        source_event_sha256=str(masks["source_event_sha256"]),
        capture_sha256=sha(args.capture),
        numerator_binding_sha256=sha(bind_path),
        script_sha256=sha(__file__),
        field_implementation_sha256=sha(competition / "contextual_compilation/dqi/verify_dqi_bridges.py"),
        cartier_source_sha256=sha(competition / "observer_compilation/dqi/cartier.py"),
        field_tensor_source_sha256=sha(competition / "leaderboard_run/unit_series.py"),
        pinned_sources=expected_sources,
        identity=dict(
            ambient="GF(4096)[t]/(t^4096), b(0)=1",
            first="b^4096=1",
            exponent_identity="4095=63+64*63",
            conclusion="a/b = a*c*c^64, c=b^63",
            correlated_source="The same locator b determines both c factors",
            coefficient_lengths=dict(a=35,b=36,c=2206,a_times_c=2240,
                                     used_high_c=64),
            boolean_degree_c=6,
            actual_phase_degree_bound=12,
            degree_note="a adds one; missing mask coefficient4095 excludes all twelve denominator nonconstant factors"),
        mask_cut_ranks=cut_ranks,
        balanced_bit_partitions=balanced_certificate,
        regression_checks=checks,
        coefficient_comparisons=4096*len(checks),
        cost_model=dict(
            operation="Out-of-place polynomial products via distinct GF(4096) evaluation/interpolation",
            b63_products=[dict(exponent=3,degree=105,field_products=106),
                          dict(exponent=7,degree=245,field_products=246),
                          dict(exponent=63,degree=2205,field_products=2206)],
            b63_field_product_upper_bound=2558,
            binary_products_per_generic_field_product=42,
            b63_binary_product_upper_bound=107436,
            scope="Constructive loose arithmetic upper bound for this representation alone; not a lower bound, not complete quantum price; excludes scratch, cleanup, a*c and receiver"),
    )
    args.output.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k not in ("mask_cut_ranks", "regression_checks", "balanced_bit_partitions")}, indent=2))
    print("cut_ranks", [(r["low_bits"],r["rank"]) for r in cut_ranks])
    print("half_cut_determinant", cut_ranks[5]["determinant"])
    print("balanced_partition_ranks", balanced_certificate["rank_histogram"])


if __name__ == "__main__":
    main()
