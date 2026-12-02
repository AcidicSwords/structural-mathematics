"""Test quotient-field root observers against the physically bound 900-qubit locator."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dqi_research"))
from native_physical_field import host_tables  # noqa: E402
from check_native_physical_roots import kickmix_values, physical_data  # noqa: E402


POWERS, LOGS = host_tables()
ORDER = 4095


def power(x, n):
    return np.where(np.asarray(x) == 0, 0, POWERS[(LOGS[x] * n) % ORDER]).astype(np.uint16)


def mul(x, y):
    return np.where((np.asarray(x) != 0) & (np.asarray(y) != 0),
                    POWERS[(LOGS[x] + LOGS[y]) % ORDER], 0).astype(np.uint16)


def evaluate(polynomial, points):
    y = np.zeros_like(points, dtype=np.uint16)
    for a in polynomial[::-1]:
        y = mul(y, points) ^ a
    return y


def product(a, b):
    result = np.zeros(len(a) + len(b) - 1, dtype=np.uint16)
    for i, value in enumerate(a):
        result[i:i + len(b)] ^= mul(value, b)
    return result


def hasse(poly, order):
    # Lucas' theorem gives the parity of the binary binomial coefficient.
    return np.asarray([poly[i] if i & order == order else 0 for i in range(order, len(poly))], dtype=np.uint16)


def rational(sites, weights):
    """Return N,D for the sum of weights/(X+site), without polynomial division."""
    den = np.ones(1, dtype=np.uint16)
    num = np.zeros(0, dtype=np.uint16)
    for s, w in zip(sites, weights, strict=True):
        factor = np.array([s, 1], dtype=np.uint16)
        num = product(num, factor) ^ mul(w, den)
        den = product(den, factor)
    return num, den


def paired_recovery(sites, weights, points):
    """Recover individual residues through both subfield traces, including double roots of H."""
    n, d = rational(sites, weights)
    nc, dc = power(n, 64), power(d, 64)
    h = product(d, dc)
    left, right = product(n, dc), product(nc, d)
    u, uc = 2, int(power(2, 64))
    m0, m1 = left ^ right, mul(u, left) ^ mul(uc, right)
    assert all(np.array_equal(power(p, 64), p) for p in (h, m0, m1))
    at_root = evaluate(h, points) == 0
    dh = evaluate(hasse(h, 1), points)
    simple, double = at_root & (dh != 0), at_root & (dh == 0)
    denom_double = evaluate(hasse(h, 2), points[double])
    assert np.all(denom_double != 0)
    def residues(m):
        out = np.zeros_like(points)
        out[simple] = mul(evaluate(m, points[simple]), power(dh[simple], ORDER-1))
        assert np.all(evaluate(m, points[double]) == 0)
        out[double] = mul(evaluate(hasse(m, 1), points[double]), power(denom_double, ORDER-1))
        return out
    r0, r1 = residues(m0), residues(m1)
    recovered = mul(r1 ^ mul(uc, r0), power(u ^ uc, ORDER-1))
    expected = dict(zip(map(int, sites), map(int, weights), strict=True))
    assert np.array_equal(recovered, [expected.get(int(s), 0) for s in points])
    return h, m0, dict(simple_labels=int(simple.sum()), double_labels=int(double.sum()),
                       compared_individual_residues=len(points))


def distance_from_zero(word, exponent, k):
    # K = GF(2^k). The kernel of y -> y^(2^k) + y is exactly K.
    # Multiplication by generator^(-1) moves the kernel to a non-power coset.
    value = mul(power(word, exponent), POWERS[-1])
    return power(value, 1 << k) ^ value


def binary_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            column = x.bit_length() - 1
            if column not in pivots:
                pivots[column] = x
                break
            x ^= pivots[column]
    return len(pivots)


def projected_quadratic_rank(e, k, positions):
    """Rank of the nonlinear parts of all native-site projected bits, modulo affine forms."""
    t = e - 1
    basis = 1 << np.arange(12)
    a = basis[:, None]
    b = basis[None, :]
    xy = mul(a, power(b, t)).astype(int)
    yx = mul(b, power(a, t)).astype(int)
    # Polarizing in distinct coefficient slots i,j isolates both monomials
    # X^(i+tj) and X^(ti+j). Within one slot it isolates X^((t+1)i).
    assert binary_rank(map(int, (xy | (yx << 12)).ravel())) == 24
    assert binary_rank(map(int, (xy ^ yx).ravel())) == 12
    slots = {i + t*j for i in range(35) for j in range(35)}
    assert slots == set(range(34*e + 1))
    # On all nonzero field points, a Fourier coefficient can belong to the
    # quotient kernel only if its entire Frobenius orbit stays in these slots.
    closed = [i for i in sorted(slots) if all((i << (k*j)) % ORDER in slots for j in range(12//k))]
    upper = 12*len(slots) - k*len(closed)
    subset = np.random.default_rng(88651).permutation(positions)[:500]
    def rows():
        for j in sorted(slots):
            values = POWERS[(subset * j) % ORDER]
            for bit in basis:
                u = mul(bit, values)
                residual = power(u, 1 << k) ^ u
                yield int.from_bytes(residual.astype("<u2").tobytes(), "little")
    lower = binary_rank(rows())
    assert lower == upper
    return dict(quadratic_coefficient_bits=12*len(slots), subfield_kernel_exponents=closed,
                exact_quadratic_rank_at_scanned_sites=lower, scanned_sites_sufficient_for_rank=len(subset))


def study(binding, captured):
    checksum = hashlib.sha256(captured.read_bytes()).hexdigest()
    assert checksum == "97af076e1c63027bd872945d101248cca4416f26e21abbedfbe6e69f47d07442"
    _, support = physical_data()
    with np.load(binding, allow_pickle=False) as data:
        positions = data["host_positions"].astype(int)
        directions = data["host_wire_coefficients"]
        offset = data["host_zero_input_coefficients"]
    shots = support.shape[1]
    bits = np.unpackbits(np.frombuffer(captured.read_bytes(), dtype=np.uint8).reshape(900, -1),
                         bitorder="little", axis=1).astype(bool)
    coefficients = np.broadcast_to(offset, (shots, 36)).copy()
    for i in np.flatnonzero(np.any(directions, axis=1)):
        coefficients[bits[i], :35] ^= directions[i]
    ix = {p: i for i, p in enumerate(positions)}
    orbit = [(i, ix[p*64 % ORDER]) for i, p in enumerate(positions) if p < p*64 % ORDER and p*64 % ORDER in ix]
    a, b = np.array(orbit).T
    fixed = int(sum(p == p*64 % ORDER for p in positions))
    singletons = len(positions) - 2*len(a) - fixed
    counts = np.zeros(4, dtype=np.int64)
    tests = [(3, 4), (5, 6)]
    mismatches = {e: 0 for e, _ in tests}
    all_field = np.arange(4096, dtype=np.uint16)
    projections = {}
    for e, k in tests:
        assert np.array_equal(distance_from_zero(all_field, e, k) == 0, all_field == 0)
        # Ordinary trace-minus-identity on raw y witnesses the dimension of the quotient.
        y = mul(all_field, POWERS[-1])
        image_rank = len(np.unique(power(y, 1 << k) ^ y)).bit_length() - 1
        assert image_rank == 12-k
        projections[e] = dict(quotient_bits=image_rank, degree_of_D_power=35*e,
                              dense_nonleading_coefficient_bits=12*35*e,
                              all_field_values=4096,
                              site_ladder_gates_after_projection=image_rank-1,
                              site_gates_saved_before_preparation=k,
                              **projected_quadratic_rank(e, k, positions))
    points = POWERS[positions]
    for i in range(0, shots, 32):
        batch = coefficients[i:i+32]
        ev = np.zeros((len(batch), len(points)), dtype=np.uint16)
        for column in batch.T[::-1]:
            ev = mul(ev, points) ^ column[:, None]
        mask = support[positions, i:i+len(batch)].T
        assert np.array_equal(ev == 0, mask)
        for e, k in tests:
            mismatches[e] += np.count_nonzero((distance_from_zero(ev, e, k) == 0) ^ mask)
        h = mul(ev[:, a], power(ev[:, b], 64))
        assert np.array_equal(h == 0, mask[:, a] | mask[:, b])
        counts += np.bincount((mask[:, a].astype(int) + 2*mask[:, b]).ravel(), minlength=4)
    assert not any(mismatches.values())
    for e in projections:
        projections[e]["physical_comparisons"] = shots*len(points)
        projections[e]["indicator_errors"] = int(mismatches[e])

    # Exhibit 35 independent orientation choices at fixed (H,H'), all legal full-weight supports.
    chosen, other = points[a[:35]], points[b[:35]]
    assert np.array_equal(power(chosen, 64), other)
    ones = np.ones(35, dtype=np.uint16)
    h0, m0, example = paired_recovery(chosen, ones, all_field)
    alternate = chosen.copy()
    alternate[0] = other[0]
    h1, m1, _ = paired_recovery(alternate, ones, all_field)
    assert np.array_equal(h0, h1) and np.array_equal(m0, m1) and np.array_equal(m0, hasse(h0, 1))
    rng = np.random.default_rng(904621)
    mixed = np.concatenate((chosen[:26], other[:8], [1])).astype(np.uint16)
    weights = rng.integers(1, 4096, size=35, dtype=np.uint16)
    weights[0] = 0
    _, _, doubles = paired_recovery(mixed, weights, all_field)
    return dict(binding_sha256=hashlib.sha256(binding.read_bytes()).hexdigest(), cut_state_sha256=checksum,
                organizer_shots=shots, physical_root_events=int(support[positions].sum()), scanned_sites=len(positions),
                projections=projections, involution=dict(complete_two_site_orbits=len(a), fixed_sites=fixed,
                    unpaired_scanned_sites=singletons, binary_patterns_none_a_b_both=counts.tolist(),
                    orientation_example=dict(independent_orbits=35, legal_lifts_at_fixed_H_and_Hprime=2**35,
                        distinguishing_host_position=int(positions[a[0]]), all_simple=example, mixed_multiplicity=doubles)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binding", type=Path)
    parser.add_argument("receipt", type=Path)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--captured", type=Path, help="900 physical wire rows of little-endian packed shots")
    source.add_argument("--parent-kmx", type=Path, help="Generate the fixed-transcript capture with organizer Kickmix")
    args = parser.parse_args()
    if args.captured:
        result = study(args.binding, args.captured)
    else:
        with TemporaryDirectory() as temp:
            captured = Path(temp) / "cut.bits"
            inputs, _ = physical_data()
            values = kickmix_values(args.parent_kmx, inputs)
            captured.write_bytes(np.packbits(values, axis=1, bitorder="little").tobytes())
            result = study(args.binding, captured)
    out = json.dumps(result, indent=2) + "\n"
    args.receipt.write_text(out, encoding="utf-8", newline="\n")
    print(out, end="")
