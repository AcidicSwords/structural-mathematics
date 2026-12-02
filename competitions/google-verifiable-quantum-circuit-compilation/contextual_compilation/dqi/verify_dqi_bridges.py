"""Exact algebraic bridge checks for the actual GF(2^12) DQI parameters.

This is not a quantum circuit, official evaluator, or performance benchmark.
It checks finite algebraic certificates and identities, using deterministic
contract-derived inputs only as implementation regressions after the proofs.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import random
import time

B = 12
Q = 1 << B
M = Q - 1
N = 70
W = 35
COMP_POLY = (1 << 12) | (1 << 6) | (1 << 4) | (1 << 1) | 1
GU_POLY = (1 << 12) | (1 << 7) | (1 << 6) | (1 << 5) | (1 << 3) | (1 << 1) | 1


def pmul(x: int, y: int, modulus: int) -> int:
    """Independent carryless polynomial multiply/reduce over GF(2)."""
    out = 0
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
        if x & Q:
            x ^= modulus
    return out


class Field:
    def __init__(self, modulus: int):
        self.modulus = modulus
        self.exp = []
        self.log = [-1] * Q
        value = 1
        for exponent in range(M):
            assert self.log[value] < 0, "2 must be primitive for this representation"
            self.log[value] = exponent
            self.exp.append(value)
            value = pmul(value, 2, modulus)
        assert value == 1 and all(x >= 0 for x in self.log[1:])
        self.exp *= 2

    def mul(self, x: int, y: int) -> int:
        return 0 if not x or not y else self.exp[self.log[x] + self.log[y]]

    def inv(self, x: int) -> int:
        if not x:
            raise ZeroDivisionError("zero is not invertible")
        return self.exp[M - self.log[x]]

    def power(self, x: int, exponent: int) -> int:
        if not exponent:
            return 1
        return 0 if not x else self.exp[(self.log[x] * exponent) % M]

    def trace(self, x: int) -> int:
        out = 0
        for _ in range(B):
            out ^= x
            x = self.mul(x, x)
        assert out in (0, 1)
        return out


def parity(x: int) -> int:
    return x.bit_count() & 1


def mat_apply(rows: list[int], x: int) -> int:
    return sum(parity(row & x) << index for index, row in enumerate(rows))


def transpose(rows: list[int]) -> list[int]:
    return [sum(((rows[j] >> i) & 1) << j for j in range(B)) for i in range(B)]


def rank(rows: list[int]) -> int:
    a = rows[:]
    pivot = 0
    for bit in range(B):
        found = next((i for i in range(pivot, len(a)) if (a[i] >> bit) & 1), None)
        if found is None:
            continue
        a[pivot], a[found] = a[found], a[pivot]
        for i in range(pivot + 1, len(a)):
            if (a[i] >> bit) & 1:
                a[i] ^= a[pivot]
        pivot += 1
    return pivot


def inverse(rows: list[int]) -> list[int]:
    a = [row | (1 << (B + i)) for i, row in enumerate(rows)]
    for bit in range(B):
        found = next(i for i in range(bit, B) if (a[i] >> bit) & 1)
        a[bit], a[found] = a[found], a[bit]
        for i in range(B):
            if i != bit and ((a[i] >> bit) & 1):
                a[i] ^= a[bit]
    assert [row & M for row in a] == [1 << i for i in range(B)]
    return [row >> B for row in a]


def synthesize_cnot(rows: list[int]) -> list[tuple[str, int, int]]:
    """A checked reversible linear circuit, without an optimality claim."""
    a = rows[:]
    elimination = []
    for bit in range(B):
        found = next(i for i in range(bit, B) if (a[i] >> bit) & 1)
        if found != bit:
            a[bit], a[found] = a[found], a[bit]
            elimination.append(("swap", bit, found))
        for i in range(B):
            if i != bit and ((a[i] >> bit) & 1):
                a[i] ^= a[bit]
                elimination.append(("cx", bit, i))
    assert a == [1 << i for i in range(B)]
    return list(reversed(elimination))


def run_linear_gates(gates: list[tuple[str, int, int]], value: int) -> int:
    for kind, control, target in gates:
        if kind == "cx":
            value ^= ((value >> control) & 1) << target
        elif ((value >> control) ^ (value >> target)) & 1:
            value ^= (1 << control) | (1 << target)
    return value


def eval_poly(coefficients: list[int], value: int, field: Field) -> int:
    out = 0
    for coefficient in reversed(coefficients):
        out = field.mul(out, value) ^ coefficient
    return out


def poly_from_roots(roots: list[int], field: Field) -> list[int]:
    out = [1]
    for root in roots:
        nxt = [0] * (len(out) + 1)
        for i, coefficient in enumerate(out):
            nxt[i] ^= field.mul(root, coefficient)
            nxt[i + 1] ^= coefficient
        out = nxt
    return out


def remainder(poly: list[int], monic_mod: list[int], field: Field) -> list[int]:
    assert monic_mod[-1] == 1
    degree = len(monic_mod) - 1
    if not degree:
        return []
    a = poly[:]
    for index in range(len(a) - 1, degree - 1, -1):
        coefficient = a[index]
        if coefficient:
            for j in range(degree):
                a[index - degree + j] ^= field.mul(coefficient, monic_mod[j])
        a[index] = 0
    return a[:degree]


def solve_field(matrix: list[list[int]], rhs: list[int], field: Field) -> list[int]:
    a = [row[:] + [value] for row, value in zip(matrix, rhs)]
    n = len(a)
    for k in range(n):
        pivot = next(i for i in range(k, n) if a[i][k])
        a[k], a[pivot] = a[pivot], a[k]
        scale = field.inv(a[k][k])
        a[k] = [field.mul(v, scale) for v in a[k]]
        for i in range(n):
            if i != k and a[i][k]:
                scale = a[i][k]
                a[i] = [v ^ field.mul(scale, u) for v, u in zip(a[i], a[k])]
    assert [row[:n] for row in a] == [[int(i == j) for j in range(n)] for i in range(n)]
    return [row[-1] for row in a]


def syndromes(errors: dict[int, int], field: Field) -> list[int]:
    out = [0] * N
    for index, value in errors.items():
        location = field.exp[index]
        power = location
        for i in range(N):
            out[i] ^= field.mul(value, power)
            power = field.mul(power, location)
    return out


def main() -> None:
    started = time.perf_counter()
    own = Path(__file__)
    source_before = hashlib.sha256(own.read_bytes()).hexdigest()
    f, g = Field(COMP_POLY), Field(GU_POLY)
    source_mod = [(COMP_POLY >> i) & 1 for i in range(B + 1)]
    roots = [value for value in range(Q) if eval_poly(source_mod, value, g) == 0]
    assert len(roots) == B
    root = min(roots)
    stride = g.log[root]
    assert len({(stride * j) % M for j in range(M)}) == M
    columns = [g.power(root, i) for i in range(B)]
    rows = transpose(columns)
    inv_rows = inverse(rows)
    dual_rows = transpose(inv_rows)
    phi = [mat_apply(rows, x) for x in range(Q)]
    gates = synthesize_cnot(rows)
    for x in range(Q):
        assert mat_apply(inv_rows, phi[x]) == x
        assert run_linear_gates(gates, x) == phi[x]
        for bit in range(B):
            mask = 1 << bit
            assert parity(mask & x) == parity(mat_apply(dual_rows, mask) & phi[x])
    # The two multiplication maps are GF(2)-bilinear. Equality on these
    # 144 basis pairs is an exact finite certificate for ALL 2^24 pairs.
    for i in range(B):
        for j in range(B):
            assert phi[pmul(1 << i, 1 << j, COMP_POLY)] == pmul(phi[1 << i], phi[1 << j], GU_POLY)

    trace_table = [f.trace(x) for x in range(Q)]
    gram = [sum(trace_table[f.mul(1 << i, 1 << j)] << j for j in range(B)) for i in range(B)]
    gram_inv = inverse(gram)
    for mask in range(Q):
        coefficient = mat_apply(gram_inv, mask)
        assert all(trace_table[f.mul(coefficient, 1 << bit)] == ((mask >> bit) & 1) for bit in range(B))
    pairing_ranks = {}
    for coefficient in range(1, Q):
        pairing = [sum(trace_table[f.mul(coefficient, f.mul(1 << i, 1 << j))] << j for j in range(B)) for i in range(B)]
        pairing_ranks[rank(pairing)] = pairing_ranks.get(rank(pairing), 0) + 1
    assert pairing_ranks == {B: M}

    rng = random.Random(20261202)
    kappa = [rng.randrange(Q) for _ in range(M)]
    vandermonde = [[f.exp[(j * (i + 1)) % M] for i in range(N)] for j in range(N)]
    linear_coeff = solve_field(vandermonde, kappa[:N], f)
    residual = [value ^ f.mul(f.exp[j], eval_poly(linear_coeff, f.exp[j], f)) for j, value in enumerate(kappa)]
    assert residual[:N] == [0] * N
    checks = 0
    for weight in list(range(W + 1)) + [rng.randrange(W + 1) for _ in range(64)]:
        errors = {j: rng.randrange(1, Q) for j in rng.sample(range(M), weight)}
        s = syndromes(errors, f)
        transferred = {(stride * j) % M: phi[value] for j, value in errors.items()}
        assert syndromes(transferred, g) == [phi[value] for value in s]
        original = 0
        after = 0
        for j, value in errors.items():
            original ^= trace_table[f.mul(kappa[j], value)]
            after ^= trace_table[f.mul(residual[j], value)]
            mask = rng.randrange(Q)
            assert parity(mask & value) == parity(mat_apply(dual_rows, mask) & transferred[(stride * j) % M])
        for coefficient, value in zip(linear_coeff, s):
            after ^= trace_table[f.mul(coefficient, value)]
        assert original == after
        checks += 1

    # A uniformly sampled q of degree<=4094 induces a uniformly sampled
    # mask kappa_j = alpha^j q(alpha^j) on all 4095 nonzero field points.
    qpoly = [rng.randrange(Q) for _ in range(M)]
    remainder_checks = 0
    for weight in range(W + 1):
        errors = {j: rng.randrange(1, Q) for j in rng.sample(range(M), weight)}
        locations = [f.exp[j] for j in errors]
        locator = poly_from_roots(locations, f)
        reduced = remainder(qpoly, locator, f)
        s = syndromes(errors, f)
        direct = 0
        reduced_value = 0
        for j, value in errors.items():
            location = f.exp[j]
            direct ^= f.mul(f.mul(value, location), eval_poly(qpoly, location, f))
        for coefficient, value in zip(reduced, s):
            reduced_value ^= f.mul(coefficient, value)
        assert direct == reduced_value
        remainder_checks += 1

    # Breaker for the binary-BCH shortcut: arbitrary symbol e is not fixed
    # by Frobenius, even at one nonzero position alpha^0=1.
    e = 2
    breaker = {"position": 0, "symbol": e, "S1": e, "S2": e, "S1_squared": f.mul(e, e)}
    assert breaker["S2"] != breaker["S1_squared"]
    assert hashlib.sha256(own.read_bytes()).hexdigest() == source_before
    report = {
        "status": "PASS_EXACT_ALGEBRAIC_CERTIFICATES_AND_REGRESSIONS",
        "source_sha256": source_before,
        "field_moduli": {"competition": COMP_POLY, "gu_uncompute": GU_POLY},
        "field_bridge": {
            "image_of_competition_generator": root,
            "target_generator_exponent": stride,
            "matrix_rows": rows,
            "inverse_matrix_rows": inv_rows,
            "dual_mask_rows": dual_rows,
            "linear_gates": gates,
            "basis_pair_product_certificate_size": B * B,
            "universal_pairs_certified_by_bilinearity": Q * Q,
            "field_elements_checked_for_inverse_and_gate_sequence": Q,
            "basis_mask_phase_checks": B * Q,
            "extra_toffolis": 0,
            "extra_quantum_ancillas_for_basis_change": 0,
        },
        "trace_pairings": {"nonzero_coefficients": M, "rank_histogram": pairing_ranks,
            "warning": "Bilinear scalar-product rank, not a quantum Toffoli lower bound. An ungated trace product phase is Clifford."},
        "syndrome_mask_quotient": {"binary_mask_dimension": M * B,
            "binary_syndrome_rank": N * B, "quotient_dimension": (M - N) * B,
            "guaranteed_zero_mask_positions": N,
            "actual_zero_positions_in_deterministic_sample": residual.count(0),
            "field_full_rank_minor_verified": [N, N],
            "contract_parameter_regressions": checks},
        "weighted_remainder": {"max_polynomial_degree": M - 1,
            "locator_weights_checked": list(range(W + 1)),
            "exact_regressions": remainder_checks,
            "naive_long_division_field_products_at_weight_35_upper_count": (M - W) * W,
            "quantum_speedup_demonstrated": False},
        "binary_bch_shortcut_breaker": breaker,
        "official_assets_used": False,
        "official_evaluator_run": False,
        "full_quantum_decoder_built": False,
        "seconds": time.perf_counter() - started,
    }
    (own.parent / "algebraic_results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: report[key] for key in ["status", "seconds", "field_moduli", "syndrome_mask_quotient", "binary_bch_shortcut_breaker"]}, indent=2))


if __name__ == "__main__":
    main()
