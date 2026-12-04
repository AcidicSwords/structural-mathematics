"""Independent finite-field elimination and failure cases for the integral sensors."""
import json
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import sympy as sp

from integral_probes import (correction_weights, integer_measurements,
                             kernel_matrix, readings, rectangle_kernel, rectangle_measurements)


def rank_mod(matrix, p):
    rows = [[c % p for c in row] for row in matrix]
    rank = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = pow(rows[rank][j], -1, p)
        basis = [v * scale % p for v in rows[rank]]
        for i in range(rank + 1, len(rows)):
            factor = rows[i][j]
            if factor:
                rows[i] = [(a - factor * b) % p for a, b in zip(rows[i], basis, strict=True)]
        rank += 1
    return rank


def directions(p, dimension=4):
    for pivot in range(dimension):
        for tail in product(range(p), repeat=dimension-pivot-1):
            yield (0,) * pivot + (1,) + tail


def check_projective(n, primes):
    weights = correction_weights(n)
    forms = integer_measurements(n)
    assert len(forms) == n*n-4
    cases = {}
    for p in primes:
        ranks = []
        for parameters in directions(p):
            matrix = kernel_matrix(weights, *parameters)
            assert all(z % p == 0 for z in readings(forms, matrix))
            ranks.append(rank_mod(matrix, p))
        assert len(ranks) == p**3 + p**2 + p + 1 and min(ranks) == n-1
        cases[p] = {"directions": len(ranks), "minimum_rank": min(ranks)}
    return cases


def check_all_binary_matrices():
    forms = integer_measurements(4)
    masks = [sum(1 << (4*i+j) for (i,j), c in form.items() if c % 2) for form in forms]
    low_rank = 0
    missed = []
    kernel = set()
    rank_one_responses = set()
    for bits in range(1 << 16):
        matrix = [[(bits >> (4*i+j)) & 1 for j in range(4)] for i in range(4)]
        rank = rank_mod(matrix, 2)
        low = rank <= 2
        low_rank += low
        response = sum(((mask & bits).bit_count() % 2) << i for i, mask in enumerate(masks))
        if rank <= 1:
            rank_one_responses.add(response)
        if response == 0:
            kernel.add(bits)
            if low:
                missed.append(bits)
    expected = set()
    for parameters in product(range(2), repeat=4):
        A = kernel_matrix(correction_weights(4), *parameters)
        expected.add(sum((A[i][j] % 2) << (4*i+j) for i in range(4) for j in range(4)))
    assert kernel == expected and len(kernel) == 16 and missed == [0] and low_rank == 7576
    assert len(rank_one_responses) == 226
    # Split the three nonzero columns of one rank-three binary kernel element.
    difference = kernel_matrix(correction_weights(4), 0, 0, 0, 1)
    left = [[value % 2 if j < 2 else 0 for j, value in enumerate(row)] for row in difference]
    right = [[value % 2 if j >= 2 else 0 for j, value in enumerate(row)] for row in difference]
    assert [rank_mod(A, 2) for A in (left, right)] == [2, 1]
    assert all((x-y) % 2 == 0 for x,y in zip(readings(forms,left),readings(forms,right),strict=True))
    return {"examined": 65536, "nonzero_rank_at_most_two": low_rank-1,
            "kernel_size": len(kernel), "missed_nonzero": len(missed)-1,
            "distinct_rank_at_most_one_responses": len(rank_one_responses),
            "rank_at_most_two_collision": [left, right]}


def extension_failure():
    # Encode 0, 1, a, a+1 in F2[a]/(a²+a+1). Addition is bitwise XOR.
    def mul(x, y):
        polynomial = ((x << 1) if y & 2 else 0) ^ (x if y & 1 else 0)
        return polynomial ^ 7 if polynomial & 4 else polynomial

    A = [[0, 0, 0, 0], [2, 1, 0, 0], [3, 2, 0, 0], [0, 3, 2, 1]]
    def extension_readings(forms):
        result = []
        for form in forms:
            observed = 0
            for (i, j), c in form.items():
                observed ^= mul(c % 2, A[i][j])
            result.append(observed)
        return result

    assert extension_readings(integer_measurements(4)) == [0]*12
    alternate = extension_readings(rectangle_measurements(4))
    assert any(alternate)
    kernel_size = 0
    for x in product(range(4), repeat=4):
        outputs = []
        for row in A:
            dot = 0
            for a, b in zip(row, x, strict=True):
                dot ^= mul(a, b)
            outputs.append(dot)
        kernel_size += not any(outputs)
    assert kernel_size == 4**2
    return {"field_size": 4, "parameters_in_polynomial_basis": [0, 0, 1, 2],
            "kernel_size": kernel_size, "rank": 2, "square_recurrence_values": [0]*12,
            "polynomial_detector_values": alternate}


def pencil_patch():
    # Columns are readings of the two basis vectors. Minors witness rank two.
    def minors(u, v):
        rows = [(2*u, 0), (3*v, u), (0, v)]
        return [a*d-b*c for (a,b),(c,d) in ((rows[0],rows[1]),(rows[0],rows[2]),(rows[1],rows[2]))]
    ends = [gcd(*minors(1,0)), gcd(*minors(0,1))]
    patched = minors(2,3)
    assert ends == [2,3] and patched == [8,12,27] and gcd(*patched) == 1
    return {"endpoint_divisors": ends, "patched_minors": patched, "gcd": gcd(*patched)}


def check_rectangle():
    # Reconstruct the 2-by-4 polynomial map from its two basis inputs.
    z = sp.Symbol("z")
    polynomials = []
    for P, Q in [([1], [0]), ([0], [1])]:
        M = rectangle_kernel(P, Q)
        polynomials.append([sum(row[j]*z**i for i, row in enumerate(M)) for j in range(4)])
    B = sp.Matrix(polynomials)
    exterior = [sp.Poly(B[:,[i,j]].det(), z) for i,j in combinations(range(4),2)]
    coeffs = sp.Matrix([[poly.nth(i) for poly in exterior] for i in range(5)])
    w = [int((-1)**j * coeffs[:,[i for i in range(6) if i != j]].det()) for j in range(6)]
    pfaffian = w[0]*w[5]-w[1]*w[4]+w[2]*w[3]
    assert coeffs*sp.Matrix(w) == sp.zeros(5,1) and abs(pfaffian) == 1
    minima = {}
    for width, primes in [(2,[2]),(3,[2,3]),(4,[2,3]),(5,[2,3,5]),(6,[2,3]),(8,[2])]:
        length = width-2
        forms = rectangle_measurements(width)
        assert len(forms) == 2*width+4 and all(len(form) <= 5 for form in forms)
        assert all(abs(c) == 1 for form in forms for c in form.values())
        stats = {}
        for p in primes:
            ranks = []
            for v in directions(p, 2*length):
                M = rectangle_kernel(v[:length],v[length:])
                assert all(x % p == 0 for x in readings(forms,M))
                ranks.append(rank_mod(M,p))
            assert len(ranks) == (p**(2*length)-1)//(p-1)
            assert not ranks or min(ranks) == 3
            stats[p] = {"directions": len(ranks), "minimum_rank": min(ranks,default=None)}
        minima[width] = {"forms": len(forms), "fields": stats}
    return {"rank_promise": 2, "signed_maximal_minors": w, "plucker_quadratic": pfaffian,
            "coefficient_matrix": [[int(x) for x in row] for row in coeffs.tolist()],
            "projective_checks_by_width": minima}


def main():
    assert correction_weights(4) == [0,0,3,4]
    broken = kernel_matrix([0]*4, 0,0,1,0)
    assert rank_mod(broken, 2) == 2 and any(v % 2 for v in readings(integer_measurements(4), broken))
    cases = {n: check_projective(n, primes) for n, primes in
             [(3,[2,3,5]), (4,[2,3,5,7,11]), (5,[2,3,5]), (6,[2,3,5]), (8,[2,3,5]), (9,[2,3,5])]}
    result = {"four_by_four_weights": correction_weights(4), "number_of_forms": 12,
              "binary_exhaustion": check_all_binary_matrices(), "prime_field_directions": cases,
              "uncorrected_binary_rank": 2, "extension_failure": extension_failure(),
              "pencil_patch": pencil_patch(), "rectangle": check_rectangle()}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
