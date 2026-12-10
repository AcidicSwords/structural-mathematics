"""Exact finite checks supporting the RWLC arithmetic extension.

No numerical tests are used to establish a general theorem.  Exhaustive finite
field counts, rational identities, and polynomial reductions are exact.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import hashlib
import sympy as sp

ROOT = Path(__file__).resolve().parent
X, T = sp.symbols("X T")


def finite_field(p, degree):
    """Return exact arithmetic on F_p[X]/(an irreducible polynomial)."""
    if degree == 1:
        coeff = [0, 1]
    else:
        coeff = None
        for low in product(range(p), repeat=degree):
            if not low[0]:
                continue
            expr = X**degree + sum(low[j] * X**j for j in range(degree))
            if sp.Poly(expr, X, modulus=p).is_irreducible:
                coeff = list(low) + [1]
                break
        assert coeff is not None
    order = p**degree
    digits = []
    for value in range(order):
        row = []
        for _ in range(degree):
            row.append(value % p)
            value //= p
        digits.append(row)

    def encode(row):
        return sum((v % p) * p**j for j, v in enumerate(row))

    def subtract(a, b):
        return encode([x-y for x, y in zip(digits[a], digits[b])])

    def multiply(a, b):
        row = [0]*(2*degree-1)
        for i, ai in enumerate(digits[a]):
            for j, bj in enumerate(digits[b]):
                row[i+j] += ai*bj
        for k in range(2*degree-2, degree-1, -1):
            value = row[k] % p
            for j in range(degree):
                row[k-degree+j] -= value*coeff[j]
        return encode(row[:degree])

    def power(a, exponent):
        result = 1
        while exponent:
            if exponent & 1:
                result = multiply(result, a)
            a = multiply(a, a)
            exponent >>= 1
        return result

    # This also checks the arithmetic representation of the chosen quotient.
    assert all(power(a, order) == a for a in range(order))
    return order, coeff, subtract, multiply, power


def curve_counts(p, max_extension=6):
    records = []
    counts = {2: [], 4: []}
    for degree in range(1, max_extension+1):
        order, coeff, subtract, multiply, power = finite_field(p, degree)
        squares = [0]*order
        for y in range(order):
            squares[multiply(y, y)] += 1
        minus_one = p-1
        infinity_points = squares[minus_one]
        assert infinity_points in (0, 2)
        row_counts = {}
        for n in (2, 4):
            affine = sum(squares[subtract(1, power(x, 2*n))] for x in range(order))
            total = affine + infinity_points
            counts[n].append(total)
            row_counts[str(n)] = total
        records.append({
            "p": p, "extension_degree": degree, "field_size": order,
            "irreducible_polynomial_low_first": coeff,
            "points_at_infinity": infinity_points, "counts": row_counts,
        })

    polynomials = {}
    for n in (2, 4):
        genus = n-1
        sums = [p**k+1-counts[n][k-1] for k in range(1, 2*genus+1)]
        coeff = [Fraction(1)]
        for k in range(1, 2*genus+1):
            ck = -sum(Fraction(sums[i-1])*coeff[k-i] for i in range(1, k+1))/k
            assert ck.denominator == 1
            coeff.append(ck)
        poly = sp.Poly(sum(int(c)*T**j for j, c in enumerate(coeff)), T)
        polynomials[n] = poly
    quotient, remainder = sp.div(polynomials[4], polynomials[2])
    assert remainder.is_zero
    assert polynomials[2].as_expr() == 1+3*T**2
    assert polynomials[4].as_expr() == 1+T**2+3*T**4+27*T**6
    assert quotient.as_expr() == 1-2*T**2+9*T**4
    return {
        "fields_and_counts": records,
        "frobenius_polynomials": {str(n): str(v.as_expr()) for n, v in polynomials.items()},
        "prym_polynomial": str(quotient.as_expr()),
        "factorization_verified": True,
    }


def finite_chirp_checks():
    records = []
    for modulus in (3, 5, 7, 9, 15):
        cyclotomic = sp.Poly(sp.cyclotomic_poly(modulus, X), X)
        # After inverse-chirp multiplication the DFT amplitude is
        # (1/N) sum_x zeta_N^(-k*x); exact reduction is 1 at k=0, else 0.
        for k in range(modulus):
            numerator = sp.Poly(sum(X**((-k*x) % modulus) for x in range(modulus)), X)
            residue = sp.rem(numerator, cyclotomic)
            assert residue.as_expr() == (modulus if k == 0 else 0)
        records.append({"modulus": modulus, "all_delta_amplitudes_verified": True})

    # CRT: e3=10, e5=6, x=10*x3+6*x5 mod15.
    # chi_15(t)=chi_3(2*t3) chi_5(2*t5).
    # Consequently (x^2/2 mod15) becomes x3^2 mod3 plus x5^2 mod5.
    inv2 = pow(2, -1, 15)
    for x3 in range(3):
        for x5 in range(5):
            x = (10*x3+6*x5) % 15
            lhs = Fraction((inv2*x*x) % 15, 15)
            rhs = Fraction(x3*x3, 3)+Fraction(x5*x5, 5)
            assert (lhs-rhs).denominator == 1
    return {"delta_checks": records, "crt_15_quadratic_phase_verified": True}


def product_formula_checks():
    records = []
    for n in range(2, 33):
        q = Fraction(n+1, n-1)
        valuations = {}
        for p, e in sp.factorint(q.numerator).items():
            valuations[int(p)] = int(e)
        for p, e in sp.factorint(q.denominator).items():
            valuations[int(p)] = valuations.get(int(p), 0)-int(e)
        finite_modulus = Fraction(1)
        for p, e in valuations.items():
            finite_modulus *= Fraction(p)**(-e)
        assert q*finite_modulus == 1
        records.append({
            "n": n, "multiplier": str(q), "valuations": valuations,
            "archimedean_modulus_times_finite_moduli": str(q*finite_modulus),
            "integer_multiplier": q.denominator == 1,
        })
    assert [r["n"] for r in records if r["integer_multiplier"]] == [2, 3]
    return records


def cm_dimension_checks():
    out = []
    for n in range(2, 33):
        indices = [d for d in sp.divisors(2*n) if d > 2]
        phi_sum = sum(int(sp.totient(d)) for d in indices)
        factor = sp.prod(sp.cyclotomic_poly(d, X) for d in indices)
        assert sp.expand((X**2-1)*factor - (X**(2*n)-1)) == 0
        assert phi_sum == 2*n-2
        out.append({"n": n, "genus": n-1, "cyclotomic_indices": indices,
                    "CM_algebra_dimension": phi_sum})
    return out


def jacobi_cycle_checks():
    """Acquire the n=4,p=3 Frobenius cycle data in Q(zeta_8)."""
    order, coeff, subtract, multiply, power = finite_field(3, 2)
    assert coeff == [1, 0, 1]  # u^2=-1 over F_3
    generator = 4             # 1+u in base-three coefficient encoding
    nonzero = [power(generator, a) for a in range(8)]
    assert len(set(nonzero)) == 8 and set(nonzero) == set(range(1, 9))

    def eta(value):
        if value == 0:
            return 0
        v = power(value, 4)
        assert v in (1, 2)
        return 1 if v == 1 else -1

    cyclotomic = sp.Poly(X**4+1, X)
    jacobi = {}
    for j in (1, 2, 3, 5, 6, 7):
        poly = sp.Poly(sum(eta(subtract(1, nonzero[a])) *
                              X**((j*a) % 8) for a in range(8)), X)
        jacobi[j] = sp.rem(poly, cyclotomic).as_expr()
    cycles = [(1, 3), (2, 6), (5, 7)]
    cycle_products = []
    for orbit in cycles:
        assert all(jacobi[j] == jacobi[orbit[0]] for j in orbit)
        cycle_products.append(-jacobi[orbit[0]])
    assert cycle_products[1] == -3
    # The two new products are 1 +/- 2 sqrt(-2),
    # where sqrt(-2)=zeta_8+zeta_8^3.
    predicted = [1+2*(X+X**3), 1-2*(X+X**3)]
    assert set(map(sp.expand, (cycle_products[0], cycle_products[2]))) == set(predicted)
    product_expr = sp.expand(sp.prod(1-c*T**len(o) for c, o in zip(cycle_products, cycles)))
    product_reduced = sp.rem(sp.Poly(product_expr, X), sp.Poly(X**4+1, X)).as_expr()
    assert sp.expand(product_reduced-(1+T**2+3*T**4+27*T**6)) == 0
    return {
        "field": "F_3[u]/(u^2+1)",
        "generator": "1+u",
        "cyclotomic_variable": "X represents zeta_8, X^4+1=0",
        "jacobi_sums_J_chi_j_eta": {str(j): str(v) for j, v in jacobi.items()},
        "character_orbits": [list(c) for c in cycles],
        "cycle_products_minus_J": [str(v) for v in cycle_products],
        "frobenius_polynomial_acquired_from_cycles": str(product_reduced),
        "matches_independent_point_count_polynomial": True,
    }


def c4_extension_count(r):
    """Count C_4 over F_(3^r) from the acquired cycle products.

    Exponentiation is in Z[s]/(s^2+2).  It uses O(log r) integer-ring
    multiplications, not unit-cost bit operations.
    """
    assert r >= 1
    if r % 2:
        return 3**r+1
    k = r//2

    def multiply(pair1, pair2):
        a, b = pair1
        c, d = pair2
        return a*c-2*b*d, a*d+b*c

    result, base, exponent = (1, 0), (1, 2), k
    while exponent:
        if exponent & 1:
            result = multiply(result, base)
        base = multiply(base, base)
        exponent >>= 1
    real_part, _ = result
    return 9**k+1-2*((-3)**k+2*real_part)


if __name__ == "__main__":
    result = {
        "scope": "Exact finite checks; general statements are proved separately in prose.",
        "p3_curve_tower": curve_counts(3),
        "finite_chirp": finite_chirp_checks(),
        "rational_shell_product_formula": product_formula_checks(),
        "CM_dimension": cm_dimension_checks(),
        "jacobi_cycle_acquisition": jacobi_cycle_checks(),
    }
    direct_counts = [r["counts"]["4"] for r in result["p3_curve_tower"]["fields_and_counts"]]
    assert [c4_extension_count(r) for r in range(1, 7)] == direct_counts
    large_r = 1000
    large_count = c4_extension_count(large_r)
    assert (large_count-(3**large_r+1))**2 <= 36*3**large_r
    encoded_count = large_count.to_bytes((large_count.bit_length()+7)//8, "big")
    result["acquired_extension_count"] = {
        "formula_matches_all_six_independent_enumerations": True,
        "large_example_extension_degree": large_r,
        "count_bit_length": large_count.bit_length(),
        "count_big_endian_sha256": hashlib.sha256(encoded_count).hexdigest(),
        "exact_Hasse_Weil_bound_checked": True,
        "cost_scope": "O(log r) integer-ring multiplications; operand bit lengths grow with r.",
    }
    path = ROOT/"adelic_and_curve_checks.json"
    path.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({
        "p3_counts": result["p3_curve_tower"]["fields_and_counts"],
        "p3_polynomials": result["p3_curve_tower"]["frobenius_polynomials"],
        "prym_factor": result["p3_curve_tower"]["prym_polynomial"],
        "finite_chirp_moduli": [x["modulus"] for x in result["finite_chirp"]["delta_checks"]],
        "shell_degrees_checked": len(result["rational_shell_product_formula"]),
        "CM_degrees_checked": len(result["CM_dimension"]),
        "jacobi_cycle_acquisition": result["jacobi_cycle_acquisition"],
        "output": str(path),
    }, indent=2))
