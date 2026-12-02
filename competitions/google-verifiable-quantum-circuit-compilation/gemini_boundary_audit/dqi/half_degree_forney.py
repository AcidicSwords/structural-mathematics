"""Independent exact verifier for the characteristic-two Forney inverse.

Polynomial-basis carryless field arithmetic; no attachment imports/log tables.
This is an algebraic reference and certificate checker, not a quantum circuit.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import random

MODULUS = 0x1053
_counts = None


def measure(call):
    """Count the actual classical reference path; never a circuit estimate.

    Field products include inverse exponentiation, coefficient-zero products,
    and all full polynomial-product loops. Division paths are retained rather
    than silently replacing data-dependent degrees by a fixed quantum schedule.
    """
    global _counts
    assert _counts is None
    _counts = {"field_multiplications_including_inverse_powering": 0,
               "field_inverse_calls_already_included_in_multiplications": 0,
               "polynomial_division_paths": []}
    try:
        value = call()
        return value, _counts
    finally:
        _counts = None


def fm(a: int, b: int) -> int:
    if _counts is not None:
        _counts["field_multiplications_including_inverse_powering"] += 1
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 4096:
            a ^= MODULUS
    return out


def fp(a: int, n: int) -> int:
    out = 1
    while n:
        if n & 1:
            out = fm(out, a)
        a = fm(a, a)
        n >>= 1
    return out


def fi(a: int) -> int:
    if _counts is not None:
        _counts["field_inverse_calls_already_included_in_multiplications"] += 1
    if not a:
        raise ZeroDivisionError("zero has no field inverse")
    return fp(a, 4094)


def trim(p: list[int]) -> list[int]:
    p = p[:]
    while p and p[-1] == 0:
        p.pop()
    return p


def add(a: list[int], b: list[int]) -> list[int]:
    out = a[:] + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        out[i] ^= x
    return trim(out)


def mul(a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] ^= fm(x, y)
    return trim(out)


def divrem(a: list[int], b: list[int]) -> tuple[list[int], list[int]]:
    a, b = trim(a), trim(b)
    if not b:
        raise ZeroDivisionError("zero polynomial divisor")
    q = [0] * max(0, len(a) - len(b) + 1)
    bi = fi(b[-1])
    path = {"dividend_degree": len(a) - 1, "divisor_degree": len(b) - 1,
            "eliminated_leading_degrees": []}
    if _counts is not None:
        _counts["polynomial_division_paths"].append(path)
    while a and len(a) >= len(b):
        path["eliminated_leading_degrees"].append(len(a) - 1)
        k = len(a) - len(b)
        c = fm(a[-1], bi)
        q[k] = c
        for j, x in enumerate(b):
            a[k + j] ^= fm(c, x)
        a = trim(a)
    return trim(q), a


def bezout(a: list[int], b: list[int]) -> tuple[list[int], list[int], list[int]]:
    """Return monic g,u,v with u*a+v*b=g, including zero inputs."""
    r0, r1 = trim(a), trim(b)
    u0, u1, v0, v1 = [1], [], [], [1]
    while r1:
        q, r2 = divrem(r0, r1)
        r0, r1 = r1, r2
        u0, u1 = u1, add(u0, mul(q, u1))
        v0, v1 = v1, add(v0, mul(q, v1))
    if not r0:
        return [], [], []
    inv = fi(r0[-1])
    return tuple(trim([fm(inv, x) for x in p]) for p in (r0, u0, v0))


def lift2(p: list[int]) -> list[int]:
    """Substitute z^2; coefficients are NOT squared."""
    if not p:
        return []
    out = [0] * (2 * len(p) - 1)
    out[::2] = p
    return out


def derivative(p: list[int]) -> list[int]:
    return trim([p[i] if i & 1 else 0 for i in range(1, len(p))])


def evaluate(p: list[int], x: int) -> int:
    out = 0
    for a in reversed(p):
        out = fm(out, x) ^ a
    return out


def inverse_derivative(sigma: list[int]) -> tuple[list[int], dict]:
    """Invert sigma' modulo nonconstant squarefree sigma via half degrees.

    If sigma=E(z^2)+z O(z^2) and u E+v O=1, D=z u(z^2)+v(z^2).
    Certificate identity: sigma' * D + sigma * u(z^2) = 1.
    """
    sigma = trim(sigma)
    if len(sigma) < 2:
        raise ValueError("requires nonconstant squarefree sigma")
    even, odd = trim(sigma[::2]), trim(sigma[1::2])
    gcd, u, v = bezout(even, odd)
    if gcd != [1]:
        raise ValueError("sigma is not squarefree")
    d = add(([0] + lift2(u)) if u else [], lift2(v))
    # Standard bounded Bezout coefficients give deg(D)<deg(sigma), including
    # the constant-part cases handled by the Euclidean routine above.
    assert len(d) < len(sigma)
    if len(sigma) >= 3:
        # In characteristic two the highest generic inverse coefficient vanishes.
        assert len(d) <= len(sigma) - 2
    return d, {"even": even, "odd": odd, "u": u, "v": v}


def direct_inverse(sigma: list[int]) -> list[int]:
    gcd, d, _ = bezout(derivative(sigma), sigma)
    if gcd != [1]:
        raise ValueError("sigma is not squarefree")
    return divrem(d, sigma)[1]


def poly_power_mod(p: list[int], n: int, modulus: list[int]) -> list[int]:
    out = [1]
    while n:
        if n & 1:
            out = divrem(mul(out, p), modulus)[1]
        p = divrem(mul(p, p), modulus)[1]
        n >>= 1
    return out


def check_certificate(sigma: list[int], d: list[int], witness: dict) -> None:
    e, o, u, v = (witness[k] for k in ("even", "odd", "u", "v"))
    assert add(lift2(e), ([0] + lift2(o)) if o else []) == trim(sigma)
    assert add(mul(u, e), mul(v, o)) == [1]
    raw = add(([0] + lift2(u)) if u else [], lift2(v))
    assert add(mul(derivative(sigma), raw), mul(sigma, lift2(u))) == [1]
    assert len(d) < len(trim(sigma))
    if len(trim(sigma)) >= 3:
        assert len(d) <= len(trim(sigma)) - 2
    assert divrem(mul(derivative(sigma), d), sigma)[1] == [1]


def verify() -> dict:
    rng = random.Random(20261202)
    field_checks = 0
    for a in range(1, 4096):
        assert fm(a, fi(a)) == 1
        field_checks += 1
    cases = [{"weight": 0, "replicate": 0, "zero_syndrome": [0] * 70,
              "phase": 0, "inverse_requested": False}]
    recovered = 0
    for weight in range(1, 36):
        for replicate in range(3):
            # Every nonzero field value is a valid RS evaluation point.
            locs = rng.sample(range(1, 4096), weight)
            vals = [rng.randrange(1, 4096) for _ in locs]
            sigma = [1]
            for x in locs:
                sigma = mul(sigma, [1, x])
            (d, witness), half_counts = measure(lambda: inverse_derivative(sigma))
            check_certificate(sigma, d, witness)
            # Independent direct full-degree Euclidean inverse for comparison.
            direct, full_counts = measure(lambda: direct_inverse(sigma))
            assert d == direct
            # Compute actual syndromes and evaluator; compare recovered symbols.
            synd = [0] * 70
            for x, val in zip(locs, vals):
                xpow = x
                for k in range(70):
                    synd[k] ^= fm(val, xpow)
                    xpow = fm(xpow, x)
            omega = trim(mul(sigma, synd)[:70])
            assert len(omega) <= weight
            for x, val in zip(locs, vals):
                root = fi(x)
                assert evaluate(sigma, root) == 0
                assert fm(evaluate(omega, root), evaluate(d, root)) == val
                recovered += 1
            cases.append({"weight": weight, "replicate": replicate,
                          "max_bezout_input_degree": max(len(witness["even"]), len(witness["odd"])) - 1,
                          "inverse_degree": len(d) - 1,
                          "half_degree_reference_operations": half_counts,
                          "full_degree_reference_operations": full_counts})
    # Nongeneric polynomial cases independently exercise sparse/zero halves.
    for sigma in ([0, 1], [2, 3], [0, 5, 1], [1, 1, 1], [2, 1, 0, 0, 4]):
        d, w = inverse_derivative(list(sigma))
        check_certificate(list(sigma), d, w)
    repeated = mul([1, 2], [1, 2])
    assert derivative(repeated) == []
    rejected = []
    for sigma in (repeated, [], [1]):
        try:
            inverse_derivative(sigma)
        except ValueError:
            rejected.append(sigma)
        else:
            raise AssertionError("invalid inverse was accepted")
    # Exhaust the 510 monic binary-coefficient polynomials of degrees1..8.
    # The GF4096 checker must also work for nonsplit squarefree polynomials.
    binary_counts = {"accepted": 0, "rejected": 0}
    for degree in range(1, 9):
        for bits in range(1 << degree):
            sigma = [(bits >> i) & 1 for i in range(degree)] + [1]
            full_gcd, _, _ = bezout(sigma, derivative(sigma))
            if full_gcd == [1]:
                d, witness = inverse_derivative(sigma)
                check_certificate(sigma, d, witness)
                binary_counts["accepted"] += 1
            else:
                try:
                    inverse_derivative(sigma)
                except ValueError:
                    binary_counts["rejected"] += 1
                else:
                    raise AssertionError("nonsquarefree polynomial accepted")
    assert sum(binary_counts.values()) == 510
    # A genuine affine-linearity breaker, on two admissible split locators.
    # Inputs (P,chi) form a binary affine parallelogram. A fixed CNOT/X map
    # would have XOR-zero outputs on it. Modular Frobenius does not.
    chis = [mul([1, 1], [2, 1]), mul([1, 1], [3, 1])]
    frobenius_breaker = []
    for exponent in (2, 64):
        outputs = [poly_power_mod(p, exponent, chi)
                   for p, chi in (([], chis[0]), ([0, 1], chis[0]),
                                  ([], chis[1]), ([0, 1], chis[1]))]
        xor_sum = []
        for output in outputs:
            xor_sum = add(xor_sum, output)
        assert xor_sum
        frobenius_breaker.append({"exponent": exponent, "locators": chis,
                                  "outputs_for_zero_z_zero_z": outputs,
                                  "nonzero_affine_parallelogram_xor": xor_sum})
    full35 = [x["full_degree_reference_operations"] for x in cases if x["weight"] == 35]
    half35 = [x["half_degree_reference_operations"] for x in cases if x["weight"] == 35]
    cost_summary = {}
    for label, selected in (("full_degree", full35), ("half_degree", half35)):
        cost_summary[label] = {key: [x[key] for x in selected]
                               for key in selected[0] if key != "polynomial_division_paths"}
    return {"scope": "Exact algebraic reference and Forney-value recovery; no quantum gate, width, or portfolio gain claim",
            "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "field_modulus": hex(MODULUS), "field_nonzero_inverses_verified": field_checks,
            "random_rs_cases": len(cases) - 1, "zero_weight_case": True, "all_weights": [0, 35],
            "forney_symbols_recovered": recovered, "edge_polynomials_verified": 5,
            "invalid_polynomials_rejected": rejected,
            "max_half_input_degree_at_35": max(x["max_bezout_input_degree"] for x in cases if x["weight"] == 35),
            "inverse_degree_bound": "For every separable polynomial of degree n>=2, deg((sigma')^-1 mod sigma)<=n-2; hence degree35 needs at most34 field coefficients.",
            "binary_polynomials_of_degrees_1_to_8": binary_counts,
            "reference_operation_counts_at_weight_35": cost_summary,
            "count_limit": "Classical executed field operations, including zero-coefficient products and inverse-powering products. All data-dependent division degree paths retained. These are neither static reversible gate counts nor full host instruction counts.",
            "frobenius_quantum_modulus_breaker": frobenius_breaker,
            "cases": cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify()
    if args.output:
        if args.output.exists():
            raise FileExistsError("refusing to overwrite evidence")
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "cases"}, indent=2))
