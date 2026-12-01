"""Exact acquisition for integral-at-p rational observation and shared-probe inputs."""
from copy import deepcopy
from dataclasses import dataclass
import re

from sympy import Matrix, Poly, Rational, Symbol, eye, zeros


class Refused(ValueError):
    """A material source assumption or input-shape check failed."""


class Unresolved(Exception):
    """The constructor exhausted an explicitly bounded search."""


@dataclass
class Budget:
    remaining: int = 2_000_000
    max_bits: int = 4096

    def spend(self, count=1):
        self.remaining -= count
        if self.remaining < 0:
            raise Unresolved("Exact construction exceeded its operation allowance")


def natural(x, label):
    if type(x) is not int or x < 0:
        raise Refused(f"{label} must be a natural number")
    return x


def decimal_integer(text):
    """Parse a syntactically valid integer token within the runtime's digit allowance."""
    try:
        return int(text)
    except ValueError as exc:
        raise Unresolved("Integer exceeds the runtime decimal conversion allowance") from exc


def fields(x, keys, label):
    if not isinstance(x, dict) or set(x) != set(keys):
        raise Refused(f"Unexpected or missing fields in {label}")


def prime(p, budget):
    natural(p, "prime")
    if p < 2 or p % 2 == 0 and p != 2:
        raise Refused("The declared modulus base is composite or below 2")
    divisor = 3
    while divisor * divisor <= p:
        budget.spend()
        if p % divisor == 0:
            raise Refused(f"The declared prime has divisor {divisor}")
        divisor += 2


def coefficient(value, p):
    if type(value) is int:
        return Rational(value)
    if not isinstance(value, str) or not re.fullmatch(r"-?[1-9][0-9]*/[1-9][0-9]*", value):
        raise Refused("Expected an integer or a reduced signed rational string")
    numerator, denominator = map(decimal_integer, value.split("/"))
    x = Rational(numerator, denominator)
    if denominator == 1 or x.p != numerator or x.q != denominator or denominator % p == 0:
        raise Refused(f"Coefficient is noncanonical or nonintegral at {p}: {value}")
    return x


def matrix(data, rows, cols, p, budget):
    if not isinstance(data, list) or len(data) != rows:
        raise Refused("Matrix row count differs from its declared dimension")
    flat = []
    for row in data:
        if not isinstance(row, list) or len(row) != cols:
            raise Refused("Matrix column count differs from its declared dimension")
        budget.spend(1 + cols)
        flat.extend(coefficient(x, p) for x in row)
    return Matrix(rows, cols, flat)


def scalar_wire(x):
    try:
        numerator = int(x.p)
        if x.q == 1:
            str(numerator)  # Verify that this derived integer can be serialized to JSON.
            return numerator
        return f"{numerator}/{int(x.q)}"
    except ValueError as exc:
        raise Unresolved("Derived coefficient exceeds the runtime decimal conversion allowance") from exc


def entries(M):
    return [[scalar_wire(M[i, j]) for j in range(M.cols)] for i in range(M.rows)]


def order(x, p):
    """p-adic order of a nonzero p-integral rational."""
    numerator, exponent = abs(int(x.p)), 0
    if not numerator or x.q % p == 0:
        raise ArithmeticError("Valuation pivot must be nonzero and integral")
    while numerator % p == 0:
        numerator //= p
        exponent += 1
    return exponent


def integral(M, p):
    return all(x.q % p for x in M)


def pivot(M, start, p, budget):
    best = None
    for i in range(start, M.rows):
        for j in range(start, M.cols):
            budget.spend()
            if M[i, j]:
                value = (order(M[i, j], p), i, j)
                if best is None or value < best:
                    best = value
    return best


def combine_row(M, target, source, factor):
    M[target, :] = M.row(target) + factor * M.row(source)


def combine_col(M, target, source, factor):
    M[:, target] = M.col(target) + factor * M.col(source)


def select_columns(candidates, dim, p, budget):
    """A minimum-valuation pivot divides every remaining entry in the local ring."""
    if not candidates or not dim:
        return []
    # SymPy returns its argument for a one-column hstack. Pivot only on a private copy.
    M = Matrix.hstack(*(column for _, column in candidates)).copy()
    indices = list(range(M.cols))
    selected = []
    for k in range(min(M.shape)):
        choice = pivot(M, k, p, budget)
        if choice is None:
            break
        _, i, j = choice
        M.row_swap(i, k)
        M.col_swap(j, k)
        indices[k], indices[j] = indices[j], indices[k]
        selected.append(candidates[indices[k]])
        for h in range(k + 1, dim):
            if M[h, k]:
                budget.spend(M.cols)
                combine_row(M, h, k, -M[h, k] / M[k, k])
    return selected


def coordinate_solver(P, p):
    """Solve against one actual basis and verify the ambient equality and integrality."""
    if P.cols:
        rows = list(P.T.rref()[1])
        if len(rows) != P.cols:
            raise ArithmeticError("Selected detector columns are linearly dependent")
        inverse = P.extract(rows, list(range(P.cols))).inv()
    def solve(V):
        coefficients = inverse * V.extract(rows, list(range(V.cols))) if P.cols else zeros(0, V.cols)
        return coefficients if P * coefficients == V and integral(coefficients, p) else None
    return solve


def detectors(actions, B, p, budget):
    candidates = [(((), j), B.col(j)) for j in range(B.cols)]
    for _ in range(max(1, B.rows)):
        chosen = select_columns(candidates, B.rows, p, budget)
        P = Matrix.hstack(*(c for _, c in chosen)) if chosen else zeros(B.rows, 0)
        solve = coordinate_solver(P, p)
        C = solve(B)
        if C is None:
            raise ArithmeticError("Integral pivot selection lost a seed")
        images = [A * P for A in actions]
        steps = [solve(image) for image in images]
        if all(R is not None for R in steps):
            tags = [dict(word=list(w), output=j) for (w, j), _ in chosen]
            if any(len(t["word"]) >= P.cols for t in tags):
                raise ArithmeticError("Selected tags exceed the intrinsic rank horizon")
            return tags, P, steps, C
        candidates = list(chosen)
        for a, image in enumerate(images):
            for i, ((w, j), _) in enumerate(chosen):
                budget.spend()
                candidates.append((((a,) + w, j), image.col(i)))
    raise ArithmeticError("Actual integral columns failed their finite intrinsic-rank horizon")


def smith(P, p, budget):
    """Explicit DVR row/column operations with simultaneous integral inverse updates."""
    M = P.copy()
    U, Ui, V, Vi = eye(M.rows), eye(M.rows), eye(M.cols), eye(M.cols)
    exponents = []
    for k in range(M.cols):
        choice = pivot(M, k, p, budget)
        if choice is None:
            raise ArithmeticError("Smith chart received a dependent detector basis")
        s, i, j = choice
        exponents.append(s)
        M.row_swap(k, i)
        U.row_swap(k, i)
        Ui.col_swap(k, i)
        M.col_swap(k, j)
        V.col_swap(k, j)
        Vi.row_swap(k, j)
        unit = Rational(p**s) / M[k, k]
        M[k, :] *= unit
        U[k, :] *= unit
        Ui[:, k] /= unit
        for i in range(k + 1, M.rows):
            c = M[i, k] / M[k, k]
            if c:
                combine_row(M, i, k, -c)
                combine_row(U, i, k, -c)
                combine_col(Ui, k, i, c)
        for j in range(k + 1, M.cols):
            c = M[k, j] / M[k, k]
            if c:
                combine_col(M, j, k, -c)
                combine_col(V, j, k, -c)
                combine_row(Vi, k, j, c)
    diagonal = zeros(P.rows, P.cols)
    for i, s in enumerate(exponents):
        diagonal[i, i] = p**s
    if (M != diagonal or U * P * V != diagonal or U * Ui != eye(P.rows)
            or V * Vi != eye(P.cols) or exponents != sorted(exponents)
            or not all(integral(A, p) for A in (U, Ui, V, Vi))):
        raise ArithmeticError("Exact Smith identities failed")
    return {"left": entries(U), "left_inverse": entries(Ui), "right": entries(V),
            "right_inverse": entries(Vi), "exponents": exponents}


def extension_polynomial(p, n, budget):
    """Find a monic irreducible polynomial using exact finite-field polynomial arithmetic."""
    t = Symbol("t")
    if n == 1:
        return [0, 1], Poly(t, t, modulus=p)
    # A base-p counter avoids eagerly storing a range of p possible residues.
    for code in range(1, p**n):
        budget.spend(n)
        if code % p == 0:
            continue
        digits = [(code // p**i) % p for i in range(n)] + [1]
        poly = Poly.from_list(digits[::-1], t, modulus=p)
        if poly.is_irreducible:
            return digits, poly
    raise ArithmeticError("Exhausted all monic polynomials in a finite field")


def stress_alphabet(request, p, budget):
    if request is None:
        return None
    fields(request, ("rows", "cols", "probes", "choice", "nominal"), "uncertainty")
    a, b, k = (natural(request[label], label) for label in ("rows", "cols", "probes"))
    if request["choice"] != "independent" or not 1 <= k <= min(a, b):
        raise Refused("Expected independent full-lattice uncertainty with 1 ≤ probes ≤ min(rows, cols)")
    matrix(request["nominal"], a, b, p, budget)
    n, small = max(a, b), min(a, b)
    budget.spend(n * k * a * b)
    if n * p.bit_length() > budget.max_bits:
        raise Unresolved("Extension order exceeds the field bit allowance")
    coefficients, modulus = extension_polynomial(p, n, budget)
    t = modulus.gens[0]
    variable = Poly(t, t, modulus=p)
    def power(exponent):
        result, base = Poly(1, t, modulus=p), variable.rem(modulus)
        while exponent:
            budget.spend()
            if exponent & 1:
                result = (result * base).rem(modulus)
            base = (base * base).rem(modulus)
            exponent >>= 1
        return result
    generators = []
    for s in range(k):
        for j in range(n):
            rows = []
            for i in range(small):
                evaluated = power(j + i * p**s)
                rows.append([int(evaluated.nth(h)) % p for h in range(n)])
            generators.append(rows if a <= b else [list(row) for row in zip(*rows)])
    return {"polynomial": coefficients, "generators": generators}


def compile_source(source, budget=None):
    budget = Budget() if budget is None else budget
    source = deepcopy(source)
    fields(source, ("version", "prime", "precision", "dimension", "outputs", "actions", "output",
                    "uncertainty"), "source")
    if source["version"] != "operator-observation/1":
        raise Refused("Unsupported source version")
    p = source["prime"]
    prime(p, budget)
    n, d, m = (natural(source[key], key) for key in ("precision", "dimension", "outputs"))
    if n * p.bit_length() > budget.max_bits:
        raise Unresolved("Requested residue modulus exceeds the bit allowance")
    if not isinstance(source["actions"], list):
        raise Refused("Actions must be an ordered finite array")
    budget.spend(d + m + len(source["actions"]) + (len(source["actions"]) + 1) * d * d + d * m)
    actions = [matrix(item, d, d, p, budget) for item in source["actions"]]
    B = matrix(source["output"], d, m, p, budget)
    alphabet = stress_alphabet(source["uncertainty"], p, budget)
    tags, P, reduced, C = detectors(actions, B, p, budget)
    return {"version": "operator-observation-certificate/1", "source": source, "rank": P.cols,
            "tags": tags, "basis": entries(P), "reduced_actions": [entries(R) for R in reduced],
            "reduced_output": entries(C), "smith": smith(P, p, budget), "alphabet": alphabet}
