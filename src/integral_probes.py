"""Integer linear measurements that detect rank at most n-2 at every prime."""
from math import prod

from sympy import primerange


def correction_weights(n):
    """Least nonnegative CRT idempotents for the primes below n."""
    if type(n) is not int or n < 2:
        raise ValueError("the square must have size at least two")
    primes = list(primerange(n))
    modulus = prod(primes)
    weights = [0] * n
    for p in primes:
        rest = modulus // p
        weights[p] = rest * pow(rest, -1, p) % modulus
    return weights


def entry(weights, i, j, s, u, v, t):
    delta = i - j
    if delta == -1:
        return s
    if delta == 0:
        return u + i * v
    if delta == 1:
        return t
    return (t + v) * weights[delta] if delta >= 2 else 0


def kernel_matrix(weights, s, u, v, t):
    n = len(weights)
    return [[entry(weights, i, j, s, u, v, t) for j in range(n)] for i in range(n)]


def integer_measurements(n):
    """Return n²-4 sparse integer forms, in row-major order off the four pivots."""
    weights = correction_weights(n)
    pivots = ((0, 1), (0, 0), (1, 1), (1, 0))
    # In pivot coordinates the parameters are s=z01, u=z00, v=z11-z00, t=z10.
    pivot_columns = ((1, 0, 0, 0), (0, 1, -1, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    forms = []
    for i in range(n):
        for j in range(n):
            if (i, j) in pivots:
                continue
            form = {(i, j): 1}
            for index, column in zip(pivots, pivot_columns, strict=True):
                coefficient = -entry(weights, i, j, *column)
                if coefficient:
                    form[index] = coefficient
            forms.append(form)
    return forms


def readings(forms, matrix):
    return tuple(sum(c * matrix[i][j] for (i, j), c in form.items()) for form in forms)


def rectangle_kernel(P, Q):
    """Coefficient columns of the four outputs of the quadratic polynomial matrix."""
    if len(P) != len(Q):
        raise ValueError("the input polynomials must use the same coefficient length")
    length = len(P)

    def coefficient(poly, i):
        return poly[i] if 0 <= i < length else 0

    return [[coefficient(P,i-1) + coefficient(P,i-2), -coefficient(P,i-2)-coefficient(Q,i),
             coefficient(Q,i-2), -coefficient(P,i)+coefficient(Q,i-1)] for i in range(length+2)]


def rectangle_measurements(width):
    """Build 2b+4 sparse integer forms in O(b) operations for b rows and four columns."""
    if type(width) is not int or width < 2:
        raise ValueError("the rectangle width must be at least two")
    length = width-2

    def add_q(form, i, scale):
        if 0 <= i < length:
            cell = (i+2, 2)
            form[cell] = form.get(cell, 0) + scale

    def add_p(form, i, scale):
        if 0 <= i < length:
            add_q(form, i-1, scale)
            cell = (i, 3)
            form[cell] = form.get(cell, 0) - scale

    forms = []
    for i in range(width):
        first, second = {(i,0): 1}, {(i,1): 1}
        add_p(first, i-1, -1)
        add_p(first, i-2, -1)
        add_p(second, i-2, 1)
        add_q(second, i, 1)
        forms.extend([first, second])
    forms.extend([{(0,2): 1}, {(1,2): 1}])
    for i in range(length, width):
        last = {(i,3): 1}
        add_q(last, i-1, -1)
        forms.append(last)
    return forms
