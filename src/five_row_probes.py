"""Systematic integer linear measurements on matrices with five columns.

Rows of the input matrix are polynomial coefficients in increasing degree.
Reduction of an integer result modulo p gives the corresponding field reading.
"""

# Coefficients from constant term upwards. The empty tuple denotes zero.
SEEDS = {
    2: (
        ((-1,), (0, 1), (-1,), (-1, 0, 1), ()),
        ((-1,), (0, 0, 1), (0, 0, -1), (0, -1), ()),
        ((0, -1), (), (1,), (), (0, 0, 1)),
    ),
    3: (
        ((), (-1, 1, 0, -1), (0, 0, 0, -1), (0, -1, 1), (0, 1)),
        ((0, 0, 0, 1), (0, 1, 1), (0, 0, 1), (), (-1, 0, 1)),
    ),
}
PIVOTS = {2: (0, 2, 3), 3: (1, 4)}


def _accumulate(output, start, coefficients, seed):
    for scalar, row in zip(coefficients, seed, strict=True):
        for j, entry in enumerate(row):
            for degree, value in enumerate(entry):
                output[start + degree][j] += scalar * value


def encode(k, parameters):
    """Coefficient matrix of U(t)S(t), including k rows of final coefficients."""
    seed = SEEDS[k]
    output = [[0] * 5 for _ in range(len(parameters) + k)]
    for i, row in enumerate(parameters):
        _accumulate(output, i, row, seed)
    return output


def readings(k, matrix):
    """The ordered nonpivot discrepancies, row first, in O(b) ring operations."""
    seed, pivots = SEEDS[k], PIVOTS[k]
    width = len(matrix)
    if width < k or any(len(row) != 5 for row in matrix):
        raise ValueError("Expected a b by 5 coefficient matrix with b >= k.")
    predicted = [[0] * 5 for _ in range(width)]
    for i in range(width - k):
        residual = [matrix[i][j] - predicted[i][j] for j in pivots]
        if k == 2:
            first, second, third = residual
            parameters = (-third, third - first, second - third)
        else:
            parameters = tuple(-value for value in residual)
        _accumulate(predicted, i, parameters, seed)
    return [
        matrix[i][j] - predicted[i][j]
        for i in range(width)
        for j in range(5)
        if i >= width - k or j not in pivots
    ]
