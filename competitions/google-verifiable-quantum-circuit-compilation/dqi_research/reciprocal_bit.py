"""Restore one or two missing binary coordinates of reciprocal GF(4096) words."""

from functools import cache
from itertools import combinations

DEGREE = 12
MODULUS = 0x1053


def multiply(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        right >>= 1
        left <<= 1
        if left >> DEGREE:
            left ^= MODULUS
    return result


def power(value, exponent):
    result = 1
    while exponent:
        if exponent & 1:
            result = multiply(result, value)
        value = multiply(value, value)
        exponent >>= 1
    return result


@cache
def square_root(value):
    return power(value, (1 << DEGREE) // 2)


@cache
def trace(value):
    total = 0
    for _ in range(DEGREE):
        total ^= value
        value = multiply(value, value)
    return total


def trace_mask(value):
    return sum(trace(multiply(value, 1 << j)) << j for j in range(DEGREE))


def rank_factors(rows):
    """Factor sum_j x_j <rows[j],y> into independent binary products."""
    basis = {}
    inputs = []
    outputs = []
    for j, row in enumerate(rows):
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = (len(inputs), row)
                inputs.append(0)
                outputs.append(row)
            index, vector = basis[pivot]
            inputs[index] |= 1 << j
            row ^= vector
    return tuple(zip(inputs, outputs))


@cache
def compact_identity(missing, target):
    """Return linear x and y terms and ten rank products for the specified zeroed coordinates."""
    if len(missing) not in (1, 2) or len(set(missing)) != len(missing) or target not in missing:
        raise ValueError("Choose one or two distinct missing bits and one of them to restore")
    if any(j < 0 or j >= DEGREE for j in missing):
        raise ValueError("Bit indices must lie between 0 and 11")
    unit = 1 << missing[0]
    unit_inverse = power(unit, (1 << DEGREE) - 2)
    if len(missing) == 1:
        a = next(x for x in range(1, 1 << DEGREE) if trace(x) == 1)
        inverse_a2 = power(multiply(a, a), (1 << DEGREE) - 2)
        b = next(x for x in range(1, 1 << DEGREE)
                 if trace(x) == 1 and trace(multiply(x, inverse_a2)) == 0)
    else:
        u = multiply(1 << missing[1], unit_inverse)
        constant = multiply(u, u ^ 1)
        for a in range(1, 1 << DEGREE):
            if trace(a) != int(target == missing[0]):
                continue
            if trace(multiply(a, u)) != int(target == missing[1]):
                continue
            b = multiply(multiply(a, a), constant)
            if trace(a) == trace(b):
                break
        else:
            raise ValueError("These two physical coordinates need a nonzero predicate")
    c = a ^ square_root(b)
    linear_x = 0
    rows = []
    for j in range(DEGREE):
        z = multiply(1 << j, unit_inverse)
        if j not in missing:
            linear_x |= trace(multiply(a, z)) << j
        coefficient = multiply(a, multiply(z, z)) ^ multiply(c, z) ^ square_root(multiply(b, z))
        rows.append(trace_mask(multiply(unit, coefficient)))
    if any(rows[j] for j in missing):
        raise AssertionError("A missing argument survived the bilinear map")
    products = rank_factors(rows)
    if len(products) != DEGREE - 2:
        raise AssertionError("Expected the binary map to have a two-dimensional kernel")
    return linear_x, trace_mask(multiply(b, unit)), products


def recover(missing, target, partial, reciprocal):
    linear_x, linear_y, products = compact_identity(tuple(missing), target)
    value = (partial & linear_x).bit_count() ^ (reciprocal & linear_y).bit_count()
    for left, right in products:
        value ^= (partial & left).bit_count() & (reciprocal & right).bit_count()
    return value & 1


def indices(mask):
    return [j for j in range(DEGREE) if mask >> j & 1]


@cache
def joint_identity(missing):
    """Factor the two-coordinate reconstruction into 15 rank-one products on the native basis."""
    from random import Random

    if len(missing) != 2 or len(set(missing)) != 2 or any(j < 0 or j >= DEGREE for j in missing):
        raise ValueError("Choose two distinct coordinate positions from 0 through 11")
    e = 1 << missing[0]
    inverse_e = power(e, (1 << DEGREE) - 2)
    u = multiply(1 << missing[1], inverse_e)
    g = multiply(u, u ^ 1)
    d = square_root(g) ^ 1
    controls = [multiply(1 << j, inverse_e) for j in range(DEGREE)]
    columns = [multiply(z, z) ^ multiply(d, z) ^ square_root(multiply(g, z)) for z in controls]
    space = {0}
    for vector in columns:
        space |= {x ^ vector for x in space}
    if len(space) != 1024 or any(columns[j] for j in missing):
        raise AssertionError("The common feature map must have the requested two-coordinate kernel")
    covectors = [[a for a in range(1, 1 << DEGREE)
                  if trace(a) == 1 - j and trace(multiply(a, u)) == j and trace(multiply(a, d)) == 0]
                 for j in range(2)]
    rng = Random(19771 + missing[0] * DEGREE + missing[1])
    for a, second in zip(*covectors):
        scale = multiply(second, power(a, (1 << DEGREE) - 2))
        seeds = []
        span = {0: 0}
        candidates = [x for x in sorted(space - {0}) if multiply(scale, x) in space]
        rng.shuffle(candidates)
        for v in candidates:
            w = multiply(scale, v)
            if v in span or w in span or v ^ w in span:
                continue
            pos = 2 * len(seeds)
            seeds.append((v, w))
            span = {x ^ y: index ^ (offset << pos)
                    for x, index in span.items() for offset, y in enumerate((0, v, w, v ^ w))}
            if len(seeds) == 5:
                break
        if len(seeds) == 5:
            break
    else:
        raise ValueError("Could not split the common feature space into five independent coefficient pairs")
    if set(span) != space:
        raise AssertionError("Incomplete feature basis")
    linear = []
    for alpha in (a, second):
        b = multiply(multiply(alpha, alpha), g)
        left = sum(trace(multiply(alpha, z)) << j for j, z in enumerate(controls) if j not in missing)
        linear.append((left, trace_mask(multiply(e, b))))
    weight = multiply(e, a)
    products = []
    for k, (v, w) in enumerate(seeds):
        r = sum(((span[col] >> (2 * k)) & 1) << j for j, col in enumerate(columns))
        s = sum(((span[col] >> (2 * k + 1)) & 1) << j for j, col in enumerate(columns))
        w2 = multiply(scale, w)
        products.extend(((r, trace_mask(multiply(weight, v ^ w)), 1),
                         (s, trace_mask(multiply(weight, w ^ w2)), 2),
                         (r ^ s, trace_mask(multiply(weight, w)), 3)))
    return tuple(linear), tuple(products)


def joint_recover(missing, partial, reciprocal):
    linear, products = joint_identity(tuple(missing))
    result = sum((((partial & a).bit_count() ^ (reciprocal & b).bit_count()) & 1) << i
                 for i, (a, b) in enumerate(linear))
    for left, right, targets in products:
        if (partial & left).bit_count() & (reciprocal & right).bit_count() & 1:
            result ^= targets
    return result


def emit_product(builder, word, inverse, left, right, outputs):
    xs, ys = indices(left), indices(right)
    a, b = word[xs[0]], inverse[ys[0]]
    for j in xs[1:]:
        builder.cx(word[j], a)
    for j in ys[1:]:
        builder.cx(inverse[j], b)
    if len(outputs) == 2:
        builder.cx(outputs[0], outputs[1])
    builder.ccx(a, b, outputs[0])
    if len(outputs) == 2:
        builder.cx(outputs[0], outputs[1])
    for j in reversed(ys[1:]):
        builder.cx(inverse[j], b)
    for j in reversed(xs[1:]):
        builder.cx(word[j], a)


def fill_pair_native(builder, word, inverse, missing=(0, 1)):
    """Restore two measured coordinates with fifteen CCX and zero clean quantum helpers."""
    missing = tuple(missing)
    linear, products = joint_identity(missing)
    for target, (left, right) in zip(missing, linear):
        for j in indices(left):
            builder.cx(word[j], word[target])
        for j in indices(right):
            builder.cx(inverse[j], word[target])
    for left, right, mask in products:
        outputs = [word[target] for i, target in enumerate(missing) if mask >> i & 1]
        emit_product(builder, word, inverse, left, right, outputs)
def fill_native(builder, word, inverse, target=0, missing=None):
    """XOR the reconstruction into the selected qubit using ten CCX and no clean helpers."""
    missing = (target,) if missing is None else tuple(missing)
    linear_x, linear_y, products = compact_identity(missing, target)
    output = word[target]
    for j in indices(linear_x):
        builder.cx(word[j], output)
    for j in indices(linear_y):
        builder.cx(inverse[j], output)
    for left, right in products:
        emit_product(builder, word, inverse, left, right, [output])


def verify():
    inverses = [0] + [power(x, (1 << DEGREE) - 2) for x in range(1, 1 << DEGREE)]
    singles = pairs = 0
    for n in (1, 2):
        for missing in combinations(range(DEGREE), n):
            erased = sum(1 << j for j in missing)
            for target in missing:
                for value, reciprocal in enumerate(inverses):
                    if recover(missing, target, value & ~erased, reciprocal) != (value >> target & 1):
                        raise AssertionError((missing, target, value))
                    if n == 1:
                        singles += 1
                    else:
                        pairs += 1
    joint_cases = 0
    for missing in combinations(range(DEGREE), 2):
        for value, reciprocal in enumerate(inverses):
            partial = value & ~sum(1 << j for j in missing)
            expected = sum(((value >> bit) & 1) << j for j, bit in enumerate(missing))
            if joint_recover(missing, partial, reciprocal) != expected:
                raise AssertionError((missing, value))
            joint_cases += 1
    return {"one_bit": singles, "two_bits": pairs, "joint_pair": joint_cases}


if __name__ == "__main__":
    print(verify())
