"""Source-preserving GF(4096) division with twelve clean helper qubits in the 889Q source stack."""
from functools import cache


def binary_transform(rows, value):
    return sum(((row & value).bit_count() & 1) << i for i, row in enumerate(rows))


@cache
def norm_measurement_terms():
    """Binary algebraic normal form of the conjugated old norm in its quadratic tower basis."""
    import kickmix as km
    from tower_inverse import quadratic_basis

    outer, inner = quadratic_basis(12), quadratic_basis(6)
    field = km.GF2Field(6)

    def coordinates(value):
        split = binary_transform(outer["to_tower"], value)
        a, b = split & 63, split >> 6
        norm = field.mul(a, a) ^ field.mul(a, b) ^ field.mul(outer["delta"], field.mul(b, b))
        inner_split = binary_transform(inner["to_tower"], norm)
        return inner_split ^ (inner_split >> 3)

    singles = [coordinates(1 << i) for i in range(12)]
    pairs = [(i, j, coordinates((1 << i) ^ (1 << j)) ^ singles[i] ^ singles[j])
             for j in range(12) for i in range(j)]
    for value in range(4096):
        output = 0
        for i, coefficient in enumerate(singles):
            if value >> i & 1:
                output ^= coefficient
        for i, j, coefficient in pairs:
            if value >> i & value >> j & 1:
                output ^= coefficient
        if output != coordinates(value):
            raise AssertionError("Incorrect binary norm polynomial")
    return singles, pairs


def pay_original_norm(builder, divisor, masks):
    singles, pairs = norm_measurement_terms()
    for j, mask in enumerate(masks):
        for i, coefficient in enumerate(singles):
            if coefficient >> j & 1:
                builder.cz(mask, divisor[i])
        for i, k, coefficient in pairs:
            if coefficient >> j & 1:
                builder.ccz(mask, divisor[i], divisor[k])


def divide_one(builder, word, divisor):
    """Replace one 12-bit target by its quotient, retaining the nonzero divisor and settling all HMR signs."""
    import kickmix as km
    from projective_carry import power_rows
    from scalar_inverse_phase import phase_inverse_six
    from tower_inverse import (apply_inplace_linear, erase_norm, init_inverse_three, init_norm,
                               kernel, phase_product, quadratic_basis, xor_product)

    outer, inner = quadratic_basis(12), quadratic_basis(6)

    def change_basis(source, field, reverse=False):
        apply_inplace_linear(builder, source, field["from_tower" if reverse else "to_tower"])

    def outer_norm():
        change_basis(divisor, outer)
        result = init_norm(builder, divisor[:6], divisor[6:], outer["delta"])
        change_basis(divisor, outer, True)
        return result

    def multiply_and_measure(target, factor):
        temporary = builder.alloc_qubits(len(target))
        xor_product(builder, target, factor, temporary)
        builder.swap(target, temporary)
        mask = builder.alloc_bits(len(target))
        builder.hmr(temporary, mask)
        builder.free(temporary)
        return mask

    apply_inplace_linear(builder, divisor, power_rows(64))
    original = multiply_and_measure(word, divisor)
    apply_inplace_linear(builder, divisor, power_rows(64))

    inverse = outer_norm()
    change_basis(inverse, inner)
    lo, hi = inverse[:3], inverse[3:]
    child = init_norm(builder, lo, hi, inner["delta"])
    child_inverse = builder.alloc_qubits(3)
    init_inverse_three(builder, child, child_inverse)
    erase_norm(builder, lo, hi, child, inner["delta"])
    builder.free(child)
    builder.cx(hi, lo)
    old_halves = [multiply_and_measure(half, child_inverse) for half in (lo, hi)]
    erase_norm(builder, lo, hi, child_inverse, inner["delta"])
    builder.free(child_inverse)
    pay_original_norm(builder, divisor, km.array([*old_halves[0], *old_halves[1]]))
    for mask in old_halves:
        builder.free(mask)
    change_basis(inverse, inner, True)

    change_basis(word, outer)
    old_products = [multiply_and_measure(half, inverse) for half in (word[:6], word[6:])]
    change_basis(inverse, inner)
    inverse_mask = builder.alloc_bits(6)
    builder.hmr(inverse, inverse_mask)
    builder.free(inverse)
    norm = outer_norm()
    for half, mask in zip((word[:6], word[6:]), old_products):
        phase_product(builder, half, norm, mask, kernel(6))
        builder.free(mask)
    phase_inverse_six(builder, norm, inverse_mask)
    builder.free(inverse_mask)
    change_basis(divisor, outer)
    erase_norm(builder, divisor[:6], divisor[6:], norm, outer["delta"])
    builder.free(norm)
    change_basis(divisor, outer, True)
    change_basis(word, outer, True)
    phase_product(builder, word, divisor, original, kernel(12))
    builder.free(original)


def phase_trace_six_nine_helpers(builder, denominator, numerator):
    """Apply Tr(numerator/denominator) in GF(64) by streaming three binary norm coordinates."""
    import kickmix as km
    import cubic_inverse130 as cubic
    from cubic_trace_quotient20 import contracted_terms
    from field_tensor import parity_pivot
    from tower_inverse import apply_inplace_linear

    cubic.cubic_data()
    quadratics = builder.alloc_qubits(8)
    for j, (a, b) in enumerate(cubic.QUADRATIC_GATES):
        view, undo = cubic._view_pair(builder, list(denominator), a, b)
        builder.init_and(view[0], view[1], quadratics[j])
        apply_inplace_linear(builder, view, undo)
    signals = km.array([*denominator, *quadratics])
    for direction in (1, 2, 3):
        form = 0
        for bit, row in enumerate(cubic.NORM_OUTPUTS):
            if direction >> bit & 1:
                form ^= row
        norm = builder.alloc_qubits(1)
        cubic._xor_affine(builder, signals, norm[0], form & ((1 << 15) - 1))
        gates = [(a, b) for k, (a, b) in enumerate(cubic.NORM_GATES) if form >> (15 + k) & 1]
        for a, b in gates:
            cubic._emit_same_source_product(builder, signals, norm, a, b >> 1, 1,
                                            right_constant=bool(b & 1))
        for left, right, trace_row in contracted_terms():
            if right != direction:
                continue
            x = parity_pivot(builder, signals, left)
            y = parity_pivot(builder, numerator, trace_row)
            builder.ccz(x, norm[0], y)
            parity_pivot(builder, numerator, trace_row)
            parity_pivot(builder, signals, left)
        mask = builder.alloc_bits(1)
        builder.hmr(norm, mask)
        builder.free(norm)
        if form & 1:
            builder.cz(mask[0], True)
        for j, signal in enumerate(signals):
            if form >> (j + 1) & 1:
                builder.cz(mask[0], signal)
        for a, b in gates:
            cubic._emit_same_source_product(builder, signals, mask, a, b >> 1, 1,
                                            right_constant=bool(b & 1), measured=True)
        builder.free(mask)
    for j in reversed(range(len(cubic.QUADRATIC_GATES))):
        a, b = cubic.QUADRATIC_GATES[j]
        view, undo = cubic._view_pair(builder, list(denominator), a, b)
        builder.del_and(view[0], view[1], quadratics[j])
        apply_inplace_linear(builder, view, undo)
    builder.free(quadratics)
