"""Compile multiplication by a quantum power-series unit over the organizer's GF(4096)."""

import argparse
from functools import cache
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "contextual_compilation" / "dqi"))
from verify_dqi_bridges import COMP_POLY, Field, pmul

FIELD = Field(COMP_POLY)
BITS = 12


def xor_sum(values):
    total = 0
    for value in values:
        total ^= value
    return total


def binary_span(basis):
    result = [0]
    for value in basis:
        result.extend([v ^ value for v in result])
    return result


def evaluate(coefficients, point):
    value = 0
    for coefficient in reversed(coefficients):
        value = FIELD.mul(value, point) ^ coefficient
    return value


def lagrange(nodes, j):
    """Coefficients of the jth Lagrange cardinal polynomial over GF(4096)."""
    polynomial, denominator = [1], 1
    for i, point in enumerate(nodes):
        if i == j:
            continue
        polynomial = [a ^ b for a, b in zip(
            [FIELD.mul(c, point) for c in polynomial] + [0], [0] + polynomial)]
        denominator = FIELD.mul(denominator, nodes[j] ^ point)
    return [FIELD.mul(c, FIELD.inv(denominator)) for c in polynomial]


@cache
def field_tensor():
    """42 binary ANDs from seven GF(8) evaluations, each using six ANDs."""
    subgenerator = FIELD.power(2, 4095 // 7)
    basis = [1, subgenerator, FIELD.mul(subgenerator, subgenerator)]
    elements = binary_span(basis)
    subindex = {v: i for i, v in enumerate(elements)}
    tower = binary_span([FIELD.mul(FIELD.power(2, j), b) for j in range(4) for b in basis])
    if len(set(tower)) != 4096:
        raise ArithmeticError("The organizer generator does not give the stated tower basis")
    coordinates = {v: i for i, v in enumerate(tower)}
    nodes = elements[:7]
    tensor = []
    for j, point in enumerate(nodes):
        columns = []
        for bit in range(BITS):
            word = coordinates[1 << bit]
            digits = [elements[(word >> (3 * k)) & 7] for k in range(4)]
            columns.append(subindex[evaluate(digits, point)])
        interpolation = evaluate(lagrange(nodes, j), 2)
        forms = [(1 << i, xor_sum(FIELD.mul(basis[i], b) for b in basis)) for i in range(3)]
        forms.extend(((1 << i) | (1 << k), FIELD.mul(basis[i], basis[k]))
                     for i, k in combinations(range(3), 2))
        for form, weight in forms:
            row = sum(((form & c).bit_count() % 2) << k for k, c in enumerate(columns))
            tensor.append((row, FIELD.mul(weight, interpolation)))
    for i in range(BITS):
        for j in range(BITS):
            value = xor_sum(out for mask, out in tensor if mask & (1 << i) and mask & (1 << j))
            if value != pmul(1 << i, 1 << j, COMP_POLY):
                raise ArithmeticError("Incorrect bilinear tensor")
    return tensor


@cache
def middle_factors(left, right):
    """Transpose ordinary product interpolation to compute the central Toeplitz strip."""
    nodes = list(range(left + right - 1))
    factors = [(lagrange(nodes, j), [FIELD.power(c, left-1-i) for i in range(left)],
                [FIELD.power(c, i) for i in range(right)]) for j, c in enumerate(nodes)]
    # Bilinearity over the full field makes the coefficient-basis check exhaustive.
    for k in range(len(nodes)):
        for j in range(left):
            got = [xor_sum(FIELD.mul(FIELD.mul(u[k], x[j]), out[i]) for u, x, out in factors)
                   for i in range(right)]
            if got != [int(k == left-1+i-j) for i in range(right)]:
                raise ArithmeticError("Incorrect transposed interpolation")
    return factors


@cache
def pull_mask(mask, coefficient):
    return sum(((mask & FIELD.mul(coefficient, 1 << b)).bit_count() % 2) << b for b in range(BITS))


def set_bits(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def wire_mask(coefficients, row, start):
    return sum(pull_mask(row, c) << (start + BITS * i) for i, c in enumerate(coefficients))


def emit_product(lines, control_a, control_b, output_bits):
    a, *arest = set_bits(control_a)
    b, *brest = set_bits(control_b)
    z, *zrest = set_bits(output_bits)
    pre = [f"CX q{q} q{a}" for q in arest] + [f"CX q{q} q{b}" for q in brest]
    pre.extend(f"CX q{z} q{q}" for q in zrest)
    lines.extend(pre)
    lines.append(f"CCX q{a} q{b} q{z}")
    lines.extend(reversed(pre))


@cache
def block_plan(length, helpers):
    if length == 1:
        return 0, 0
    alternatives = [(block_plan(a, helpers)[0] + block_plan(length-a, helpers)[0] + length - 1, a)
                    for a in range(1, length)]
    best = min(alternatives, key=lambda item: (item[0], abs(length//2 - item[1])))
    direct = (2 * length - 3, -1)
    if helpers >= length - 3 and direct[0] < best[0]:
        return direct
    return best


@cache
def hermite_plan(length, helpers):
    """Price a low Taylor jet followed by ordinary interpolation points."""
    if length == 1:
        return 0, 0
    choices = [(hermite_plan(a, helpers)[0] + hermite_plan(length-a, helpers)[0] + length - 1, a)
               for a in range(1, length)]
    for order in range(max(1, length-2-helpers), length-1):
        nodes = 2 * length - 3 - order
        if nodes < 4096:
            choices.append((nodes + hermite_plan(order+1, helpers)[0], -order))
    return min(choices, key=lambda item: (item[0], abs(length//2 - item[1])))


@cache
def hermite_cards(terms, order):
    """Interpolation at zero with multiplicity order and at distinct nonzero nodes."""
    nodes = list(range(1, 2*terms-order))
    cards = []
    for j, z in enumerate(nodes):
        scale = FIELD.inv(FIELD.power(z, order))
        tail = [FIELD.mul(c, scale) for c in lagrange(nodes, j)[:terms-order]]
        cards.append([0]*order + tail)
    jets = []
    for r in range(order):
        jet = [int(i == r) for i in range(terms)]
        for z, card in zip(nodes, cards, strict=True):
            weight = FIELD.power(z, r)
            jet = [a ^ FIELD.mul(weight, b) for a, b in zip(jet, card, strict=True)]
        jets.append(jet)
    return nodes, cards, jets


@cache
def phase_products(bit):
    """The binary quadratic form for one coefficient of a field product."""
    return [(i, j) for i in range(BITS) for j in range(BITS)
            if pmul(1 << i, 1 << j, COMP_POLY) & (1 << bit)]


@cache
def scaled_phase_products(weight, bit):
    if weight == 1:
        return phase_products(bit)
    return [(i, j) for i in range(BITS) for j in range(BITS)
            if FIELD.mul(weight, FIELD.mul(1 << i, 1 << j)) & (1 << bit)]


def append_field_product(gates, unit, low, high, input_words, output_start):
    for row, weight in field_tensor():
        u = wire_mask(unit, row, 0)
        x = sum(pull_mask(row, c) << offset for c, offset in zip(low, input_words, strict=True))
        y = sum(FIELD.mul(c, weight) << (output_start + BITS * i) for i, c in enumerate(high))
        emit_product(gates, u, x, y)


def cached_product(gates, start, length, scratch):
    """Interpolate the complete truncated product; write its constant term last."""
    terms = length - 1
    # x0 is immutable. The node at zero is the only update that writes x1,
    # so x1 also stays at its input throughout all other products.
    old = [start, start + BITS] + [scratch + BITS * j for j in range(length - 3)]
    for j in range(2, terms):
        for bit in range(BITS):
            gates.append(f"CX q{start + BITS*j + bit} q{old[j] + bit}")
    nodes = list(range(2 * terms - 1))
    for node in nodes[1:]:
        powers = [FIELD.power(node, j) for j in range(terms)]
        outputs = lagrange(nodes, node)[:terms]
        if outputs[0]:
            raise ArithmeticError("A nonzero evaluation point changes the protected first word")
        append_field_product(gates, powers, powers, outputs, old, start + BITS)
    # Before the zero-node update y_j = x_j + [T^(j-1)](u*x) +
    # L_0[j-1] u_1 x_0. All factors on the right remain live for descending j.
    card = lagrange(nodes, 0)[:terms]
    for j in reversed(range(2, terms)):
        for bit in range(BITS):
            gates.append(f"HMR q{old[j] + bit} b0")
            gates.append(f"Z q{start + BITS*j + bit} if b0")
            corrections = set()
            for k in range(1, j + 1):
                for l, m in phase_products(bit):
                    corrections.symmetric_difference_update({((k-1)*BITS+l, old[j-k]+m)})
            for l in range(BITS):
                for m in range(BITS):
                    if FIELD.mul(card[j-1], FIELD.mul(1 << l, 1 << m)) & (1 << bit):
                        corrections.symmetric_difference_update({(l, old[0]+m)})
            gates.extend(f"CZ q{a} q{b} if b0" for a, b in sorted(corrections))
    first = [1] + [0] * (terms-1)
    append_field_product(gates, first, first, card, old, start + BITS)


def hermite_product(gates, start, length, scratch, order, apply_jet):
    terms = length - 1
    nodes, cards, jets = hermite_cards(terms, order)
    old = [start + BITS*j for j in range(order+1)]
    for j in range(order+1, terms):
        copy = scratch + BITS*(j-order-1)
        old.append(copy)
        gates.extend(f"CX q{start+BITS*j+b} q{copy+b}" for b in range(BITS))
    for z, card in zip(nodes, cards, strict=True):
        powers = [FIELD.power(z, k) for k in range(terms)]
        append_field_product(gates, powers, powers, card, old, start + BITS)

    # Recover every measured bit from its current output, the full product,
    # and the low jet that is still missing at this point.
    for j in reversed(range(order+1, terms)):
        weights = [jet[j-1] for jet in jets] + [0]*(j-order-1) + [1]
        for bit in range(BITS):
            gates.extend((f"HMR q{old[j]+bit} b0", f"Z q{start+BITS*j+bit} if b0"))
            for degree, weight in enumerate(weights):
                if weight:
                    for k in range(degree+1):
                        gates.extend(f"CZ q{BITS*k+a} q{old[degree-k]+b} if b0"
                                     for a, b in scaled_phase_products(weight, bit))

    # Lift changes in the first 'order' output words to the remaining words.
    # This shear fixes all inputs used by the low-jet transform.
    lift = []
    for r, jet in enumerate(jets):
        for k in range(order, terms):
            for bit in range(BITS):
                source = start + BITS*(r+1) + bit
                for out in set_bits(FIELD.mul(jet[k], 1 << bit)):
                    lift.append(f"CX q{source} q{start+BITS*(k+1)+out}")
    gates.extend(lift)
    apply_jet(start, order+1)
    gates.extend(reversed(lift))
    return len(nodes)


def compile_unit(length, helpers=0, hermite=False):
    if not 1 <= length <= 4096:
        raise ValueError("The field must contain each local interpolation grid")
    # The constant coefficient of the unit is one. Its nonconstant words start at q0.
    if helpers < 0:
        raise ValueError("The number of clean helper words must be nonnegative")
    first_data = BITS * (length - 1)
    first_scratch = first_data + length * BITS
    gates = []
    with_products = 0

    def transform(start, count):
        nonlocal with_products
        if count < 2:
            return
        if hermite:
            _, left = hermite_plan(count, helpers)
            if left < 0:
                used = hermite_product(gates, start, count, first_scratch, -left, transform)
                with_products += used
                return
        else:
            _, left = block_plan(count, helpers)
        if left == -1:
            with_products += 2 * count - 3
            cached_product(gates, start, count, first_scratch)
            return
        right = count - left
        transform(start + BITS * left, right)
        for unit, low, high in middle_factors(left, right):
            with_products += 1
            append_field_product(gates, unit, low, high, [start + BITS*i for i in range(left)],
                                 start + BITS*left)
        transform(start, left)

    transform(first_data, length)
    registers = [f"APPEND_TO_REGISTER q{i} r0" for i in range(first_data)]
    if first_data:
        registers.append('REGISTER r0 "unit_tail"')
    registers.extend(f"APPEND_TO_REGISTER q{i} r1" for i in range(first_data, first_data + length*BITS))
    registers.append('REGISTER r1 "data"')
    return registers, gates, with_products


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, default=17)
    parser.add_argument("--kmx", type=Path, required=True, help="New output file")
    parser.add_argument("--inverse", action="store_true")
    parser.add_argument("--clean-words", type=int, default=0,
                        help="Allow clean words for measured forward interpolation blocks")
    parser.add_argument("--hermite", action="store_true",
                        help="Allow higher-order zero jets in measured forward interpolation")
    args = parser.parse_args()
    if args.inverse and (args.clean_words or args.hermite):
        parser.error("Use the clean-free inverse to reverse a measured forward product")
    registers, gates, count = compile_unit(args.length, args.clean_words, args.hermite)
    with args.kmx.open("x", encoding="ascii", newline="\n") as stream:
        for line in registers:
            print(line, file=stream)
        for line in (reversed(gates) if args.inverse else gates):
            print(line, file=stream)
    counts = {}
    for line in gates:
        kind = line.split(" ", 1)[0]
        counts[kind] = counts.get(kind, 0) + 1
    print(json.dumps({"length": args.length, "field_products": count,
                      "operand_qubits": BITS * (2 * args.length - 1),
                      "permitted_clean_qubits": BITS * args.clean_words, "gate_counts": counts,
                      "kmx_sha256": hashlib.sha256(args.kmx.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
