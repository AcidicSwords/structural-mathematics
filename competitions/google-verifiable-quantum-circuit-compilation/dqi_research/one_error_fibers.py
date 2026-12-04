"""Arbitrary later-mask DQI phase from 63 field-norm fibers of 65 sites each."""

import argparse
from functools import lru_cache
import json
from pathlib import Path

import kickmix as km

from dqi.verify_submission_dqi import FieldTables
from one_error_lookup import (
    DEGREE,
    MEASUREMENT,
    SITES,
    SYNDROMES,
    basis_pulses,
    indicators,
    replay,
)
from one_error_quadratic import multiplication_terms, register, support, write_product


def linear_network(columns):
    """Return CNOTs implementing an invertible binary linear map given by columns."""
    size = len(columns)
    rows = [sum((v >> r & 1) << c for c, v in enumerate(columns)) for r in range(size)]
    reduction = []
    block = max(1, (size.bit_length() - 1) - 2)

    def add(a, b):
        rows[b] ^= rows[a]
        reduction.append((a, b))

    def duplicates(order, mask):
        seen = {}
        for i in order:
            v = rows[i] & mask
            if v in seen:
                add(seen[v], i)
            elif v:
                seen[v] = i

    for lo in range(0, size, block):
        hi = min(lo + block, size)
        mask = (1 << hi) - (1 << lo)
        duplicates(range(lo, size), mask)
        for j in range(lo, hi):
            if not rows[j] >> j & 1:
                add(next(r for r in range(j + 1, size) if rows[r] >> j & 1), j)
            for i in range(j + 1, size):
                if rows[i] >> j & 1:
                    add(j, i)
    for lo in reversed(range(0, size, block)):
        hi = min(lo + block, size)
        mask = (1 << hi) - (1 << lo)
        duplicates(range(hi - 1, -1, -1), mask)
        for j in range(hi - 1, lo - 1, -1):
            for i in range(j):
                if rows[i] >> j & 1:
                    add(j, i)
    assert rows == [1 << j for j in range(size)]
    return reduction[::-1]


def cx(lines, wires):
    return [f"CX q{wires[a]} q{wires[b]}" for a, b in lines]


@lru_cache(maxsize=None)
def evaluation_tensor(z):
    """GF(64) multiplication by five evaluations over GF(4), three ANDs each."""
    six = km.GF2Field(6)
    two = km.GF2Field(2)
    omega = six.pow(six.primitive_element, 21)
    embed = (0, 1, omega, 1 ^ omega)

    def at(coefficients, point, field):
        v = 0
        for c in reversed(coefficients):
            v = field.mul(v, point) ^ c
        return v

    encoded = {}
    for w in range(4**5):
        c = [(w >> (2 * i)) & 3 for i in range(5)]
        samples = [at(c, p, two) for p in range(4)] + [c[-1]]
        native = at([embed[k] for k in c], z, six)
        encoded[sum(v << (2 * i) for i, v in enumerate(samples))] = native
    assert len(encoded) == 4**5
    packed = {}
    for w in range(4**3):
        c = [(w >> (2 * i)) & 3 for i in range(3)]
        packed[at([embed[k] for k in c], z, six)] = [
            at(c, p, two) for p in range(4)
        ] + [c[-1]]
    assert len(packed) == 64
    tensor = []
    for i in range(5):
        masks = [
            sum(((packed[1 << j][i] >> b) & 1) << j for j in range(6)) for b in range(2)
        ]
        for lin, subcoeff in ((masks[0], 3), (masks[1], 1), (masks[0] ^ masks[1], 2)):
            tensor.append((lin, encoded[subcoeff << (2 * i)]))
    # Bilinearity extends these 36 identities to all 4096 input pairs.
    for i in range(6):
        for j in range(6):
            coefficient = 0
            for mask, value in tensor:
                if mask >> i & 1 and mask >> j & 1:
                    coefficient ^= value
            assert coefficient == six.mul(1 << i, 1 << j)
    return tensor


def short_product(_tables, left, right, frob):
    six = km.GF2Field(6)

    def lift(mask, wires):
        return sum(1 << wires[i] for i in support(mask))

    def expansion(z):
        terms = {}
        for functional, coefficient in evaluation_tensor(z):
            f = sum(
                ((six.pow(1 << i, frob) & functional).bit_count() % 2) << i
                for i in range(6)
            )
            key = tuple(sorted((lift(f, left), lift(functional, right))))
            terms[key] = terms.get(key, 0) ^ coefficient
        return {k: v for k, v in terms.items() if v}

    def cost(t):
        return sum(a != b for a, b in t), sum(
            a.bit_count() + b.bit_count() + v.bit_count() for (a, b), v in t.items()
        )

    # Every z outside GF(4) is a cubic generator. A change of basis can turn
    # some products of identical linear forms into free linear gates.
    return min((expansion(z) for z in range(2, 64) if six.pow(z, 4) != z), key=cost)


def native_fields():
    big = km.GF2Field(12)
    little = km.GF2Field(6)

    # The native subfield need not have the same polynomial coordinates.
    # The organizer's six-bit polynomial is t^6+t+1.
    assert little.modulus == 0x43
    beta = next(v for v in range(2, 4096) if big.pow(v, 6) ^ v ^ 1 == 0)
    powers = [big.pow(beta, j) for j in range(6)]
    embed = [0]
    for p in powers:
        embed += [x ^ p for x in embed]
    inv = {v: i for i, v in enumerate(embed)}
    z = next(x for x in range(2, 4096) if x ^ big.pow(x, 64) == 1)
    nu = inv[big.square(z) ^ z]
    packed = {
        a ^ big.mul(b, z): i | (j << 6)
        for i, a in enumerate(embed)
        for j, b in enumerate(embed)
    }
    assert len(packed) == 4096
    for x in range(4096):
        t = packed[x]
        a, b = t & 63, t >> 6
        n = little.square(a) ^ little.mul(a, b) ^ little.mul(nu, little.square(b))
        assert embed[n] == big.pow(x, 65)
    return big, little, inv, nu, linear_network([packed[1 << i] for i in range(12)])


def norm_circuit(product, projective):
    big, little, subcoords, nu, change = native_fields()
    small_table = FieldTables(little)
    first = DEGREE * SYNDROMES
    front = []
    clears = []
    subwords = []
    if projective:
        # S66 = n S1 for n=x^65 in GF(64). A nonzero subfield coordinate of
        # S1 and the matching S66 coordinate give n without computing two norms.
        ab = list(range(12))
        ab2 = list(range(65 * 12, 66 * 12))
        basis = cx(change, ab) + cx(change, ab2)
        front += basis
        zero, first, p, c = zero_flag(ab[:6], first)
        front += p
        for wires in (ab, ab2):
            target = list(range(first, first + 6))
            first += 6
            terms = {}
            for i, (a, b) in enumerate(zip(wires[:6], wires[6:])):
                terms[(1 << a, 1 << a)] = 1 << i
                terms[tuple(sorted((1 << b, 1 << zero)))] = 1 << i
            p, c1 = write_product(terms, target, MEASUREMENT)
            front += p
            clears.append(c1)
            subwords.append(target)
        # The readout uses the original input basis.
        front += basis[::-1]
        clear_mux = [line for group in reversed(clears) for line in group]
        clears = [basis + clear_mux + c + basis[::-1]]
    for j in range(0 if projective else 2):
        wires = list(range(j * 12, (j + 1) * 12))
        basis = cx(change, wires)
        a, b = wires[:6], wires[6:]
        terms = product(small_table, a, b, 1)
        for i in range(6):
            for q, c in (
                (a[i], little.square(1 << i)),
                (b[i], little.mul(nu, little.square(1 << i))),
            ):
                key = (1 << q, 1 << q)
                terms[key] = terms.get(key, 0) ^ c
        word = list(range(first, first + 6))
        first += 6
        p, c = write_product(terms, word, MEASUREMENT)
        front += basis + p + basis[::-1]
        clears.append(basis + c + basis[::-1])
        subwords.append(word)
    # For denominator D, build D^(2^k-1) at k=2,4,5. The last product divides
    # the chosen numerator by D, with the totalized answer zero when D is zero.
    for i, j, frob in [(0, 0, 2), (2, 2, 4), (3, 0, 2), (4, 1, 2)]:
        word = list(range(first, first + 6))
        first += 6
        terms = product(small_table, subwords[i], subwords[j], frob)
        p, c = write_product(terms, word, MEASUREMENT)
        front += p
        clears.append(c)
        subwords.append(word)
    tail = [line for group in reversed(clears) for line in group]
    labels = [subcoords[big.pow(big.primitive_element, 65 * g)] for g in range(63)]
    assert set(labels) == set(range(1, 64))
    return big, labels, subwords[-1], first, front, tail


def streamed_cells(address, first):
    """Visit each nonzero equality flag using one extra qubit per depth."""

    def branch(level, parent, label):
        if level == len(address):
            if label:
                yield (label, parent)
            return
        b = address[level]
        right = first + level - 1
        yield f"CCX q{parent} q{b} q{right}"
        yield f"CX q{right} q{parent}"
        yield from branch(level + 1, parent, label)
        yield f"CX q{right} q{parent}"
        yield from branch(level + 1, right, label | (1 << level))
        yield f"HMR q{right} b{MEASUREMENT}"
        yield f"CZ q{parent} q{b} if b{MEASUREMENT}"

    p = address[0]
    yield f"X q{p}"
    yield from branch(1, p, 0)
    yield f"X q{p}"
    yield from branch(1, p, 1)


def zero_flag(address, first):
    controls = [f"X q{q}" for q in address]
    p = list(controls)
    clears = []
    parent = address[0]
    for q in address[1:]:
        p.append(f"CCX q{parent} q{q} q{first}")
        clears.append(
            [f"HMR q{first} b{MEASUREMENT}", f"CZ q{parent} q{q} if b{MEASUREMENT}"]
        )
        parent = first
        first += 1
    c = [line for g in reversed(clears) for line in g]
    return parent, first, p + controls, controls + c + controls


def fourier_block(big, root, n):
    columns = []
    for k in range(n):
        for i in range(12):
            columns.append(
                sum(big.mul(1 << i, big.pow(root, k * j)) << (12 * j) for j in range(n))
            )
    return linear_network(columns)


def build(use_evaluation=True, projective=True, stream=True):
    big, labels, address, first_free, norm, norm_clear = norm_circuit(
        short_product if use_evaluation else multiplication_terms, projective
    )
    alpha = big.primitive_element
    omega = big.pow(alpha, SITES - 63)
    if stream:
        events = streamed_cells(address, first_free)
    else:
        guards, _, prep, clear = indicators(address, first_free)
        norm += prep
        norm_clear = clear + norm_clear
        events = [(value, guards[value]) for value in labels]
    group_at = {value: g for g, value in enumerate(labels)}
    lines = []
    for i in range(SYNDROMES):
        lines += register(f"S{i}", "q", 12 * i, 12, i)
    for i in range(SITES):
        lines += register(f"E{i}", "b", 12 * i, 12, SYNDROMES + i)
    circuit = km.Circuit("\n".join(lines + norm))
    # Wire slot k initially holds S_k, with S65 in slot 0.
    words = [
        list(range(12 * ((k - 1) % 65), 12 * ((k - 1) % 65 + 1))) for k in range(65)
    ]

    @lru_cache(maxsize=None)
    def scale(c):
        return linear_network([big.mul(c, 1 << i) for i in range(12)])

    first = fourier_block(big, big.pow(omega, 5), 13)
    last = fourier_block(big, big.pow(omega, 13), 5)
    stage = []
    for k1 in range(5):
        stage += cx(first, [q for k2 in range(13) for q in words[k1 + 5 * k2]])
    for k1 in range(5):
        for j2 in range(13):
            stage += cx(scale(big.pow(omega, k1 * j2)), words[k1 + 5 * j2])
    for j2 in range(13):
        stage += cx(last, [q for k1 in range(5) for q in words[k1 + 5 * j2]])
    # Shifting the coset by delta scales column k by alpha^(-delta*k).
    # Share the same separable length-13 then length-5 Fourier transform.
    forward = km.Circuit("\n".join(stage))
    reverse = km.Circuit("\n".join(stage[::-1]))

    @lru_cache(maxsize=None)
    def shift(delta):
        gates = []
        for k in range(1, 66):
            gates += cx(scale(big.pow(alpha, (-delta * k) % SITES)), words[k % 65])
        return km.Circuit("\n".join(gates))

    bodies = []
    prev = 0
    edges = []
    for event in events:
        if isinstance(event, str):
            edges.append(event)
            continue
        value, guard = event
        g = group_at[value]
        if edges:
            bodies.append(km.Circuit("\n".join(edges)))
            edges = []
        if g != prev:
            bodies.append(shift(g - prev))
        prev = g
        block = []
        for r in range(65):
            j1, j2 = divmod(r, 13)
            qword = words[j1 + 5 * j2]
            for i, q in enumerate(qword):
                block.append(f"CZ q{guard} q{q} if b{12 * (g + 63 * r) + i}")
        bodies.append(forward + km.Circuit("\n".join(block)) + reverse)
    if prev:
        bodies.append(shift(-prev))
    # Balanced concatenation avoids repeated copying of a growing native circuit.
    bodies = [circuit] + bodies + [km.Circuit("\n".join(edges + norm_clear))]
    while len(bodies) > 1:
        bodies = [
            bodies[j] + bodies[j + 1] if j + 1 < len(bodies) else bodies[j]
            for j in range(0, len(bodies), 2)
        ]
    return bodies[0], dict(
        chart="63 field-norm fibers of 65 sites",
        subfield_multiplier="five-point GF(4) evaluation"
        if use_evaluation
        else "binary Karatsuba",
        active_syndrome_wires=(66 if projective else 65) * 12,
        address_method="paired projective coordinates"
        if projective
        else "two relative norms",
        selector_storage="depth-first equality traversal"
        if stream
        else "complete one-hot register",
        interpolation_size=65,
        verified_subfield_norm_values=4096,
        conditioned_bit_pairs=SITES * 12,
        dft_cnot_count=len(stage),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--binary-karatsuba", action="store_true")
    parser.add_argument("--two-norms", action="store_true")
    parser.add_argument("--all-flags", action="store_true")
    parser.add_argument("--basis-pulses", action="store_true")
    args = parser.parse_args()
    circuit, record = build(
        not args.binary_karatsuba, not args.two_norms, not args.all_flags
    )
    result = replay(circuit, record, args.emit)
    if args.basis_pulses:
        result["native_basis_sweep"] = basis_pulses(circuit)
    print(json.dumps(result, indent=2))
