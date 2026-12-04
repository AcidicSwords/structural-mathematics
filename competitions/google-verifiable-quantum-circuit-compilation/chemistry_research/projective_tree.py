"""Exact minimum table-write cost in a fixed dyadic Givens-tree projector fibre."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np


def tree_nodes(edges):
    count = len(edges) + 1
    tips = list(range(count))
    children = [None] * len(edges)
    for j in reversed(range(len(edges))):
        p, q = edges[j]
        children[j] = (tips[p], tips[q])
        tips[p] = count + j
    return children, tips[0]


def active_nodes(words, edges):
    active = np.zeros((len(words), len(edges) + 1), bool)
    active[:, 0] = True
    reaches = np.empty_like(words, dtype=bool)
    for j, (p, q) in enumerate(edges):
        reaches[:, j] = active[:, p]
        active[:, q] = reaches[:, j] & ((words[:, j] % 64) != 0)
        active[:, p] = reaches[:, j] & ((words[:, j] % 64) != 32)
    return reaches


def turn(word, incoming, left, right):
    signed = -word if left != right else word
    return (signed + 64 * (incoming ^ left)) % 128


def minimum_writes(words, edges, reference):
    """Optimize total bit mismatches to reference over the full exact projector fibre."""
    n, k = words.shape
    children, root = tree_nodes(edges)
    reaches = active_nodes(words, edges)
    population = np.array([i.bit_count() for i in range(128)])
    costs = np.full((2 * k + 1, 2, n), 8 * k + 1, dtype=np.int16)
    costs[: k + 1, 0] = 0
    choices = np.zeros((k, 2, n), dtype=np.uint8)
    for j in reversed(range(k)):
        left_node, right_node = children[j]
        for incoming in (0, 1):
            best = costs[k + 1 + j, incoming]
            for orientation in range(4):
                left, right = divmod(orientation, 2)
                adjusted = turn(words[:, j], incoming, left, right)
                local = population[adjusted ^ reference[:, j]]
                total = local + costs[left_node, left] + costs[right_node, right]
                improved = total < best
                choices[j, incoming, improved] = orientation
                best[improved] = total[improved]
            best[~reaches[:, j]] = 0
    root_sign = np.argmin(costs[root], axis=0)
    state = {root: root_sign}
    address = np.arange(n)
    output = np.empty_like(words)
    for j, (left_node, right_node) in enumerate(children):
        incoming = state[k + 1 + j]
        orient = choices[j, incoming, address]
        left, right = orient // 2, orient % 2
        adjusted = np.where(left == right, words[:, j], -words[:, j])
        adjusted = (adjusted + 64 * (incoming ^ left)) % 128
        output[:, j] = np.where(reaches[:, j], adjusted, reference[:, j])
        state[left_node], state[right_node] = left, right
    lower = int(np.min(costs[root], axis=0).sum())
    assert lower == int(population[reference ^ output].sum())
    return output, lower


def packed(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")


def gf2rank(values):
    pivots = {}
    for value in values:
        while value:
            leading = value.bit_length()
            if leading not in pivots:
                pivots[leading] = value
                break
            value ^= pivots[leading]
    return len(pivots)


def dictionary_dimension(words):
    n = len(words)
    a = np.arange(n)
    affine = [(1 << n) - 1] + [packed(a >> j & 1) for j in range((n - 1).bit_length())]
    bits = [
        packed(words[:, i] >> j & 1) for i in range(words.shape[1]) for j in range(7)
    ]
    return gf2rank(affine + bits) - gf2rank(affine)


def prescribed_msb(words, edges, target):
    signs = np.zeros((len(words), len(edges) + 1), dtype=int)
    result = words.copy()
    for j in reversed(range(len(edges))):
        p, q = edges[j]
        left, right = signs[:, p].copy(), signs[:, q].copy()
        value = (np.where(left == right, words[:, j], -words[:, j]) + left * 64) % 128
        incoming = (value >> 6) ^ target[:, j]
        result[:, j] = value ^ (incoming * 64)
        signs[:, p] = incoming
    assert np.array_equal(result >> 6, target)
    return result


def reconstruct(words, edges):
    vectors = np.zeros((len(words), len(edges) + 1))
    vectors[:, 0] = 1.0
    for j, (p, q) in enumerate(edges):
        radius = vectors[:, p].copy()
        theta = np.pi * words[:, j] / 64
        vectors[:, p] = radius * np.cos(theta)
        vectors[:, q] = radius * np.sin(theta)
    return vectors


def small_exact_test():
    """Enumerate both three-leaf trees in Z[zeta_128] at denominator four."""
    words = np.indices((128, 128)).reshape(2, -1).T
    absolute = np.arange(len(words))

    def trig(w, sine):
        return [(w - 32, 1), (-w - 32, -1)] if sine else [(w, 1), (-w, 1)]

    def product(x, y):
        return [(i + j, a * b) for i, a in x for j, b in y]

    def polynomial(terms):
        p = {}
        for power, coefficient in terms:
            if power % 128 >= 64:
                coefficient = -coefficient
            i = power % 64
            p[i] = p.get(i, 0) + coefficient
        return tuple(sorted((i, a) for i, a in p.items() if a))

    tested = 0
    sizes = []
    for second_parent in (0, 1):
        edges = np.array([(0, 1), (second_parent, 2)])
        keys = []
        for w, v in words.tolist():
            first = [trig(w, False), trig(w, True)]
            live = first[second_parent]
            first[1 - second_parent] = [(i, 2 * a) for i, a in first[1 - second_parent]]
            first[second_parent] = product(live, trig(v, False))
            first.append(product(live, trig(v, True)))
            polys = [polynomial(terms) for terms in first]
            sign = next(a for poly in polys for _, a in poly)
            if sign < 0:
                polys = [tuple((i, -a) for i, a in poly) for poly in polys]
            keys.append(tuple(polys))
        indexes = {}
        ids = np.array([indexes.setdefault(key, len(indexes)) for key in keys])
        sizes.append(len(indexes))
        pop = np.array([i.bit_count() for i in range(128)])
        for reference in ([0, 0], [37, 105]):
            goal = np.broadcast_to(reference, words.shape)
            minimal = np.full(len(indexes), 15)
            np.minimum.at(minimal, ids, pop[words ^ goal].sum(axis=1))
            chosen, _ = minimum_writes(words, edges, goal)
            indices = chosen[:, 0] * 128 + chosen[:, 1]
            assert np.array_equal(ids[indices], ids[absolute])
            assert np.array_equal(pop[chosen ^ goal].sum(axis=1), minimal[ids])
            tested += len(words)
    return {"exact_optima_checked": tested, "distinct_projectors_each_tree": sizes}


def analyze(path):
    with np.load(path, allow_pickle=False) as data:
        w, edges = data["angle_words"].astype(int), data["tree_edges"].astype(int)
    reference = np.zeros_like(w)
    optimal, lower = minimum_writes(w, edges, reference)
    zero = prescribed_msb(w, edges, reference)
    original = reconstruct(w, edges)
    reaches = active_nodes(w, edges)
    mandatory = (w % 2 == 1) & reaches

    def discrepancy(new):
        vectors = reconstruct(new, edges)
        sign = np.sign(np.sum(original * vectors, axis=1))
        error = float(np.max(np.abs(original - sign[:, None] * vectors)))
        assert error < 1e-13
        return error

    def hw(table):
        return sum(int(x).bit_count() for x in table.ravel())

    return {
        "three_leaf_exhaustion": small_exact_test(),
        "input_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "addresses": len(w),
        "rotations": w.shape[1],
        "shared_linear_feature_dimension": dictionary_dimension(w),
        "distinct_full_signatures": len(np.unique(w, axis=0)),
        "inactive_rotation_entries": int((~reaches).sum()),
        "active_angles_forcing_seven_bit_precision": int(mandatory.sum()),
        "rows_forcing_seven_bit_precision": int(
            np.count_nonzero(np.any(mandatory, axis=1))
        ),
        "all_zero_msb": {
            "feature_dimension": dictionary_dimension(zero),
            "changed_entries": int(np.count_nonzero(w != zero)),
            "max_projective_coordinate_error": discrepancy(zero),
            "table_bit_writes": hw(zero),
        },
        "minimum_direct_table_bit_writes": {
            "initial": hw(w),
            "optimal": lower,
            "changed_entries": int(np.count_nonzero(w != optimal)),
            "max_projective_coordinate_error": discrepancy(optimal),
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path)
    args = parser.parse_args()
    print(json.dumps(analyze(args.submission), indent=2))
