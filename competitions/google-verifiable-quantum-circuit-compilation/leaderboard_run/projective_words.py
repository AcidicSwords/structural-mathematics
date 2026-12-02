"""Plant one chosen Boolean address predicate per Givens word, at fixed precision."""

from __future__ import annotations

import numpy as np


def split_tree(edges):
    """Index parent and child continuations in a tree that splits e_0."""
    edges = np.asarray(edges)
    if edges.ndim != 2 or edges.shape[1] != 2 or not np.issubdtype(edges.dtype, np.integer):
        raise ValueError("Expected an integer matrix with two orbital indices per split")
    count = len(edges)
    active = {0}
    for parent, child in edges:
        if parent not in active or child in active or not 0 <= child <= count:
            raise ValueError("Each split must introduce one fresh child from a populated parent")
        active.add(child)
    # Leaf continuation indices start at count.
    continuation = {i: count + i for i in range(count + 1)}
    children = [None] * count
    for i in reversed(range(count)):
        parent, child = edges[i]
        children[i] = continuation[parent], continuation.pop(child)
        continuation[parent] = i
    return children


def plant(words, edges, predicates, read_bit):
    """Return equivalent words and row signs with read_bit(new_words) == predicates.

    read_bit is a lookup array indexed by the angle word. It must change sign
    under a half turn. Tables, including axial words, use exact integer arithmetic.
    """
    words, predicates, read_bit = map(np.asarray, (words, predicates, read_bit))
    children = split_tree(edges)
    if (words.ndim != 2 or not children or words.shape[1] != len(children)
            or not np.issubdtype(words.dtype, np.integer) or predicates.shape != words.shape):
        raise ValueError("Expected equally sized word and predicate tables matching the splits")
    period = len(read_bit)
    if (read_bit.ndim != 1 or period < 2 or period & (period - 1)
            or np.any((read_bit != 0) & (read_bit != 1))
            or np.any(read_bit[:period//2] == read_bit[period//2:])):
        raise ValueError("The readout must be Boolean and flip on every half turn")
    if np.any((words < 0) | (words >= period)) or np.any((predicates != 0) & (predicates != 1)):
        raise ValueError("Word or predicate outside its finite range")
    words = words.astype(np.int64)
    read_bit = read_bit.astype(bool)
    requested = predicates.astype(bool)
    direct = read_bit[words]
    selects_right = read_bit[(-words) % period] ^ direct
    n, m = words.shape
    # First fix every leaf sign to +1. An overall sign then enforces the root input.
    signs = np.zeros((n, 2 * m + 1), dtype=bool)
    for i in reversed(range(m)):
        left, right = children[i]
        signs[:, i] = direct[:, i] ^ requested[:, i] ^ np.where(
            selects_right[:, i], signs[:, right], signs[:, left])
    negative = signs[:, 0].copy()
    signs ^= negative[:, None]
    result = np.empty_like(words)
    for i, (left, right) in enumerate(children):
        reflect = signs[:, left] ^ signs[:, right]
        half_turn = signs[:, i] ^ signs[:, left]
        result[:, i] = (np.where(reflect, -words[:, i], words[:, i]) +
                        half_turn.astype(np.int64) * (period // 2)) % period
    if not np.array_equal(read_bit[result], requested):
        raise ArithmeticError("Constructed words do not expose the requested predicates")
    return result, negative
