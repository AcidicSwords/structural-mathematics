"""Exact source-bound coordinates for the existing projective angle gauge.

The gauge itself is ``leaderboard_run/projective_words.py``.  This module
exposes its affine operator over GF(2), in explicitly lower-neighbour Gray
coordinates, for joint compiler constraints.  No floating point is used.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path

import numpy as np


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def split_tree(edges: np.ndarray) -> tuple[tuple[int, int], ...]:
    edges = np.asarray(edges)
    if edges.ndim != 2 or edges.shape[1] != 2 or not np.issubdtype(edges.dtype, np.integer):
        raise ValueError("Expected integer parent/child split pairs")
    m = len(edges)
    if not m:
        raise ValueError("At least one split is required")
    active = {0}
    for parent, child in edges.tolist():
        if parent not in active or child in active or not 0 <= child <= m:
            raise ValueError("A split must introduce a fresh child from an active parent")
        active.add(child)
    continuation = {orbital: m + orbital for orbital in range(m + 1)}
    result = [None] * m
    for i in reversed(range(m)):
        parent, child = map(int, edges[i])
        result[i] = continuation[parent], continuation.pop(child)
        continuation[parent] = i
    if continuation != {0: 0}:
        raise ValueError("The splits do not form the stipulated rooted tree")
    return tuple(result)


def lower_gray(words: np.ndarray, bits: int) -> np.ndarray:
    """gamma_0=w_0; gamma_j=w_j XOR w_{j-1}, not the upper-neighbour convention."""
    return (np.asarray(words, dtype=np.int64) ^ (np.asarray(words, dtype=np.int64) << 1)) & ((1 << bits) - 1)


def from_lower_gray(gray: np.ndarray, bits: int) -> np.ndarray:
    gray = np.asarray(gray, dtype=np.int64)
    value = np.zeros_like(gray)
    previous = np.zeros_like(gray)
    for bit in range(bits):
        previous ^= (gray >> bit) & 1
        value |= previous << bit
    return value


def valuations(words: np.ndarray, bits: int) -> np.ndarray:
    """v2 on nonzero words; sentinel bits on zero (never an active selector)."""
    words = np.asarray(words, dtype=np.int64)
    result = np.full(words.shape, bits, dtype=np.int64)
    for bit in reversed(range(bits)):
        result[(words >> bit) & 1 == 1] = bit
    return result


@dataclass
class GrayGauge:
    words: np.ndarray
    edges: np.ndarray
    bits: int = 7

    def __post_init__(self):
        self.words = np.asarray(self.words)
        self.edges = np.asarray(self.edges)
        self.children = split_tree(self.edges)
        if (self.bits < 2 or self.words.ndim != 2 or self.words.shape[1] != len(self.children)
                or not np.issubdtype(self.words.dtype, np.integer)
                or np.any(self.words < 0) or np.any(self.words >= 1 << self.bits)):
            raise ValueError("Expected a finite integer word table with one column per split")
        self.words = self.words.astype(np.int64, copy=True)
        self.period = 1 << self.bits
        self.half = self.period // 2
        self.base_gray = lower_gray(self.words, self.bits)
        self.readout = (self.base_gray >> (self.bits - 1)) & 1
        reflected_readout = (lower_gray((-self.words) % self.period, self.bits) >> (self.bits - 1)) & 1
        self.choose_right = reflected_readout ^ self.readout
        self.v2 = valuations(self.words, self.bits)

    @classmethod
    def from_npz(cls, path: Path, bits: int = 7):
        with np.load(path, allow_pickle=False) as data:
            return cls(data["angle_words"], data["tree_edges"], bits)

    def sign_masks(self, address: int) -> list[int]:
        """Unnormalised node signs as GF(2) linear forms in the m readout deltas."""
        m = len(self.children)
        result = [0] * (2 * m + 1)
        for i in reversed(range(m)):
            left, right = self.children[i]
            selected = right if self.choose_right[address, i] else left
            result[i] = (1 << i) ^ result[selected]
        return result

    def gray_masks(self, address: int) -> tuple[tuple[int, ...], ...]:
        """For each word and Gray bit, a mask whose parity gives its change."""
        signs = self.sign_masks(address)
        result = []
        for i, (left, right) in enumerate(self.children):
            masks = [0] * self.bits
            masks[-1] = 1 << i
            v = int(self.v2[address, i])
            if v < self.bits - 2:
                masks[v + 1] = signs[left] ^ signs[right]
            result.append(tuple(masks))
        return tuple(result)

    def binary_masks(self, address: int) -> tuple[tuple[int, ...], ...]:
        result = []
        for masks in self.gray_masks(address):
            accumulator, row = 0, []
            for mask in masks:
                accumulator ^= mask
                row.append(accumulator)
            result.append(tuple(row))
        return tuple(result)

    def apply(self, deltas: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Apply the affine Gray operator; return words, uniform leaf sign, node signs.

        Every address has independent GF(2) variables.  Deltas change the top
        lower-Gray bit.  The root sign is zero; every leaf has the returned row sign.
        """
        deltas = np.asarray(deltas)
        if deltas.shape != self.words.shape or np.any((deltas != 0) & (deltas != 1)):
            raise ValueError("One Boolean readout delta is required per source word")
        n, m = self.words.shape
        signs = np.zeros((n, 2 * m + 1), dtype=np.uint8)
        for i in reversed(range(m)):
            left, right = self.children[i]
            signs[:, i] = deltas[:, i].astype(np.uint8) ^ np.where(
                self.choose_right[:, i], signs[:, right], signs[:, left])
        row_sign = signs[:, 0].copy()
        signs ^= row_sign[:, None]
        new_gray = self.base_gray ^ (deltas.astype(np.int64) << (self.bits - 1))
        for i, (left, right) in enumerate(self.children):
            reflection = signs[:, left] ^ signs[:, right]
            for bit in range(1, self.bits - 1):
                new_gray[:, i] ^= (reflection.astype(np.int64) * (self.v2[:, i] == bit - 1)) << bit
        result = from_lower_gray(new_gray, self.bits)
        return result, row_sign, signs

    def inactive(self) -> tuple[np.ndarray, np.ndarray]:
        """Exact zero-amplitude incoming nodes and final leaves for the actual tree."""
        n, m = self.words.shape
        active = np.zeros((n, m + 1), dtype=bool)
        active[:, 0] = True
        inactive = np.zeros_like(self.words, dtype=bool)
        for i, (parent, child) in enumerate(self.edges):
            incoming = active[:, parent].copy()
            inactive[:, i] = ~incoming
            active[:, child] = incoming & ~np.isin(self.words[:, i], [0, self.half])
            active[:, parent] = incoming & ~np.isin(self.words[:, i], [self.period // 4, 3 * self.period // 4])
        return inactive, ~active


def signed_monomials(exponents: np.ndarray, degree: int) -> np.ndarray:
    exponents = np.asarray(exponents, dtype=np.int64)
    result = np.zeros(exponents.shape + (degree,), dtype=np.int64)
    reduced = exponents % (2 * degree)
    np.put_along_axis(result, (reduced % degree)[..., None], np.where(reduced < degree, 1, -1)[..., None], axis=-1)
    return result


def trig_twice(words: np.ndarray, bits: int) -> tuple[np.ndarray, np.ndarray]:
    """2 cos and 2 sin in Z[z]/(z^(2^(bits-1))+1), z=exp(2*pi*i/2^bits)."""
    degree = 1 << (bits - 1)
    quarter = degree // 2
    words = np.asarray(words, dtype=np.int64)
    cosine = signed_monomials(words, degree) + signed_monomials(-words, degree)
    sine = signed_monomials(words - quarter, degree) - signed_monomials(-words - quarter, degree)
    return cosine, sine


def exact_orbitals(words: np.ndarray, edges: np.ndarray, bits: int) -> tuple[np.ndarray, np.ndarray]:
    """Independent exact ring evaluation; denominators are powers of two by leaf.

    The ring coefficients and recorded denominator exponents are exact.  The
    int64 implementation refuses trees whose conservative coefficient bound can
    overflow.  There is no comparison of floating trigonometric approximations.
    """
    words = np.asarray(words, dtype=np.int64)
    split_tree(edges)
    n, m = words.shape
    degree = 1 << (bits - 1)
    depth = np.zeros(m + 1, dtype=np.int64)
    for parent, child in edges:
        depth[parent] += 1
        depth[child] = depth[parent]
    if int(depth.max()) > 60:
        raise ValueError("Use arbitrary precision for this tree: the int64 bound is insufficient")
    out = np.zeros((n, m + 1, degree), dtype=np.int64)
    out[:, 0, 0] = 1
    slots = np.arange(degree)[None, :]

    def shift(coefficients, exponent):
        source = slots - exponent[:, None]
        return np.take_along_axis(coefficients, source % degree, axis=1) * (1 - 2 * ((source // degree) & 1))

    for i, (parent, child) in enumerate(edges):
        before = out[:, parent, :].copy()
        word = words[:, i]
        out[:, parent, :] = shift(before, word) + shift(before, -word)
        out[:, child, :] = shift(before, word - degree // 2) - shift(before, -word - degree // 2)
    return out, depth
