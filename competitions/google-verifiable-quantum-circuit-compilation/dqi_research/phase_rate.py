"""Exact loss and a realizing partition for 705/706-bit mask-independent DQI readouts."""

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import comb, sqrt
from pathlib import Path
from random import Random

import numpy as np

from error_ranking import ErrorRanking

SHAPE = (0, 1, 2, 4, 8, 15)
RANKING = ErrorRanking(4095, 4095, 35)
TOTAL = RANKING.offsets[-1]
SHELL = TOTAL - RANKING.offsets[-2]


def walsh_mass(points, dimension):
    return Fraction(
        sum(
            abs(sum(1 - 2 * ((m & x).bit_count() % 2) for x in points))
            for m in range(1 << dimension)
        ),
        1 << dimension,
    )


def small_fibers():
    rows = {}
    for n in (2, 4, 6, 8):
        best = Fraction()
        checked = 0
        for rank in range((n - 1).bit_length(), n):
            basis = [0, *(1 << j for j in range(rank))]
            rest = sorted(set(range(1 << rank)) - set(basis))
            for extra in combinations(rest, n - len(basis)):
                best = max(best, walsh_mass([*basis, *extra], rank))
                checked += 1
        assert 4 * best <= n + 3
        rows[n] = {"max_mean_absolute_character_sum": str(best), "forms": checked}
    assert walsh_mass(SHAPE, 4) == Fraction(9, 4)
    return rows


class PhasePartition:
    """Label and enumerate each singleton, triple, or affine six-point fiber."""

    def __init__(self, bits):
        if bits not in (705, 706):
            raise ValueError("This construction covers 705 and 706 bits")
        self.labels = 1 << bits
        loss = TOTAL - self.labels
        # 5G + 2H = loss and 6G + 3H <= SHELL. One six-point pack per
        # nonzero high nibble in each 4095-word row of final amplitudes.
        g = max(0, (3 * loss - 2 * SHELL + 2) // 3)
        self.sixes = g + (loss - g) % 2
        self.triples = (loss - 5 * self.sixes) // 2
        self.early = TOTAL - SHELL
        if not (
            0 <= self.sixes <= SHELL // 4095 * 255
            and self.triples >= 0
            and 6 * self.sixes + 3 * self.triples <= SHELL
            and 5 * self.sixes + 2 * self.triples == loss
        ):
            raise ArithmeticError("Partition does not fit")

    def removed_before(self, position):
        # position counts the shell entries preceding a boundary.
        row, rem = divmod(position, 4095)
        before = min(self.sixes, 255 * row)
        batches = min(255, self.sixes - before)
        done = min(batches, max(0, (rem + 1) // 16 - 1))
        partial = (
            sum(16 * (done + 1) + x <= rem for x in SHAPE) if done < batches else 0
        )
        return 6 * (before + done) + partial

    def encode(self, index):
        if not 0 <= index < TOTAL:
            raise ValueError("Invalid error rank")
        if index < self.early:
            return index
        pos = index - self.early
        row, ix = divmod(pos, 4095)
        high, low = divmod(ix + 1, 16)
        group = 255 * row + high - 1
        if high and group < self.sixes and low in SHAPE:
            return self.early + group
        kept = pos - self.removed_before(pos)
        if kept < 3 * self.triples:
            return self.early + self.sixes + kept // 3
        return self.early + self.sixes + kept - 2 * self.triples

    def select_kept(self, k):
        # Binary search on an integer interval larger than sys.maxsize.
        lo, hi = 0, SHELL - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if mid + 1 - self.removed_before(mid + 1) <= k:
                lo = mid + 1
            else:
                hi = mid
        return self.early + lo

    def decode(self, label):
        if not 0 <= label < self.labels:
            raise ValueError("Invalid sketch label")
        if label < self.early:
            return [label]
        offset = label - self.early
        if offset < self.sixes:
            row, bank = divmod(offset, 255)
            first = self.early + 4095 * row + 16 * (bank + 1) - 1
            return [first + x for x in SHAPE]
        offset -= self.sixes
        if offset < self.triples:
            return [self.select_kept(3 * offset + j) for j in range(3)]
        return [self.select_kept(offset + 2 * self.triples)]


def host_weights():
    # Same symmetric Jacobi matrix as optimal_dqi_weights in the organizer verifier.
    k = np.arange(36)
    diagonal = k * (4096 - 2 * 2016) / sqrt(2016 * (4096 - 2016))
    side = np.sqrt(k[1:] * (4095 - k[1:] + 1))
    mat = np.diag(diagonal) + np.diag(side, 1) + np.diag(side, -1)
    _, vec = np.linalg.eigh(mat)
    w = vec[:, -1]
    return w**2 / (w @ w)


def exercise(part, rng):
    label_starts = [
        0,
        part.early,
        part.early + part.sixes,
        part.early + part.sixes + part.triples,
        part.labels,
    ]
    labels = {
        i
        for start in label_starts
        for i in (start - 1, start, start + 1)
        if 0 <= i < part.labels
    }
    for a, b in zip(label_starts, label_starts[1:]):
        if a < b:
            labels.update(rng.randrange(a, b) for _ in range(24))
    for label in labels:
        group = part.decode(label)
        assert len(group) == len(set(group))
        assert all(part.encode(i) == label for i in group)
        if len(group) == 6:
            words = [RANKING.decode(i) for i in group]
            assert all(
                w[:-1] == words[0][:-1] and w[-1][0] == words[0][-1][0] for w in words
            )
            assert [w[-1][1] ^ words[0][-1][1] for w in words] == list(SHAPE)
    return len(labels)


def full_small_optimum():
    # Independent enumeration of every partition into exactly M nonempty
    # messages and its best receiver for each mask; seven distinct 3-bit words.
    points = list(range(7))
    answer = {}

    def visit(groups, i):
        if i == len(points):
            loss = sum(Fraction(len(c) - walsh_mass(c, 3), 2) for c in groups) / len(
                points
            )
            k = len(groups)
            answer[k] = min(answer.get(k, Fraction(1)), loss)
            return
        for g in groups:
            g.append(points[i])
            visit(groups, i + 1)
            g.pop()
        visit([*groups, [points[i]]], i + 1)

    visit([], 0)
    for k in (3, 5, 7):
        assert answer[k] == Fraction(3 * (7 - k), 8 * 7)
    return {str(k): str(v) for k, v in sorted(answer.items())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    probs = host_weights()
    out = {
        "even_fiber_certificates": small_fibers(),
        "tiny_minima": full_small_optimum(),
        "exact_width": (TOTAL - 1).bit_length(),
        "max_weight_probability": float(probs[-1]),
        "rank_count_sha256": sha256(str(TOTAL).encode()).hexdigest(),
        "sketches": {},
    }
    assert SHELL == comb(4095, 35) * 4095**35
    for bits in (705, 706):
        part = PhasePartition(bits)
        shell_factor = Fraction(3 * (TOTAL - part.labels), 8 * SHELL)
        out["sketches"][bits] = {
            "times_max_weight_probability": str(shell_factor),
            "optimal_mean_phase_error": float(probs[-1] * float(shell_factor)),
            "sampled_inverse_classes": exercise(part, Random(1700 + bits)),
        }
    args.receipt.write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8", newline="\n"
    )


if __name__ == "__main__":
    main()
