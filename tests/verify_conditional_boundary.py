"""Replay the conditional boundary example and its smallest adverse cases."""
import json
import sys
from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, gcd
from pathlib import Path

from sympy import Matrix, diag, eye, ones, zeros

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.conditional_boundary import (CenterCertificate, Split, acquire_center, check_center,
                                      quotient_or_split, thin_mixture)


def requires_rejection(operation):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError("invalid witness accepted")


def gram_support(source):
    F, T = Matrix(source["site_features"]), Matrix(source["target_columns"])
    # The stored fixture has full row rank and includes its count row.
    assert F.rank() == F.rows and all(x == 1 for x in F.row(0))
    W = (F * F.T).inv() * T
    a = F.T * W
    # The same normal lift has a certificate for a redundant feature.
    extended_F = F.col_join(F.row(1))
    extended_T = T.col_join(T.row(1))
    extended_W = W.col_join(zeros(1, T.cols))
    assert extended_F.rank() < extended_F.rows
    assert extended_F.T * extended_W == a and extended_F * a == extended_T
    S = diag(*T.row(0)) - a.T * a
    directions = S.nullspace()
    signature = [tuple(v[j] for v in directions) for j in range(T.cols)]
    masks = [[j for j, sig in enumerate(signature)
              if sig == tuple((a.row(i) * v)[0] for v in directions)] for i in range(F.cols)]
    # Independent exact oracle: the count row requires a permutation.
    assert list(T.row(0)) == [1] * F.cols and F.cols == T.cols
    lawful = [p for p in permutations(range(T.cols))
              if all(T[h, p[i]] == F[h, i] for h in range(F.rows) for i in range(F.cols))]
    assert [sorted({p[i] for p in lawful}) for i in range(F.cols)] == masks
    assert all(S[i, i] == Q(2, 3) for i in range(T.cols))
    crossed = sum(p[0] % 3 == p[3] % 3 for p in lawful)
    assert crossed == 12 and len(lawful) == 36
    return masks, {"redundant_normal_lift": True, "gram_rank": S.rank(), "masks": masks, "permutations_checked": 720,
                   "uncoupled_count": len(lawful), "crossing_equality_count": crossed}


def check_categorical_moments():
    # A distinct oracle reads each row as a label. Check the full Gram
    # and the two scalar observations independently on a rational grid.
    row, col = ones(1, 2), ones(2, 1)
    tested = realized = 0
    for entries in product((0, Q(1, 2), 1), repeat=4):
        if sum(entries) != 2:
            continue
        X = Matrix(2, 2, entries)
        c = row * X
        G = X.T * X
        labeled = all(list(X.row(i)) in ([0, 1], [1, 0]) for i in range(2))
        assert labeled == (G == diag(*c)) == (G.trace() == 2 and (row * G * col)[0] == 2)
        tested += 1
        realized += labeled

    signed = 2 * ones(3) / 3 - eye(3)
    assert ones(1, 3) * signed == ones(1, 3) and signed.T * signed == eye(3)
    assert signed[0, 0] == -Q(1, 3)
    missing_site = Matrix([1, 0])
    assert ones(1, 2) * missing_site == missing_site.T * missing_site == ones(1)
    assert missing_site.row(1) == zeros(1)
    # Dropping either scalar reading admits a different false positive.
    bunched = Matrix([[1, 1], [0, 0]])
    diffuse = ones(2) / 2
    gram = bunched.T * bunched
    assert gram.trace() == 2 and (row * gram * col)[0] == 4
    gram = diffuse.T * diffuse
    assert gram.trace() == 1 and (row * gram * col)[0] == 2
    return {"mass_two_grid_cases": tested, "labeled_grid_cases": realized,
            "signed_diagonal": str(signed[0, 0]), "missing_site_row_sum": 0}


def dirac(i, n):
    return tuple(int(b == i) for b in range(n))


def check_games(source, masks):
    labels = masks[source["queried_site"]]
    outputs = source["output_by_label"]
    observed = sorted({outputs[i] for i in labels})
    rows = [dirac(observed.index(outputs[i]), len(observed)) for i in labels]
    menu = list(product((0, 1), repeat=len(observed)))
    data = source["supported_event_certificate"]
    stored = CenterCertificate(tuple(data["center"]), Q(data["radius"]), tuple(map(tuple, data["atoms"])))
    assert check_center(rows, menu, stored) == Q(2, 3)
    computed = acquire_center(rows, menu)
    assert computed.radius == Q(2, 3) and list(computed.center) == [Q(1, 3)] * 3
    assert len(computed.atoms) == 3
    active_rows = sorted({i for i, _, _ in computed.atoms})
    assert acquire_center([rows[i] for i in active_rows], menu).radius == computed.radius
    for pair in combinations(rows, 2):
        assert acquire_center(pair, menu).radius == Q(1, 2)
    assert Q(1, 2) < Q(3, 5) < computed.radius
    skew = acquire_center([rows[0], rows[1], (0, Q(1, 4), Q(3, 4))], menu)
    # The three singleton floors sum to 11/4 - 3e <= 1. Equality
    # fixes every center coordinate, and all event tests pass there.
    assert skew.radius == Q(7, 12) and skew.center == (Q(5, 12), Q(5, 12), Q(1, 6))

    # The fourth output really is reachable without the site condition.
    ambient_rows = [dirac(j, 4) for j in outputs]
    all_events = list(product((0, 1), repeat=4))
    four = CenterCertificate((Q(1, 4),) * 4, Q(3, 4),
                             tuple((i, 1 << (3 - i), Q(1, 4)) for i in range(4)))
    assert check_center(ambient_rows, all_events, four) == Q(3, 4)
    assert computed.radius < Q(7, 10) < four.radius

    # On a one-dimensional detector chart every endpoint pair controls the radius.
    narrow = [(0, Q(1, 2), 1), (1, Q(1, 2), 0)]
    line = acquire_center(rows, narrow)
    assert line.radius == Q(1, 2) and len(line.atoms) == 2 and sum(bool(w) for w in line.center) <= 2
    # All mixtures with mean 1/2 in this chart agree on the menu.
    assert acquire_center([(0, 1, 0), (Q(1, 2), 0, Q(1, 2))], narrow).radius == 0
    assert acquire_center([(0, 1, 0), (Q(1, 2), 0, Q(1, 2))], menu).radius == Q(1, 2)
    assert acquire_center([(1,)], [(0,), (1,)]).radius == 0
    constant = acquire_center(rows, [(Q(1, 2),) * 3])
    assert constant.radius == 0 and len(constant.atoms) == 1

    # Independent finite sweep: any two laws have their midpoint as a TV center.
    laws = [(Q(a, 2), Q(b, 2), Q(2 - a - b, 2)) for a in range(3) for b in range(3 - a)]
    for p, q in combinations(laws, 2):
        radius = sum(abs(x - y) for x, y in zip(p, q)) / 4
        assert acquire_center([p, q], menu).radius == radius
    shortened = thin_mixture([Q(1, 3)] * 3, [(0,), (1,), (2,)], [0, 1, 0])
    assert sum(shortened) == 1 and sum(w * i for i, w in enumerate(shortened)) == 1
    assert shortened[1] >= Q(1, 3) and sum(bool(w) for w in shortened) <= 2
    requires_rejection(lambda: check_center(rows, menu, replace(stored, radius=Q(3, 5))))
    requires_rejection(lambda: check_center(rows, menu, replace(stored, center=(1, 0, 0))))
    requires_rejection(lambda: check_center(rows, menu, replace(stored, atoms=((0, 4, 1),))))
    requires_rejection(lambda: check_center(rows, menu, replace(stored, atoms=((-1, 4, 1),))))
    requires_rejection(lambda: check_center([rows[0], rows[0], rows[2]], menu, stored))
    requires_rejection(lambda: check_center(rows, [narrow[0]], stored))
    requires_rejection(lambda: acquire_center([(1, 1)], [(0, 0), (1, 1)]))
    return {"supported_TV": str(computed.radius), "ambient_TV": str(four.radius),
            "every_pair_TV": "1/2", "line_radius": str(line.radius), "dual_atoms": len(computed.atoms),
            "skew_radius": str(skew.radius),
            "two_row_oracle_cases": len(list(combinations(laws, 2)))}


def check_ordered_cores():
    # Two independent detector contracts on R. At grade 0 of each
    # contract its own pair demands z <= 0 and z >= 1. Grade 1 relaxes
    # both bounds. The other pair always admits every z.
    def feasible(chosen, chart, grade):
        lows, highs = [], []
        for i in chosen:
            if i // 2 == chart:
                (lows if i % 2 else highs).append(1 - grade if i % 2 else grade)
        return not lows or not highs or max(lows) <= min(highs)

    full = range(4)
    subsets = [s for n in range(5) for s in combinations(full, n)]
    def preserves(s, charts):
        return all(feasible(s, h, g) == feasible(full, h, g) for h in charts for g in (0, 1))
    sizes = [min(len(s) for s in subsets if preserves(s, [h])) for h in range(2)]
    joint = [s for s in subsets if preserves(s, range(2))]
    assert sizes == [2, 2] and joint == [(0, 1, 2, 3)]

    # Independent interval intersection for every sampled tolerance. The
    # actual dual picks the two endpoint sources from 97 different rows.
    scale = 96
    rates = [Q(i, scale) for i in range(scale + 1)]
    rows = [(1 - x, x) for x in rates]
    menu = [(1, 0), (0, 1)]
    receipt = acquire_center(rows, menu)
    active = sorted({i for i, _, _ in receipt.atoms})
    assert active == [0, scale] and receipt.radius == Q(1, 2)
    selected = [rates[i] for i in active]
    for e in rates:
        full_ok = max(x - e for x in rates) <= min(x + e for x in rates)
        small_ok = max(x - e for x in selected) <= min(x + e for x in selected)
        assert full_ok == small_ok == (e >= receipt.radius)

    # Pinning one center after a deletion distinguishes every tangent.
    for j in range(8):
        failed = [k for k in range(8) if 2 * k * j - k**2 > j**2 - 1]
        assert failed == [j]
    return {"single_chart_minima": sizes, "joint_minimum": len(joint[0]), "subsets_checked": len(subsets),
            "line_sources": len(rows), "line_core": active, "tolerances_replayed": len(rates),
            "individually_pinned_halfplanes": 8}


def check_implicit_sources(length):
    # For each terminal bit, store the best score of a legal prefix
    # ending in that bit, and a predecessor attaining that score.
    assert length >= 2 and length % 2 == 0
    rows, assignments = [], []
    evaluations = 0
    for sign in (-1, 1):
        scores = [0, sign]
        parents = []
        for _ in range(1, length):
            best, previous = [], []
            for bit in (0, 1):
                candidates = []
                for left in ((0,) if bit else (0, 1)):
                    candidates.append((scores[left] + sign * bit, left))
                    evaluations += 1
                value, parent = max(candidates)
                best.append(value)
                previous.append(parent)
            scores = best
            parents.append(previous)
        word = [max((0, 1), key=scores.__getitem__)]
        for previous in reversed(parents):
            word.append(previous[word[-1]])
        word.reverse()
        assert all(a + b <= 1 for a, b in zip(word, word[1:]))
        assert scores[word[-1]] == sign * sum(word)
        rate = Q(sum(word), length)
        rows.append((1 - rate, rate))
        assignments.append("".join(map(str, word)))

    # Pair adjacent positions: at most one bit per pair can be set.
    # Both endpoint witnesses attain these universal bounds.
    assert rows == [(1, 0), (Q(1, 2), Q(1, 2))]
    menu = [(1, 0), (0, 1)]
    receipt = acquire_center(rows, menu)
    assert check_center(rows, menu, receipt) == Q(1, 4) and receipt.center == (Q(3, 4), Q(1, 4))
    # Independent exact count of legal words, by placing k separated ones.
    total = sum(comb(length - k + 1, k) for k in range(length // 2 + 1))
    prev, curr = 1, 2
    for _ in range(2, length + 1):
        prev, curr = curr, prev + curr
    assert total == curr and evaluations == 6 * (length - 1)
    return {"sites": length, "admissible_sources": total, "initial_scores": 4,
            "legal_transition_evaluations": evaluations, "attaining_assignments": assignments,
            "center_probability_one": str(receipt.center[1]), "radius": str(receipt.radius)}


def run_word(edges, terminal, steps, modulus=None):
    values = terminal
    terms = 0
    for _ in range(steps):
        following = []
        for row in edges:
            value = 0
            for j, multiplicity in row:
                value += multiplicity * values[j]
                terms += 1
            following.append(value if modulus is None else value % modulus)
        values = following
    return values, terms


def check_counting(source, masks):
    n = len(masks[source["queried_site"]])
    copies, steps = source["copies_per_supported_label"], source["word_length"]
    labels = [c for c in range(n) for _ in range(copies)]
    edges = [[(c * copies + (h + 1) % copies, 2),
              (((c + 1) % n) * copies + (h + c) % copies, 1)]
             for c in range(n) for h in range(copies)]
    reduced = quotient_or_split(edges, labels)
    assert not isinstance(reduced, Split)
    values, terms = run_word(edges, [int(c == 0) for c in labels], steps)
    compact, retained = run_word(reduced, [int(c == 0) for c in range(n)], steps)
    assert values == [compact[c] for c in labels]
    # Independent coefficient oracle for (2 + z)^steps modulo z^n - 1.
    assert all(value == sum(comb(steps, j) * 2**(steps - j) for j in range(steps + 1)
                            if (c + j) % n == 0) for c, value in enumerate(compact))
    # A second arithmetic carrier. Every row sums to three, so all answers
    # lie in [0, 3**steps]. Two independent residues identify each integer.
    m, k = 1_000_003, 1_000_033
    assert gcd(m, k) == 1 and m * k > 3**steps
    residues = [run_word(reduced, [int(c == 0) for c in range(n)], steps, modulus)[0]
                for modulus in (m, k)]
    lifted = [x + m * ((y - x) * pow(m, -1, k) % k) for x, y in zip(*residues)]
    assert lifted == compact and all(0 <= x <= 3**steps for x in lifted)
    assert 0 % m == m % m and m <= 3**steps
    altered = [list(row) for row in edges]
    target, weight = altered[1][1]
    altered[1][1] = (target, weight + 1)
    assert quotient_or_split(altered, labels) == Split(0, 1, 1, 1, 2)
    assert quotient_or_split([], []) == ()
    assert quotient_or_split([[(0, 1), (0, 2)]], [0]) == (((0, 3),),)
    requires_rejection(lambda: quotient_or_split([[(1, 1)]], [0]))
    requires_rejection(lambda: quotient_or_split([[]], [1]))
    # A hidden equality pin cannot be integrated separately along both arms.
    assert sum(x * y for x, y in zip((1, 0), (0, 1))) == 0
    assert sum((1, 0)) * sum((0, 1)) == 1
    return {"states": len(edges), "classes": len(reduced), "steps": steps,
            "source_edges_checked": sum(map(len, edges)), "sparse_dp_terms": terms,
            "quotient_dp_terms": retained, "terminal_counts": compact,
            "max_terminal_bits": max(compact).bit_length(),
            "crt_moduli": [m, k], "count_upper_bound": 3**steps}


def main():
    source = json.loads((ROOT / "examples/conditional_boundary.json").read_text(encoding="utf-8"))
    masks, gram = gram_support(source)
    print(json.dumps({"categorical": check_categorical_moments(), "support": gram, "centers": check_games(source, masks), "cores": check_ordered_cores(),
                      "implicit_sources": check_implicit_sources(source["nonadjacent_path_sites"]),
                      "counting": check_counting(source, masks)}, indent=2))


if __name__ == "__main__":
    main()
