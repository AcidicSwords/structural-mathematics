"""Recompute source-bound certificates; use --output only for a fresh receipt."""
import argparse
import json
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from random import Random
from santa_interfaces import (Puzzle, initial, abstract_initial, replay, step,
    abstract_bfs, concrete_bfs, lift_plan, release_hierarchy, tight_frontier,
    abstract_moves, Availability)
from quantum_interfaces import (PIN, SOURCE, audit, pinned, digest, active_macro,
    quartic_obstruction, complementary_pairs, degree, coordinate_anf, mobius)


def test_santa(repo):
    root = "competitions/santa-2026/"
    guide = pinned(repo, root + "CUT_INTERFACES.md").decode()
    reference = json.loads(pinned(repo, root + "certificates/exact_santa.json"))
    reference = {row["id"]: row for row in reference}
    # These are literal small fixtures in the pinned competition chapter.
    assert "scored_0676 the single input is 11, the bound is 14 and the targets are 3, 4, 6 and 7" in guide
    assert "scored_0883 a two-helper search from 10 excludes every six-write solution for targets 6, 9, 11 and 13 under limit 13" in guide
    fixtures = {
        "scored_0676": Puzzle((11,), frozenset({3, 4, 6, 7}), 14),
        "scored_0883": Puzzle((10,), frozenset({6, 9, 11, 13}), 13),
        "joint_order_strict": Puzzle((2,), frozenset({5, 6, 7}), 9),
        "bounded_memory": Puzzle((1,), frozenset({6, 7, 11}), 12, 2),
        "persistent_comparison": Puzzle((1,), frozenset({6, 7, 11}), 12, 48),
    }
    rows = {}
    for name, p in fixtures.items():
        moves, admitted = abstract_bfs(p)
        program = lift_plan(p, moves)
        record = replay(p, program)
        n = len(program)
        if name.startswith("scored_"):
            ref = reference[name]
            if ref["optimum"] != n or replay(p, ref["program"])["instructions"] != n:
                raise AssertionError("Archived source witness mismatch")
        hierarchy = [release_hierarchy(p, abstract_initial(p), k)
                     for k in range(1, len(p.targets) + 1)]
        prices = [h["lower"] for h in hierarchy]
        tight = tight_frontier(p, 2)
        assert prices == sorted(prices) and prices[-1] == n
        assert tight["certified_lower"] <= n
        rows[name] = {"source_sha256": p.binding(), "minimum": n,
                      "direct_bfs_states": admitted, "program": program,
                      "utf8_bytes": record["utf8_bytes"],
                      "prices": prices, "pair_probes": hierarchy[1]["receiver_probes"],
                      "tight": tight}
    assert rows["scored_0883"]["prices"] == [5, 6, 6, 7]
    assert rows["scored_0883"]["tight"]["certified_lower"] == 7
    assert rows["joint_order_strict"]["prices"] == [4, 5, 5]
    assert rows["bounded_memory"]["minimum"] == 7
    assert rows["persistent_comparison"]["minimum"] == 5
    p = Puzzle((2,), frozenset({2, 4, 8}), 8)
    overwrite = [["+", 0, 0, 0], ["+", 0, 0, 0]]
    assert replay(p, overwrite)["instructions"] == 2
    assert replay(p, overwrite + [["/", 0, 0, 0]])["instructions"] == 3
    for bad in (overwrite[:1], overwrite + [overwrite[-1]],
                [["+", 0, 1, 0]], [["-", 0, 0, 0]], [["/", True, 0, 0]]):
        try:
            replay(p, bad)
        except ValueError:
            continue
        raise AssertionError("Invalid program was accepted")
    tiny = 0
    for start_size in (1, 2):
        for seed in combinations_with_replacement(range(1, 5), start_size):
            for mask in range(16):
                targets = frozenset(i + 1 for i in range(4) if mask >> i & 1)
                p = Puzzle(seed, targets, 4, 2)
                concrete, _ = concrete_bfs(p)
                abstract, _ = abstract_bfs(p)
                if concrete is None:
                    assert abstract is None
                else:
                    assert len(concrete) == len(abstract)
                    assert replay(p, lift_plan(p, abstract))["instructions"] == len(concrete)
                tiny += 1
    # Consistency test over states, not just initial puzzle values.
    consistency = 0
    p = Puzzle((1,), frozenset(range(1, 6)), 5, 2)
    prices = {}
    def h(s):
        if s not in prices:
            prices[s] = release_hierarchy(p, s, 2)["lower"]
        return prices[s]
    for capacity in (1, 2):
        for present in combinations(range(1, 6), capacity):
            for mask in range(32):
                seen = frozenset(i + 1 for i in range(5) if mask >> i & 1)
                state = Availability(frozenset(present), seen)
                if not state.values <= seen:
                    continue
                for _, nxt in abstract_moves(p, state, include_self=True):
                    assert h(state) <= 1 + h(nxt)
                    consistency += 1
    return {"rows": rows, "tiny_labelled_vs_abstract": tiny,
            "consistency_edges": consistency, "source_chapter_sha256": digest(guide.encode())}


def test_quartic():
    # Exhaust all two-dimensional transverse spaces, independently generated
    # from unordered pairs of 6-bit vectors. Each space has three nonzero points.
    spaces = {tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 64), 2)}
    assert len(spaces) == 651
    pairs = [3, 5, 9, 6, 10, 12]
    accepted = 0
    for a, b, c in sorted(spaces):
        anf = [15] + [pair | (1 << j) for j, value in ((4, a), (5, b))
                     for i, pair in enumerate(pairs) if value >> i & 1]
        certificate = quartic_obstruction(anf, 6)
        # Independent binary Pfaffian classification. A simple nonzero
        # bivector has zero Pfaffian; complementary lines sum to rank four.
        def simple(w):
            bit = lambda i: w >> i & 1
            return (bit(0)*bit(5) ^ bit(1)*bit(4) ^ bit(2)*bit(3)) == 0
        feasible = sum(simple(t) for t in (a, b, c)) == 2
        assert feasible == (not certificate["refutes_two"])
        accepted += feasible
    assert accepted == len(complementary_pairs()) == 280
    # Deliberately generate nonlinear circuits instead of sampling a normal
    # form. Include cases with CCZ controls involving the first product.
    rng = Random(771631)
    checked = 0
    for trial in range(400):
        n = 7
        masks = [rng.randrange(1, 128) for _ in range(10)]
        det = [rng.randrange(2) for _ in range(6)]
        values = []
        for x in range(1 << n):
            a, b, c, d, e, f, g, j, h, i = [(x & t).bit_count() & 1 for t in masks]
            p = a & b
            u, v = c ^ (p & det[0]), d ^ (p & det[1])
            if trial & 1:
                val = u & v & (e ^ (p & det[2]))
            else:
                q = u & v
                val = q & (e ^ (p & det[3]))
            values.append(val ^ (p & f) ^ (g & j) ^ h ^ i)
        anf = [t for t, bit in enumerate(mobius(values, n)) if bit]
        if degree(anf) == 4:
            assert not quartic_obstruction(anf, n)["refutes_two"]
            checked += 1
    return {"all_transverse_planes": len(spaces), "feasible_planes": accepted,
            "infeasible_planes": len(spaces) - accepted, "literal_generated_quartic_branches": checked}


def test_quantum(repo):
    result = audit(repo)
    assert result["degree_tight"] == 47 and result["quartic_tight"] == 1
    assert result["entry_cube_and_tape_assignments"] == 970496
    exceptional = next(b for b in result["blocks"] if "quartic_obstruction" in b)
    bound = exceptional["quartic_obstruction"]
    assert bound["reason"] == "isotropic_transverse_plane"
    assert bound["transverse_columns"] == [8, 2, 10]
    assert bound["transverse_rank"] == 2 and bound["wedge"] == 0
    # Check invariance under invertible input frame changes for this breaker.
    rng = Random(262018)
    for _ in range(100):
        basis = [1 << i for i in range(7)]
        for _ in range(40):
            i, j = rng.sample(range(7), 2)
            basis[i] ^= basis[j]
        transformed = coordinate_anf(exceptional["anf"], basis)
        assert quartic_obstruction(transformed, 7)["refutes_two"]
    result["independent_quartic_checks"] = test_quartic()
    result["independent_quartic_checks"]["exceptional_invertible_frames"] = 100
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="Git repository containing " + PIN)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {"commit": PIN, "santa": test_santa(args.repo), "quantum": test_quantum(args.repo)}
    if args.output:
        with args.output.open("w", encoding="utf-8") as f:
            json.dump(result, f, indent=2, allow_nan=False)
            f.write("\n")
    print(json.dumps({"santa": {k: v["prices"] for k, v in result["santa"]["rows"].items()},
                      "tiny_comparisons": result["santa"]["tiny_labelled_vs_abstract"],
                      "consistent_edges": result["santa"]["consistency_edges"],
                      "active_optima": result["quantum"]["active_optima_histogram"],
                      "entry_and_tape_checks": result["quantum"]["entry_cube_and_tape_assignments"],
                      "quartic": result["quantum"]["independent_quartic_checks"]}, indent=2))


if __name__ == "__main__":
    main()
