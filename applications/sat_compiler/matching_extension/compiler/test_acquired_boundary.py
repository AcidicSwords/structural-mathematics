"""Independent semantic checks for discovered source boundaries and their reader."""
from __future__ import annotations

from collections import Counter
from dataclasses import replace
from itertools import combinations_with_replacement, product
from pathlib import Path
import hashlib
import json
import time

from acquired_matching import satisfies
from acquired_boundary import (Proposal, acquire_boundary, read_boundary,
                               read_decomposition, _canonical)


def assignments(atoms):
    return (dict(zip(atoms, values)) for values in product((False, True), repeat=len(atoms)))


def check_acquired(f, goals, tally):
    acquired, reason = acquire_boundary(f, goals)
    tally["source_formulas"] += 1
    if acquired is None:
        assert reason
        tally["unsupported_sources"] += 1
        return
    tally["acquired_sources"] += 1
    checked, reason = read_decomposition(f, acquired.proposal, goals)
    assert checked is not None and not reason
    block = acquired.proposal.block
    for outside in assignments(acquired.outside_atoms):
        expected = []
        for inside in assignments(block):
            values = outside | inside
            if satisfies(f + goals, values):
                expected.append(values)
        result = read_boundary(acquired, outside)
        assert result["support"] == bool(expected), (f, goals, outside, result, expected)
        assert result["raw_lifts"] == len(expected), (f, goals, outside, result, expected)
        exact_one = sum(sum(values[a] for a in block) == 1 for values in expected)
        assert result["selector_lifts"] == exact_one
        if expected:
            assert result["witness"] in expected
            assert satisfies(f + goals, result["witness"])
        else:
            assert result["witness"] is None
            assert result["status"] == "infeasible_at_boundary"
        assert result["operations"]["arithmetic_node_evaluations"] == (
            2 * len(acquired.proposal.edges) + 4 * len(block) + 2)
        assert result["operations"]["neighborhood_literal_reads"] == len(acquired.proposal.edges)
        tally["boundary_assignments"] += 1
        tally["brute_source_lifts"] += len(expected)
    n, m = len(block), len(acquired.proposal.edges)
    assert acquired.operations["neighborhood_incidence_visits"] == n * m
    assert acquired.operations["neighborhood_payload_entries"] == m
    input_size = sum(len(c) + 1 for c in f + goals)
    assert acquired.operations["candidate_literal_visits"] <= input_size * input_size
    assert acquired.operations["neighborhood_incidence_visits"] <= input_size * input_size


def check():
    started = time.monotonic()
    tally = Counter()
    exteriors = (101, 102)
    outside_formulas = (
        (), ((101,),), ((-101,),), ((101, -102),),
        ((),), ((101, -101),), ((101,), (-102,)),
    )
    goals_variants = ((), ((102,),))
    for hidden_n in range(4):
        hidden = tuple(range(1, hidden_n + 1))
        all_edges = tuple(product(hidden, exteriors))
        for selected in product((False, True), repeat=len(all_edges)):
            edges = tuple(e for e, yes in zip(all_edges, selected) if yes)
            for outside_f in outside_formulas:
                f = (hidden,) + tuple((-a, -v) for a, v in edges) + outside_f
                for goals in goals_variants:
                    check_acquired(f, goals, tally)
            # Literal repetitions, reordered literals, and duplicate clauses.
            f = (hidden,) + tuple((-a, -v) for a, v in edges) + ((101, -102),)
            variant = tuple(tuple(reversed(c + c)) for c in f) + f
            check_acquired(variant, (), tally)
            tally["duplicate_and_order_variants"] += 1

    # Arbitrary raw clauses, independently enumerated; discovery must abstain safely.
    literals = (-3, -2, -1, 1, 2, 3)
    clauses = tuple(c for width in range(3) for c in combinations_with_replacement(literals, width))
    for number in range(3):
        for f in product(clauses, repeat=number):
            check_acquired(f, (), tally)
            for values in assignments((1, 2, 3)):
                assert satisfies(f, values) == satisfies(_canonical(f), values)
                tally["normalization_model_checks"] += 1

    # A candidate block is not lawful when any hidden occurrence is unaccounted.
    invalid_sources = (
        ((1, 2), (-1, -2)),
        ((1, 2), (-1,)),
        ((1, 2), (-1, 101)),
        ((1, 2), (1, 101)),
        ((1, 2), (-1, -101, -102)),
        ((1, 2), (-1, 1)),
    )
    for f in invalid_sources:
        acquired, reason = acquire_boundary(f)
        assert acquired is None and reason, (f, acquired)
        tally["unaccounted_occurrences_rejected"] += 1

    f = ((1, 2), (-1, -101), (-2, -102), (101, -102))
    acquired, _ = acquire_boundary(f)
    assert acquired is not None
    proposal = acquired.proposal
    malformed = (
        replace(proposal, edges=proposal.edges[:-1]),
        replace(proposal, edges=proposal.edges + ((1, 102),)),
        replace(proposal, block=(1, 1, 2)),
        replace(proposal, block=(1, 3)),
        replace(proposal, outside=proposal.outside + ((1,),)),
        replace(proposal, outside=()),
        replace(proposal, edges=((1, 2),)),
        replace(proposal, edges=((3, 101),)),
        replace(proposal, edges=((1, 0),)),
        replace(proposal, edges=((1, True),)),
        replace(proposal, edges=((1,),)),
        replace(proposal, edges=None),
        replace(proposal, block=None),
        replace(proposal, outside=((0,),)),
    )
    for bad in malformed:
        checked, reason = read_decomposition(f, bad)
        assert checked is None and reason
        tally["malformed_decompositions_rejected"] += 1
    checked, reason = read_decomposition(f, None)
    assert checked is None and reason
    tally["malformed_decompositions_rejected"] += 1

    # Repeating an exclusion does not multiply the number of independent options.
    duplicated = replace(proposal, edges=proposal.edges + proposal.edges)
    checked, reason = read_decomposition(f, duplicated)
    assert checked is not None and not reason
    for outside in assignments(acquired.outside_atoms):
        r1, r2 = read_boundary(acquired, outside), read_boundary(checked, outside)
        assert (r1["support"], r1["raw_lifts"], r1["selector_lifts"]) == (
            r2["support"], r2["raw_lifts"], r2["selector_lifts"])
        tally["duplicate_incidence_readouts"] += 1

    for goals in (((1,),), ((-1,),), ((1, -1),)):
        got, reason = acquire_boundary(((1, 2),), goals)
        assert got is None and "protected goal" in reason.lower()
        got, reason = read_decomposition(f, proposal, goals)
        assert got is None and "protected goal" in reason.lower()
        tally["hidden_goal_candidates_rejected"] += 1
    got, reason = read_decomposition(f, proposal, ((101,),))
    assert got is None and reason
    tally["omitted_outside_goals_rejected"] += 1

    for outside in ({101: False}, {101: False, 102: 0}, {1: False, 101: False, 102: False}):
        try:
            read_boundary(acquired, outside)
        except ValueError:
            tally["malformed_exteriors_rejected"] += 1
        else:
            raise AssertionError("Malformed exterior was accepted.")
    for bad_source in (((0,),), ((True,),), (("x",),)):
        try:
            acquire_boundary(bad_source)
        except ValueError:
            tally["malformed_sources_rejected"] += 1
        else:
            raise AssertionError("Malformed source was accepted.")

    # Large exact count obtained from a linear factored tree, without any boundary table.
    n = 256
    hidden = tuple(range(1, n + 1))
    edges = tuple((a, 1000 + (a - 1 + offset) % n) for a in hidden for offset in (0, 1))
    large_source = (hidden,) + tuple((-a, -v) for a, v in edges)
    large, _ = acquire_boundary(large_source)
    assert large is not None
    result = read_boundary(large, {v: False for v in large.outside_atoms})
    assert result["raw_lifts"] == (1 << n) - 1
    assert result["selector_lifts"] == n
    assert result["support"] and satisfies(large_source, result["witness"])
    return {
        "status": "PASS", **tally,
        "large_compact_boundary": {
            "hidden_variables": n, "outside_variables": len(large.outside_atoms),
            "clauses": len(large_source), "raw_count_bits": result["raw_lifts"].bit_length(),
            "acquisition_operations": large.operations, "readout_operations": result["operations"],
        },
        "seconds": round(time.monotonic() - started, 3),
        "implementation_sha256": hashlib.sha256(
            Path(__file__).with_name("acquired_boundary.py").read_bytes()).hexdigest(),
        "scope": "Finite exhaustive semantic tests of raw integer-CNF acquisition, canonical literal/duplicate normalization, independent decomposition validation, compact boundary readout, counts and witnesses. Typed reconstruction is proved separately in Lean; this Python implementation is not itself Lean-verified and no universal polynomial SAT claim is made.",
    }


if __name__ == "__main__":
    receipt = check()
    Path(__file__).with_name("boundary_tests.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))
