"""Independent review controls for the source/formal contract boundary.

This script writes only review-owned evidence.  It does not alter implementation
or producer tests.  Truth tables below evaluate signed clauses directly.
"""
from copy import deepcopy
from dataclasses import asdict, replace
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
APP = ROOT.parent
sys.path.insert(0, str(APP / "resource_push"))
sys.path.insert(0, str(APP / "hall_push"))

from guard_frontier import (
    acquire_frame, acquire_frontier, acquire_domination, verify_domination,
    source_prefix, prune_candidates, verify_frontier, cells_from_candidates,
    Domination, MatchedResource, ResourceAutomaton, Transition, left_domain,
    compatible_edge, cell_map,
)
from binary_source import solve_binary, verify_binary
from compiler_frontier import solve_cnf, verify_result
from resource_experiments import equality_chain_source


def truth_models(formula):
    atoms = sorted({abs(lit) for clause in formula for lit in clause})
    result = []
    for bits in product((False, True), repeat=len(atoms)):
        values = dict(zip(atoms, bits))
        if all(any(values[abs(lit)] == (lit > 0) for lit in clause) for clause in formula):
            result.append(values)
    return result


def fiber(frame, selected):
    return [w for w in truth_models(frame.formula)
            if all(w[v] == bool(selected & (1 << i)) for i, v in enumerate(frame.pins))]


def run():
    checks = {}
    source = ((1, 2, 3), (-1, -6), (-5, -6), (-4, -3))
    frame = acquire_frame(source, (1, 4, 5, 6))
    a, ar = source_prefix(frame, 3, 4)
    b, br = source_prefix(frame, 3, 1)
    c, cr = source_prefix(frame, 3, 2)
    ab = acquire_domination(frame, a, ar, b, br)
    bc = acquire_domination(frame, b, br, c, cr)
    assert ab is not None and bc is not None
    assert verify_domination(frame, 3, a, ar, b, br, ab)
    assert verify_domination(frame, 3, b, br, c, cr, bc)
    assert acquire_domination(frame, a, ar, c, cr) is None
    assert acquire_domination(frame, c, cr, b, br) is None
    kept, mapping = prune_candidates(frame, {b: br, a: ar, c: cr}, {})
    assert set(kept) == {b, c} and mapping[a].target == b
    for old, old_rep in ((a, ar), (b, br), (c, cr)):
        certificate = mapping[old]
        assert verify_domination(frame, 3, old, old_rep, certificate.target,
                                  kept[certificate.target], certificate)
    assert not verify_domination(frame, 3, a, ar, c, cr, bc)
    common, left = left_domain(frame, a, c)
    compatible = {
        label: [right for right in range(len(frame.resources))
                if compatible_edge(common, label, right, cell_map(a), cell_map(c), ar, cr) is not None]
        for label in left
    }
    neighbors = sorted({right for row in compatible.values() for right in row})
    assert left == (("resource", 0), ("resource", 1)) and neighbors == [0]
    assert len(neighbors) < len(left)
    # Build a fully source-regenerated automaton whose cut-three layer discards
    # A directly to B.  A forged replacement using only B's certificate to C
    # must be rejected at the complete reader, as must deleting A's map entry.
    initial, initial_rep = source_prefix(frame, 0, 0)
    layers, transitions, dominators = [{initial: initial_rep}], [], []
    for index in range(len(frame.pins)):
        candidates, edges = {}, []
        for parent, representative in layers[-1].items():
            for take in (False, True):
                selected = representative.selected | ((1 << index) if take else 0)
                try:
                    target, witness = source_prefix(frame, index + 1, selected)
                except ValueError:
                    continue
                edges.append(Transition(parent, take, target, witness))
                candidates.setdefault(target, witness)
        following = dict(candidates)
        maps = {state: acquire_domination(frame, state, representative, state, representative)
                for state, representative in candidates.items()}
        if index == 2:
            assert all(state in candidates for state in (a, b, c))
            maps[a] = acquire_domination(frame, a, candidates[a], b, candidates[b])
            del following[a]
        assert all(proof is not None for proof in maps.values())
        layers.append(following)
        transitions.append(tuple(edges))
        dominators.append(maps)
    automaton = ResourceAutomaton(frame, tuple(layers), tuple(transitions), tuple(dominators), {})
    assert verify_frontier(automaton)
    bad_chain = deepcopy(automaton)
    bad_chain.dominators[2][a] = bc
    assert not verify_frontier(bad_chain)
    bad_omission = deepcopy(automaton)
    del bad_omission.dominators[2][a]
    assert not verify_frontier(bad_omission)
    for suffix in (0, 8):
        assert not fiber(frame, 4 | suffix) or fiber(frame, 1 | suffix)
        assert not fiber(frame, 1 | suffix) or fiber(frame, 2 | suffix)
    checks["actual_nontransitive_pruning"] = {
        "source": source, "pins": frame.pins, "cut": 3,
        "prefixes": {"A": 4, "B": 1, "C": 2},
        "A_to_B": True, "B_to_C": True, "A_to_C": False, "C_to_B": False,
        "frame": {"blocks": frame.blocks, "edges": sorted(frame.edges), "atoms": frame.atoms,
                  "pins": frame.pins, "resources": frame.resources,
                  "pin_coverage": frame.pin_coverage, "pin_neighbors": frame.pin_neighbors,
                  "complete_candidates": frame.candidates},
        "actual_prefixes": {name: {"state": asdict(state), "witness": asdict(witness)}
                            for name, state, witness in (("A", a, ar), ("B", b, br), ("C", c, cr))},
        "A_to_B_certificate": asdict(ab), "B_to_C_certificate": asdict(bc),
        "A_to_C_compatibility_hall_witness": {"demand": left, "neighbors": neighbors,
            "all_compatibility_rows": [[list(label), row] for label, row in compatible.items()],
            "demand_cardinality": len(left), "neighbor_cardinality": len(neighbors)},
        "kept_prefixes": sorted(rep.selected for rep in kept.values()),
        "forged_transitive_replacement_rejected": True,
        "full_reader_rejected_transitive_map_forgery": True,
        "full_reader_rejected_omitted_candidate_map": True,
    }

    frame = acquire_frame(((1, 2), (-3, -2)), (1, 3))
    a, ar = source_prefix(frame, 1, 1)
    b, br = source_prefix(frame, 1, 0)
    assert acquire_domination(frame, a, ar, b, br) is None
    forged = Domination(b, (MatchedResource("reservation", 0, 0, (), 2),))
    assert not verify_domination(frame, 1, a, ar, b, br, forged)
    assert fiber(frame, 3) and not fiber(frame, 2)
    checks["future_immune_reservation_required"] = True

    frame = acquire_frame(((1, 2), (3,), (-2, -3)), (1,))
    a, ar = source_prefix(frame, 1, 1)
    b, br = source_prefix(frame, 1, 0)
    assert acquire_domination(frame, a, ar, b, br) is None
    assert fiber(frame, 1) and not fiber(frame, 0)
    checks["remapping_reservation_collision_rejected"] = True

    frame = acquire_frame(((1, 2, 3), (-2, -3)), (1,))
    frontier = acquire_frontier(frame)
    assert verify_frontier(frontier)
    state, rep = next(iter(frontier.layers[0].items()))
    assert len(rep.candidates) == 2
    omitted = replace(rep, candidates=rep.candidates[1:])
    assert cells_from_candidates(omitted.candidates) == state.cells
    broken = deepcopy(frontier)
    broken.layers[0][state] = omitted
    assert not verify_frontier(broken)
    checks["redundant_actual_candidate_cannot_be_omitted"] = True

    frame = acquire_frame(((2, 3), (-1, -2), (-2, -3)), (1,))
    a, _ = source_prefix(frame, 1, 0)
    b, _ = source_prefix(frame, 1, 1)
    assert a == b
    old, new = fiber(frame, 0), fiber(frame, 1)
    assert len(old) == 2 and len(new) == 1
    assert any(w[2] for w in old) and not any(w[2] for w in new)
    checks["same_key_counts_and_atom_goals_differ"] = {"fiber_sizes": [2, 1], "goal_atom": 2}

    formulas = (
        (), ((),), ((1,), (-1,)), ((1, -1),), ((1, 1), (-1, 2)),
        ((10**30,), (-10**30, 7), (-7,)),
        ((-10**30, 7), (10**30, -7)),
    )
    for formula in formulas:
        result = solve_binary(formula)
        assert verify_binary(formula, result)
        assert (result.status == "sat") == bool(truth_models(formula))
        compiled = solve_cnf(formula)
        assert verify_result(formula, compiled)
        assert compiled.certificate["kind"] == "binary-source"
        assert compiled.status == result.status
    checks["binary_signed_source_cases"] = len(formulas)

    formulas = (
        ((1, 2, 3), (-1,), (-2,), (-3,)),
        ((1, 2, 3), (-1, -2), (-2, -3)),
        ((1, 1, -1), (-2,)),
    )
    for formula in formulas:
        result = solve_cnf(formula)
        assert verify_result(formula, result)
        assert result.certificate["kind"] == "occurrence-frontier"
        assert (result.status == "sat") == bool(truth_models(formula))
    checks["nonbinary_original_source_composition_cases"] = len(formulas)

    formula = equality_chain_source(16)
    result = solve_cnf(formula)
    assert verify_result(formula, result) and result.status == "sat"
    assert result.certificate["kind"] == "binary-source"
    assert result.operations["source_binary_calls"] == 1
    assert result.operations["retained_states"] == 0
    checks["adverse_binary_family_bypasses_frontier"] = {
        "m": 16, "source_binary_calls": 1, "retained_states": 0,
    }
    return checks


if __name__ == "__main__":
    paths = (APP / "resource_push/guard_frontier.py", APP / "resource_push/binary_source.py",
             APP / "resource_push/source_binding.py", Path(__file__),
             APP / "hall_push/compiler_frontier.py", ROOT / "lean/AcquisitionBudget.lean")
    before = {str(path.relative_to(APP)): sha256(path.read_bytes()).hexdigest() for path in paths}
    checks = run()
    after = {str(path.relative_to(APP)): sha256(path.read_bytes()).hexdigest() for path in paths}
    assert before == after, "Reviewed implementation changed during independent checks."
    receipt = {"status": "PASS", "checks": checks, "source_sha256": after,
               "scope": "Targeted independent semantic and mutation review; not machine extraction or a universal cost bound."}
    (ROOT / "evidence/review_guard_checks.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))
