"""Exhaustive small semantic tests and the prior F_m parameter trap."""
from collections import Counter
from dataclasses import replace
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import sys
import time

from parameter_elimination import (
    acquire_dominance, acquire_twins, pure_eliminate, satisfies, variables,
    validate_dominance, validate_pure_trace, validate_twins,
)

HERE = Path(__file__).resolve().parent
OLD = HERE.parents[1] / "matching_extension"
sys.path.insert(0, str(OLD / "compiler"))
from universal_solver import construct, reduce_constructed_target, lift_reduced
from source_translation import reconstruct


def assignments(atoms):
    return (dict(zip(atoms, values)) for values in product((False, True), repeat=len(atoms)))


def models(formula, atoms=None):
    return [w for w in assignments(tuple(atoms) if atoms is not None else variables(formula))
            if satisfies(formula, w)]


def dominance_families(tally):
    atoms = (1, 2, 3)
    blocks = [tuple(v for v in atoms if mask & (1 << (v - 1))) for mask in range(8)]
    possible_edges = tuple(combinations(atoms, 2))
    for count in range(3):
        for positive in product(blocks, repeat=count):
            for mask in range(8):
                negative = tuple((-a, -b) for i, (a, b) in enumerate(possible_edges)
                                 if mask & (1 << i))
                formula = positive + negative
                source_models = models(formula, atoms)
                tally["block_sources"] += 1
                for keep in atoms:
                    for drop in atoms:
                        if keep == drop:
                            continue
                        d = acquire_dominance(formula, keep, drop)
                        tally["dominance_candidates"] += 1
                        if d is None:
                            continue
                        tally["accepted_dominance"] += 1
                        assert validate_dominance(d)
                        remaining = tuple(v for v in atoms if v != drop)
                        residual_models = models(d.residual, remaining)
                        assert bool(source_models) == bool(residual_models)
                        for w in source_models:
                            fixed = d.repair(w)
                            assert fixed[drop] is False
                            assert d.repair(fixed) == fixed
                            assert all(fixed.get(z, False) == w.get(z, False)
                                       for z in atoms if z not in (keep, drop))
                            assert satisfies(d.residual, d.project(w))
                            tally["source_repairs"] += 1
                        for w in residual_models:
                            assert satisfies(formula, d.lift(w))
                            tally["residual_lifts"] += 1
                        outside = tuple(v for v in atoms if v not in (keep, drop))
                        projected = {tuple(w[v] for v in outside) for w in source_models}
                        projected_reduced = {tuple(w[v] for v in outside) for w in residual_models}
                        assert projected == projected_reduced
                        tally["outside_projection_checks"] += 1
                        twin = acquire_twins(formula, keep, drop)
                        if twin is not None:
                            assert sum(twin.weight(w) for w in assignments(remaining)) == len(source_models)
                            for w in assignments(remaining):
                                fiber = [m for m in source_models
                                         if (m[keep] or m[drop]) == w[keep]
                                         and all(m[z] == w[z] for z in outside)]
                                assert twin.weight(w) == len(fiber)
                                assert len(twin.lifts(w)) == len(fiber)
                                tally["exact_twin_fibers"] += 1
                            tally["accepted_twins"] += 1


def pure_families(tally):
    literals = (1, -1, 2, -2)
    clauses = [tuple(lit for i, lit in enumerate(literals) if mask & (1 << i))
               for mask in range(16)]
    for count in range(3):
        for formula in product(clauses, repeat=count):
            trace = pure_eliminate(formula)
            assert validate_pure_trace(trace)
            source_models = models(formula, (1, 2))
            residual_models = models(trace.residual, (1, 2))
            assert bool(source_models) == bool(residual_models)
            for w in residual_models:
                assert satisfies(formula, trace.lift(w))
                tally["pure_witness_lifts"] += 1
            assert trace.costs.get("polarity_literal_reads", 0) + trace.costs.get(
                "substitution_literal_reads", 0) <= (
                    trace.costs["full_scan_upper_bound"] + trace.costs["final_failed_scan_upper_bound"])
            tally["raw_cnf_formulas"] += 1


def controls(tally):
    f = ((1, 2),)
    d = acquire_dominance(f, 1, 2)
    assert d is not None
    assert len(models(f)) == 3 and len(models(d.residual)) == 1
    assert acquire_dominance(f, 1, 2, goals=(2,)) is None
    assert acquire_dominance(f, 1, 2, goals=(-1,)) is None
    assert acquire_dominance(f, 1, 2, goals=(1,)) is not None
    assert acquire_twins(f, 1, 2, goals=(1,)) is None
    twin = acquire_twins(f, 1, 2)
    assert twin is not None and not validate_twins(replace(twin, internal_exclusion=True))
    assert acquire_dominance(((2,),), 1, 2) is None
    assert acquire_dominance(((1, 2), (3,), (-1, -3)), 1, 2) is None
    assert acquire_dominance(((1, 2), (-1, -1)), 1, 2) is None
    assert acquire_dominance(f, 1, 1) is None
    assert not validate_dominance(replace(d, residual=()))
    assert not validate_dominance(replace(d, continuation=((2,),)))
    trace = pure_eliminate(((1, 2),), goals=(-1,))
    assert all(v != 1 or value is False for v, value in trace.steps)
    assert satisfies(((1, 2), (-1,)), trace.lift({}))
    assert not validate_pure_trace(replace(trace, steps=((1, True),), residual=()))
    assert pure_eliminate(((), (1,))).residual == ((),)
    assert pure_eliminate(((1, 1, 2), (1, 1, 2)), preferred=(1,)).residual == ()
    try:
        acquire_dominance(((1, -2),), 1, 2)
    except ValueError:
        pass
    else:
        raise AssertionError("Mixed source clause was accepted by block reader.")
    tally["semantic_and_malformed_controls"] += 17


def family(m):
    y, z = m + 1, 2 * m + 2
    source = []
    for x in range(1, m + 1):
        zi = m + 1 + x
        source.extend(((x, y), (x, y, zi), (-x, y)))
    source.append((-y, z))
    return tuple(source), y, z


def trap_family(tally):
    rows = []
    for m in (1, 2, 4, 8, 16, 32, 64):
        f, y, z = family(m)
        source_trace = pure_eliminate(f, preferred=(z, y))
        assert source_trace.steps == ((z, True), (y, True))
        assert source_trace.residual == ()
        source_witness = source_trace.lift({})
        assert satisfies(f, source_witness)
        reduced = reduce_constructed_target(construct(f))
        z_atom = next(i + 1 for i, (_, lit) in enumerate(reduced.occurrences) if lit == z)
        ny_atom = next(i + 1 for i, (_, lit) in enumerate(reduced.occurrences) if lit == -y)
        target_trace = pure_eliminate(reduced.formula, preferred=(z_atom, ny_atom))
        assert target_trace.residual == ()
        target_witness = target_trace.lift({})
        assert satisfies(reduced.formula, target_witness)
        padded = lift_reduced(reduced, target_witness)
        original_witness = reconstruct(reduced.target, padded)
        assert satisfies(f, original_witness)
        if m <= 4:
            assert len(models(f)) == 2 ** (2 * m)
            tally["family_model_count_checks"] += 1
        for trace in (source_trace, target_trace):
            actual = trace.costs.get("polarity_literal_reads", 0) + trace.costs.get(
                "substitution_literal_reads", 0)
            assert actual <= trace.costs["full_scan_upper_bound"]
        rows.append({
            "m": m, "source_clauses": len(f), "source_literals": sum(map(len, f)),
            "original_model_count_algebraic": str(2 ** (2 * m)),
            "reduced_target_atoms": len(variables(reduced.formula)),
            "source_pass": source_trace.costs, "target_pass": target_trace.costs,
            "source_residual_clauses": 0, "target_residual_clauses": 0,
            "source_reconstruction_verified": True, "target_to_source_reconstruction_verified": True,
            "sat_oracle_calls": 0, "parameter_branches_enumerated": 0,
        })
        tally["trap_family_sizes"] += 1
    return rows


def main():
    started = time.monotonic()
    tally = Counter()
    dominance_families(tally)
    pure_families(tally)
    controls(tally)
    rows = trap_family(tally)
    receipt = {"status": "PASS", "counts": dict(tally), "trap_family": rows,
               "seconds": round(time.monotonic() - started, 3),
               "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                           for p in (HERE / "parameter_elimination.py", Path(__file__))},
               "scope": "Exhaustive small-model semantics; source and reduced-target F_m pure elimination with explicit reconstruction. No polynomial arbitrary-SAT readout or count-preserving pure/dominance projection is asserted."}
    (HERE / "parameter_tests.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "counts": dict(tally), "seconds": receipt["seconds"]}, indent=2))


if __name__ == "__main__":
    main()
