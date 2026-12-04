"""Certify a shortest register program under a fixed finite dictionary of integer values."""

import argparse
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path

from cut_interfaces import WriteDAG
from first_write_width import first_write_order, read
from santa_delete import evaluate, replay
from santa_optima import recipes


def operand_sets(values, starts, limit):
    allowed = set(values) - set(starts)
    choices = {v: set() for v in allowed}
    for a, b in itertools.combinations_with_replacement(values, 2):
        hi, lo = max(a, b), min(a, b)
        results = {a + b, hi - lo, a * b}
        if hi % lo == 0:
            results.add(hi // lo)
        for v in results & allowed - {a, b}:
            choices[v].add(frozenset((a, b)))
    # Compare every recorded input pair with the separate arithmetic evaluator.
    reference = {v: set() for v in allowed}
    for a, b, op in itertools.product(values, values, "+-*/"):
        v = evaluate(op, a, b, limit)
        if v in allowed and v not in (a, b):
            reference[v].add(frozenset((a, b)))
    if choices != reference:
        raise ValueError(
            "Arithmetic recipe enumeration differs from the host-language reference"
        )
    return choices


def without(starts, choices, forbidden, limit):
    reached = set(starts)
    while True:
        old = len(reached)
        for v, options in choices.items():
            if (
                v not in reached
                and v != forbidden
                and any(ps <= reached for ps in options)
            ):
                reached.add(v)
        if old == len(reached):
            break
    outside = choices.keys() - reached - {forbidden}
    if outside & recipes(sorted(reached), limit).keys():
        raise ValueError("A supposedly closed set enables another permitted value")
    return reached


def mandatory_graph(starts, targets, order, limit, audit):
    values = starts + order
    index = {v: j for j, v in enumerate(values)}
    options = operand_sets(values, starts, limit)
    prior = {v: set() for v in values}
    common = {}
    missing = []
    eligible_counts = Counter()
    for v in order:
        reached = without(starts, options, v, limit)
        if targets <= reached:
            raise ValueError(f"Dictionary vertex {v} is dispensable")
        missing.append(min(targets - reached))
        for z in options.keys() - reached - {v}:
            prior[z].add(v)
        eligible = [parents for parents in options[v] if parents <= reached]
        if not eligible:
            raise ValueError(f"Value {v} has no admitted first-write recipe")
        eligible_counts[len(eligible)] += 1
        common[v] = set.intersection(*(set(p) for p in eligible))
    # Keep cover relations for the necessary precedence order. Transitive ancestors
    # constrain time; only common actual operands force a physical register read.
    covers = {
        v: prev - set().union(*(prior[u] for u in prev)) for v, prev in prior.items()
    }
    dag = WriteDAG(
        len(starts),
        [[index[u] for u in common[v]] for v in order],
        audit=audit,
        precedence=[[index[u] for u in covers[v]] for v in order],
    )
    inherited = [set() for _ in values]
    for j, predecessors in zip(dag.writes, dag.predecessors, strict=True):
        inherited[j] = set(predecessors).union(*(inherited[u] for u in predecessors))
        if not {index[u] for u in prior[values[j]]} <= inherited[j]:
            raise ValueError("Cover reduction lost a necessary precedence")
    return dag, dict(
        indispensable_noninitial_values=len(order),
        missing_target_after_deleting_each_value=missing,
        eligible_distinct_operand_sets_histogram=dict(sorted(eligible_counts.items())),
        universally_required_noninitial_precedences=sum(map(len, prior.values())),
        forced_physical_operand_incidences=sum(map(len, common.values())),
    )


def tiny_checks():
    checked = rejected = 0
    fork, _ = mandatory_graph([5, 7], {12, 35}, [12, 35], 35, True)
    only_sum_product = {12, 35}
    assert recipes([5, 7], 35).keys() >= only_sum_product
    for produced, missing in [(12, 35), (35, 12)]:
        for remaining_input in (5, 7):
            if missing in recipes([produced, remaining_input], 35):
                raise AssertionError("The two-register fork counterexample failed")
    assert (
        fork.admits(fork.writes, 2)[0] is None
        and fork.admits(fork.writes, 3)[0] is not None
    )
    checked += 2
    rejected += 1
    for starts in ([1, 2], [2, 3], [2, 5]):
        for limit in (5, 6, 7):
            known = list(starts)
            while True:
                fresh = sorted(recipes(known, limit).keys() - set(known))
                if not fresh:
                    break
                known.extend(fresh)
            outputs = known[len(starts) :]
            targets = set(outputs)
            dag, _ = mandatory_graph(starts, targets, outputs, limit, True)
            for capacity in range(len(starts), len(known) + 1):
                initial = frozenset(starts)
                states = {(initial, initial)}
                for _ in outputs:
                    following = set()
                    for produced, resident in states:
                        for v in recipes(sorted(resident), limit).keys() - produced:
                            if len(resident) < capacity:
                                following.add((produced | {v}, resident | {v}))
                            for old in resident:
                                following.add(
                                    (produced | {v}, (resident - {old}) | {v})
                                )
                    states = following
                allowed, _, _ = dag.admits(dag.writes, capacity)
                if states and allowed is None:
                    raise AssertionError(
                        "Lower bound excluded a legal once-only program"
                    )
                rejected += int(allowed is None)
                checked += 1
    return {"decisions": checked, "certified_exclusions": rejected}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("puzzles", type=Path)
    p.add_argument("portfolio", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--id", default="scored_0470")
    p.add_argument(
        "--omit",
        type=int,
        nargs="+",
        default=[],
        help="All individually dispensable dictionary values",
    )
    p.add_argument("--obstruction", type=int, nargs="+", required=True)
    p.add_argument("--audit-flows", action="store_true")
    args = p.parse_args()
    row = read(args.puzzles)[args.id]
    starts = json.loads(row["starting_values"])
    targets = set(json.loads(row["targets"]))
    limit = int(row["value_limit"])
    capacity = int(row["registers"])
    program = json.loads(read(args.portfolio)[args.id]["program"])
    states, _ = replay(program, starts, targets, limit)
    rows = first_write_order(program, starts, targets, limit)
    order = [v for v, *_ in rows]
    produced = {state[step[3]] for state, step in zip(states[1:], program, strict=True)}
    if not produced <= set(starts + order):
        raise ValueError("The source program leaves the proposed dictionary")
    original = starts + order
    omission = {}
    if args.omit:
        entire = operand_sets(original, starts, limit)
        missing = {
            v: sorted(targets - without(starts, entire, v, limit)) for v in order
        }
        dispensable = {v for v, lost in missing.items() if not lost}
        if set(args.omit) != dispensable:
            raise ValueError(
                "Omitted values differ from the dispensable values in the full dictionary"
            )
        keep = [v for v in order if v not in dispensable]
        restricted = operand_sets(starts + keep, starts, limit)
        known = set(starts)
        order = []
        while len(order) < len(keep):
            v = next(
                (
                    z
                    for z in keep
                    if z not in known and any(ps <= known for ps in restricted[z])
                ),
                None,
            )
            if v is None:
                raise ValueError(
                    "The reduced value set has no complete topological numbering"
                )
            known.add(v)
            order.append(v)
        omission = dict(
            dispensable_in_original_dictionary=sorted(dispensable),
            original_deletion_missing_targets=[
                min(missing[v]) if missing[v] else None for v in original[len(starts) :]
            ],
            protected_position_value_order=order,
        )
    dag, evidence = mandatory_graph(starts, targets, order, limit, args.audit_flows)
    marks = [len(starts) + i - 1 for i in args.obstruction]
    schedule, states_exhausted, calls = dag.admits(marks, capacity)
    lower = len(order) + int(schedule is None)
    if lower > len(program):
        raise ValueError("The lower bound contradicts the checked program")
    result = dict(
        id=args.id,
        puzzles_sha256=hashlib.sha256(args.puzzles.read_bytes()).hexdigest(),
        portfolio_sha256=hashlib.sha256(args.portfolio.read_bytes()).hexdigest(),
        value_limit=limit,
        registers=capacity,
        dictionary_in_first_write_order=original,
        **omission,
        **evidence,
        protected_original_positions=args.obstruction,
        protected_schedule_possible=schedule is not None,
        exhausted_subsets=states_exhausted,
        flow_calls=calls,
        independently_checked_integral_flows=dag.audited_flows,
        dictionary_program_lower_bound=lower,
        source_program_length=len(program),
        dictionary_optimum=lower if lower == len(program) else None,
        exhaustive_small_dictionary_checks=tiny_checks(),
    )
    with args.output.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(args.id, lower, len(program), states_exhausted, calls, dag.audited_flows)


if __name__ == "__main__":
    main()
