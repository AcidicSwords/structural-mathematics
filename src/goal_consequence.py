"""Exact, goal-directed consequence planning over research_calculus's admitted Horn rules.

No rule is proved by being listed: the source's `admitted` label is a premise of
this *symbolic* planning calculation, not a kernel theorem. Negative or
state-dependent prices, deletions, and unlisted external acquisitions are out
of scope. All certificates are checked against the original source problem.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, count
import heapq
from typing import Iterable

import research_calculus as rc


@dataclass(frozen=True)
class GoalSlice:
    target: str
    backward: tuple[str, ...]
    forward: tuple[str, ...]
    relevant: tuple[str, ...]
    rules: tuple[str, ...]
    reachable: bool


@dataclass(frozen=True)
class SlicedSearch:
    status: str
    slice: GoalSlice
    plan: rc.Plan | None
    expanded: int


@dataclass(frozen=True)
class Cut:
    rule_ids: tuple[str, ...]
    weight: int


@dataclass(frozen=True)
class CutProof:
    target: str
    cuts: tuple[Cut, ...]
    lower_bound: int
    candidate_cuts: int
    method: str


def admitted(problem: rc.Problem):
    return tuple(r for r in problem.rules if r.admission == "admitted")


def forward_closure(seed: Iterable[str], rules: Iterable[rc.Rule]) -> frozenset[str]:
    """Least Horn closure. Every rule's premises must hold jointly."""
    reached = set(seed)
    rules = tuple(rules)
    changed = True
    while changed:
        changed = False
        for r in rules:
            if r.conclusion not in reached and set(r.premises) <= reached:
                reached.add(r.conclusion)
                changed = True
    return frozenset(reached)


def slice_for_goal(problem: rc.Problem, target: str) -> GoalSlice:
    if target not in {f.id for f in problem.facts}:
        raise ValueError("target not in declared fact palette")
    rules = admitted(problem)
    backward = {target}
    changed = True
    while changed:
        changed = False
        for r in rules:
            if r.conclusion in backward:
                extra = set(r.premises) - backward
                if extra:
                    backward.update(extra)
                    changed = True
    forward = forward_closure(problem.initial_facts, rules)
    relevant = backward & forward
    filtered = (r.id for r in rules if r.conclusion in relevant
                and set(r.premises) <= relevant)
    return GoalSlice(target, tuple(sorted(backward)), tuple(sorted(forward)),
                     tuple(sorted(relevant)), tuple(sorted(filtered)),
                     target in forward)


def sliced_minimum_plan(problem: rc.Problem, target: str,
                        max_expanded_states: int | None = None) -> SlicedSearch:
    """Dijkstra on the exact bidirectional Horn slice; output a source-bound plan."""
    sl = slice_for_goal(problem, target)
    if not sl.reachable:
        return SlicedSearch("unreachable_in_palette", sl, None, 0)
    if max_expanded_states is not None and (type(max_expanded_states) is not int or max_expanded_states < 0):
        raise ValueError("state cap must be a nonnegative integer")
    relevant = set(sl.relevant)
    initial = frozenset(set(problem.initial_facts) & relevant)
    original = {r.id: r for r in admitted(problem)}
    rules = tuple(original[rid] for rid in sl.rules)
    sequence = count()
    frontier = [(0, next(sequence), initial)]
    distance = {initial: 0}
    parents = {}
    expanded = 0
    while frontier:
        cost, _, state = heapq.heappop(frontier)
        if cost != distance[state]:
            continue
        if target in state:
            applications = []
            here = state
            while here != initial:
                before, r = parents[here]
                applications.append(rc.Application(r.id, rc.rule_digest(problem, r.id), r.cost))
                here = before
            p = rc.Plan(rc.problem_digest(problem), problem.initial_facts, target,
                        tuple(reversed(applications)), cost)
            # Check in original carrier, not only in the projected one.
            replayed = rc.replay(problem, target, p)
            if replayed.total_cost != cost or target not in replayed.reached_facts:
                raise AssertionError("projected plan failed original source replay")
            return SlicedSearch("found", sl, p, expanded)
        if max_expanded_states is not None and expanded >= max_expanded_states:
            return SlicedSearch("unresolved", sl, None, expanded)
        expanded += 1
        for r in rules:
            if r.conclusion in state or not set(r.premises) <= state:
                continue
            nxt = state | {r.conclusion}
            proposed = cost + r.cost
            if nxt not in distance or proposed < distance[nxt]:
                distance[nxt] = proposed
                parents[nxt] = (state, r)
                heapq.heappush(frontier, (proposed, next(sequence), nxt))
    return SlicedSearch("unreachable_in_palette", sl, None, expanded)


def _blocks_goal(problem: rc.Problem, target: str, removed: Iterable[str],
                 seed: Iterable[str] | None = None) -> bool:
    omitted = set(removed)
    seeds = problem.initial_facts if seed is None else seed
    return target not in forward_closure(seeds, (r for r in admitted(problem) if r.id not in omitted))



@dataclass(frozen=True)
class ClosedObstruction:
    """A small proof of nonreachability after disabling specified actions."""
    target: str
    omitted_rules: tuple[str, ...]
    closed_facts: tuple[str, ...]


def verify_closed_obstruction(problem: rc.Problem, proof: ClosedObstruction) -> bool:
    """O(|rules| × max premisses): inductive invariant, no search."""
    all_facts = {f.id for f in problem.facts}
    known_rules = {r.id for r in admitted(problem)}
    omitted = set(proof.omitted_rules)
    closed = set(proof.closed_facts)
    if (len(closed) != len(proof.closed_facts) or
        len(omitted) != len(proof.omitted_rules) or
        not omitted <= known_rules or not closed <= all_facts or
        not set(problem.initial_facts) <= closed or proof.target in closed or
        proof.target not in all_facts):
        return False
    for r in admitted(problem):
        if r.id not in omitted and set(r.premises) <= closed and r.conclusion not in closed:
            return False
    return True


def closed_obstruction(problem: rc.Problem, target: str,
                       omitted_rules: Iterable[str] = ()) -> ClosedObstruction | None:
    """Construct one closed set proving impossibility, or return None."""
    omit = tuple(sorted(set(omitted_rules)))
    if not set(omit) <= {r.id for r in admitted(problem)}:
        raise ValueError('obstruction omits an unknown/candidate rule')
    closed = forward_closure(problem.initial_facts,
               (r for r in admitted(problem) if r.id not in omit))
    if target in closed:
        return None
    result = ClosedObstruction(target, omit, tuple(sorted(closed)))
    assert verify_closed_obstruction(problem, result)
    return result

def minimal_paid_cuts(problem: rc.Problem, target: str, max_paid: int = 13):
    """Exhaustive discovery of inclusion-minimal paid action cuts; deliberately capped."""
    sl = slice_for_goal(problem, target)
    if not sl.reachable:
        return ()
    rules = {r.id: r for r in admitted(problem)}
    paid = sorted(rid for rid in sl.rules if rules[rid].cost > 0)
    if len(paid) > max_paid:
        raise ValueError("paid-action palette exceeds exhaustive cut cap")
    cuts: list[frozenset[str]] = []
    for size in range(1, len(paid) + 1):
        for subset in combinations(paid, size):
            choice = frozenset(subset)
            if any(cut <= choice for cut in cuts):
                continue
            if _blocks_goal(problem, target, choice):
                cuts.append(choice)
    return tuple(tuple(sorted(cut)) for cut in cuts)


def frontier_cut_packing(problem: rc.Problem, target: str) -> CutProof:
    """Polynomial-time succession of zero-residual closed sets (LM-cut form)."""
    sl = slice_for_goal(problem, target)
    rules = tuple(r for r in admitted(problem) if r.id in sl.rules)
    residual = {r.id: r.cost for r in rules}
    cuts = []
    while sl.reachable:
        zero = forward_closure(problem.initial_facts,
                               (r for r in rules if residual[r.id] == 0))
        if target in zero:
            break
        exit_rules = tuple(r.id for r in rules if r.conclusion not in zero
                           and set(r.premises) <= zero)
        if not exit_rules:
            raise AssertionError("missing exit from closed proper zero-cost region")
        delta = min(residual[rid] for rid in exit_rules)
        if delta <= 0:
            raise AssertionError("zero residual action should already be in closure")
        if not _blocks_goal(problem, target, exit_rules):
            raise AssertionError("frontier is not a valid action cut")
        for rid in exit_rules:
            residual[rid] -= delta
        cuts.append(Cut(tuple(sorted(exit_rules)), delta))
    return CutProof(target, tuple(cuts), sum(c.weight for c in cuts),len(cuts),"zero-frontier")


def greedy_cut_packing(problem: rc.Problem, target: str,
                       candidate_cuts: tuple[tuple[str, ...], ...] | None = None) -> CutProof:
    """Greedily pack independently verified action cuts, preserving prices."""
    if candidate_cuts is None:
        candidate_cuts = minimal_paid_cuts(problem, target)
    all_rules = {r.id: r for r in admitted(problem)}
    sl = slice_for_goal(problem, target)
    residual = {rid: all_rules[rid].cost for rid in sl.rules}
    checked = set()
    for cut in candidate_cuts:
        normalized = tuple(sorted(set(cut)))
        if not normalized or any(rid not in residual for rid in normalized):
            raise ValueError("cut contains unknown or irrelevant action")
        if not _blocks_goal(problem, target, normalized):
            raise ValueError("proposed cut does not obstruct goal")
        checked.add(normalized)
    cuts = []
    while checked:
        choices = [(min(residual[x] for x in c), c) for c in checked]
        delta, cut = max(choices, key=lambda entry: (entry[0], -len(entry[1]), entry[1]))
        if delta <= 0:
            break
        for rid in cut:
            residual[rid] -= delta
        cuts.append(Cut(cut, delta))
        checked.remove(cut)
    return CutProof(target, tuple(cuts), sum(c.weight for c in cuts),
                    len(candidate_cuts), "minimal-cut-packing")


def verify_cut_proof(problem: rc.Problem, proof: CutProof, plan: rc.Plan | None = None) -> bool:
    """Independent soundness replay: cuts disconnect; allocated prices never exceed source costs."""
    if proof.target not in {f.id for f in problem.facts}:
        return False
    rules = {r.id: r for r in admitted(problem)}
    allocated = {rid: 0 for rid in rules}
    for cut in proof.cuts:
        if type(cut.weight) is not int or cut.weight <= 0:
            return False
        if not cut.rule_ids or len(set(cut.rule_ids)) != len(cut.rule_ids):
            return False
        if not set(cut.rule_ids) <= set(rules):
            return False
        if not _blocks_goal(problem, proof.target, cut.rule_ids):
            return False
        for rid in cut.rule_ids:
            allocated[rid] += cut.weight
    if any(allocated[rid] > r.cost for rid, r in rules.items()):
        return False
    if sum(c.weight for c in proof.cuts) != proof.lower_bound:
        return False
    if plan is not None:
        if plan.target != proof.target:
            return False
        try:
            replay = rc.replay(problem, proof.target, plan)
        except (ValueError, AssertionError):
            return False
        if replay.total_cost != plan.total_cost or proof.lower_bound > plan.total_cost:
            return False
    return True


def cut_potential(problem: rc.Problem, proof: CutProof,
                  state: Iterable[str]) -> int:
    """On-demand certified Bellman potential: no state-space enumeration."""
    if not verify_cut_proof(problem, proof):
        raise ValueError("cut certificate invalid for source")
    if not set(state) <= {f.id for f in problem.facts}:
        raise ValueError("state outside source facts")
    return sum(c.weight for c in proof.cuts
               if _blocks_goal(problem, proof.target, c.rule_ids, state))


def minimum_cut_hitting_cost(problem: rc.Problem, target: str,
                             cut_supports: Iterable[Iterable[str]],
                             max_paid: int = 16) -> int:
    """Strongest integral lower bound from supplied certified cuts (small cases).

    This does NOT require or imply feasible cut *weights*. Each cut is checked
    by removing its actions and recomputing the actual source Horn closure.
    """
    action_cost = {r.id: r.cost for r in admitted(problem)}
    supports = tuple(tuple(sorted(set(c))) for c in cut_supports)
    for cut in supports:
        if not cut or not set(cut) <= action_cost.keys() or not _blocks_goal(problem,target,cut):
            raise ValueError("invalid source action cut")
    ids = sorted(set().union(*(set(c) for c in supports))) if supports else []
    if len(ids) > max_paid:
        raise ValueError("too many cut actions for exhaustive hitting set")
    best = None
    for bits in range(1 << len(ids)):
        chosen = {rid for i, rid in enumerate(ids) if bits & (1 << i)}
        if all(chosen.intersection(c) for c in supports):
            price = sum(action_cost[rid] for rid in chosen)
            if best is None or price < best:
                best = price
    return 0 if best is None else best
