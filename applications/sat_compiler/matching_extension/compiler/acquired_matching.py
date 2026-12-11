"""Source-derived matching acquisition and independently checkable readout.

The accepted CNF syntax has positive choice clauses with disjoint ownership,
and negative binary clauses whose graph components are cliques. No topology,
representative map, matching, or SAT witness is supplied to solve_matching.
Unsupported is distinct from UNSAT. Integers count declared finite operations;
the implementation is not a verified Turing-machine simulation.
"""
from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass, field
from itertools import combinations
from typing import Any, Iterable

Formula = tuple[tuple[int, ...], ...]


def source(formula: Iterable[Iterable[int]]) -> Formula:
    out = tuple(tuple(c) for c in formula)
    if any(not isinstance(l, int) or isinstance(l, bool) or l == 0
           for c in out for l in c):
        raise ValueError("Literals must be nonzero signed integers.")
    return out


def satisfies(formula: Formula, values: dict[int, bool]) -> bool:
    return all(any(values.get(abs(l), False) == (l > 0) for l in c)
               for c in formula)


@dataclass
class Acquired:
    formula: Formula
    blocks: tuple[tuple[int, ...], ...]
    edges: frozenset[tuple[int, int]]
    atoms: tuple[int, ...]
    representative: dict[int, int]
    resources: tuple[tuple[int, ...], ...]
    representative_atom: dict[tuple[int, int], int]
    operations: dict[str, int]


@dataclass
class Outcome:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)
    reason: str = ""


def acquire(formula: Iterable[Iterable[int]]) -> tuple[Acquired | None, str]:
    f = source(formula)
    atoms = tuple(sorted({abs(l) for c in f for l in c}))
    blocks: list[tuple[int, ...]] = []
    edges: set[tuple[int, int]] = set()
    owner: dict[int, int] = {}
    literal_reads = 0
    for c in f:
        literal_reads += len(c)
        if all(l > 0 for l in c):
            block = tuple(dict.fromkeys(c))
            for v in block:
                if v in owner:
                    return None, "A variable belongs to multiple positive blocks."
                owner[v] = len(blocks)
            blocks.append(block)
        elif len(c) == 2 and all(l < 0 for l in c):
            a, b = sorted((-c[0], -c[1]))
            if a == b:
                return None, "A negative self-loop requires separate pin processing."
            edges.add((a, b))
        else:
            return None, "Clause syntax is outside the matching grammar."

    adjacency = {v: set() for v in atoms}
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    representative: dict[int, int] = {}
    component_pair_checks = 0
    edge_visits = 0
    for v in atoms:
        if v in representative:
            continue
        component: list[int] = []
        pending = [v]
        representative[v] = v
        while pending:
            u = pending.pop()
            component.append(u)
            for w in adjacency[u]:
                edge_visits += 1
                if w not in representative:
                    representative[w] = v
                    pending.append(w)
        for a, b in combinations(component, 2):
            component_pair_checks += 1
            if b not in adjacency[a]:
                return None, "An exclusion component is not a clique."

    representatives: dict[tuple[int, int], int] = {}
    resources: list[tuple[int, ...]] = []
    for i, block in enumerate(blocks):
        row: dict[int, int] = {}
        for v in block:
            row.setdefault(representative[v], v)
        resources.append(tuple(sorted(row)))
        representatives.update({(i, c): v for c, v in row.items()})
    operations = {
        "source_literal_reads": literal_reads,
        "component_edge_visits": edge_visits,
        "component_pair_checks": component_pair_checks,
        "block_resource_incidences": sum(map(len, resources)),
        "atom_count": len(atoms),
        "block_count": len(blocks),
    }
    return Acquired(f, tuple(blocks), frozenset(edges), atoms, representative,
                    tuple(resources), representatives, operations), ""


def find_certificate(acquired: Acquired) -> tuple[dict[str, Any], dict[str, int]]:
    """Augmenting paths, returning a matching or an explicit Hall deficit."""
    left_match: dict[int, int] = {}
    right_match: dict[int, int] = {}
    scans = augmentations = searches = 0
    for start in range(len(acquired.blocks)):
        searches += 1
        queue = deque([start])
        seen_left = {start}
        predecessor: dict[int, int] = {}
        free = None
        while queue and free is None:
            i = queue.popleft()
            for r in acquired.resources[i]:
                scans += 1
                if r in predecessor:
                    continue
                predecessor[r] = i
                if r not in right_match:
                    free = r
                    break
                nxt = right_match[r]
                if nxt not in seen_left:
                    seen_left.add(nxt)
                    queue.append(nxt)
        if free is None:
            demand = sorted(seen_left)
            neighborhood = sorted({r for i in demand for r in acquired.resources[i]})
            assert len(neighborhood) < len(demand)
            return {"kind": "hall", "demand": demand,
                    "neighbors": neighborhood}, {
                        "augmenting_searches": searches,
                        "augmentations": augmentations,
                        "matching_edge_scans": scans,
                    }
        r = free
        while True:
            i = predecessor[r]
            previous = left_match.get(i)
            left_match[i] = r
            right_match[r] = i
            if previous is None:
                break
            r = previous
        augmentations += 1

    picks = [acquired.representative_atom[(i, left_match[i])]
             for i in range(len(acquired.blocks))]
    return {"kind": "matching", "picks": picks}, {
        "augmenting_searches": searches,
        "augmentations": augmentations,
        "matching_edge_scans": scans,
    }


def read_certificate(acquired: Acquired, certificate: dict[str, Any]) -> Outcome:
    """Readout has no dependence on how the proposed certificate was found."""
    if certificate.get("kind") == "matching":
        picks = certificate.get("picks", [])
        if len(picks) != len(acquired.blocks):
            return Outcome("unsupported", reason="Wrong matching domain.")
        if any(v not in acquired.blocks[i] for i, v in enumerate(picks)):
            return Outcome("unsupported", reason="A selected atom is outside its block.")
        if len({acquired.representative[v] for v in picks}) != len(picks):
            return Outcome("unsupported", reason="Selected components are not distinct.")
        selected = set(picks)
        values = {v: v in selected for v in acquired.atoms}
        if not satisfies(acquired.formula, values):
            return Outcome("unsupported", reason="Source witness validation failed.")
        return Outcome("sat", values, certificate)
    if certificate.get("kind") == "hall":
        demand = certificate.get("demand", [])
        if (len(set(demand)) != len(demand) or
                any(not isinstance(i, int) or not 0 <= i < len(acquired.blocks)
                    for i in demand)):
            return Outcome("unsupported", reason="Invalid Hall demand set.")
        neighborhood = {r for i in demand for r in acquired.resources[i]}
        if len(neighborhood) >= len(demand):
            return Outcome("unsupported", reason="No Hall deficit.")
        return Outcome("unsat", certificate={"kind": "hall", "demand": demand,
                                             "neighbors": sorted(neighborhood)})
    return Outcome("unsupported", reason="Unknown certificate kind.")


def solve_matching(formula: Iterable[Iterable[int]]) -> Outcome:
    acquired, reason = acquire(formula)
    if acquired is None:
        return Outcome("unsupported", reason=reason)
    certificate, counts = find_certificate(acquired)
    result = read_certificate(acquired, certificate)
    assert result.status != "unsupported", "Certificate producer failed its reader."
    result.operations = acquired.operations | counts
    assert counts["matching_edge_scans"] <= (
        len(acquired.blocks) * sum(map(len, acquired.resources)))
    return result


def verify_result(formula: Iterable[Iterable[int]], outcome: Outcome) -> bool:
    acquired, _ = acquire(formula)
    if acquired is None:
        return outcome.status == "unsupported"
    checked = read_certificate(acquired, outcome.certificate)
    return checked.status == outcome.status and (
        outcome.status != "sat" or satisfies(acquired.formula, outcome.values))


def block_boundary(block: Iterable[int], edges: Iterable[tuple[int, int]],
                   outside: dict[int, bool]) -> dict[str, Any]:
    """Exact local boundary; callers must retain every additional local factor.

    Edges are oriented (hidden, exterior). Nonempty subset lifts are counted,
    with no internal exclusions and no other occurrence of a hidden atom.
    """
    b = tuple(block)
    if len(set(b)) != len(b):
        raise ValueError("A block enumerates distinct hidden atoms.")
    ns = {v: [] for v in b}
    for a, u in edges:
        if a not in ns or u in ns:
            raise ValueError("Expected hidden-to-exterior incidence.")
        ns[a].append(u)
    available = tuple(v for v in b if all(not outside.get(u, False) for u in ns[v]))
    r = len(available)
    return {"support": r > 0, "available": available,
            "selector_lifts": r, "raw_lifts": (1 << r) - 1,
            "witness": ({v: v == available[0] for v in b} if r else None)}
