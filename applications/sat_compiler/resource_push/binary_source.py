"""Complete source-derived binary-CNF receiver with replayable closure.

All implication edges are acquired from actual source clauses.  Breadth-first
search acquires exact reflexive reachability and actual contradiction paths;
the reader independently reconstructs it by a bitset Warshall recurrence.
The satisfying rank is m*|predecessors(literal)| + min(SCC(literal)), m=2*n.
Literal l is true precisely when rank(neg(l)) < rank(l).

This is a polynomial receiver for binary CNF, not a width theorem or an oracle
for the remaining arbitrary-CNF frontier.  It preserves model existence only.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from pathlib import Path
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'matching_extension/compiler'))
from acquired_matching import source, satisfies
from source_binding import source_digest


@dataclass
class BinaryResult:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)


def digest(formula):
    return source_digest(formula)


def source_graph(formula):
    f = source(formula)
    if any(len(clause) > 2 for clause in f):
        raise ValueError('The binary receiver requires clauses of length at most two.')
    atoms = tuple(sorted({abs(lit) for clause in f for lit in clause}))
    n = len(atoms)
    positive = {v: i for i, v in enumerate(atoms)}

    def index(literal):
        return positive[abs(literal)] + (n if literal < 0 else 0)

    occurrences = []
    for owner, clause in enumerate(f):
        if not clause:
            continue
        a, b = (clause[0], clause[0]) if len(clause) == 1 else clause
        occurrences.extend(((index(-a), index(b), owner), (index(-b), index(a), owner)))
    adjacency = [set() for _ in range(2 * n)]
    for a, b, _ in occurrences:
        adjacency[a].add(b)
    return f, atoms, tuple(occurrences), tuple(tuple(sorted(row)) for row in adjacency)


def bfs_closure(adjacency):
    reachability, predecessors = [], []
    edge_reads = reached_vertices = 0
    for start in range(len(adjacency)):
        parents = {start: start}
        queue = deque([start])
        while queue:
            vertex = queue.popleft()
            reached_vertices += 1
            for following in adjacency[vertex]:
                edge_reads += 1
                if following not in parents:
                    parents[following] = vertex
                    queue.append(following)
        reachability.append(sum(1 << vertex for vertex in parents))
        predecessors.append(parents)
    return tuple(reachability), predecessors, edge_reads, reached_vertices


def closure_ranks(reachability):
    m = len(reachability)
    ranks = []
    for a in range(m):
        predecessor_count = sum(bool(reachability[u] & (1 << a)) for u in range(m))
        representative = min(u for u in range(m)
                             if reachability[a] & (1 << u) and reachability[u] & (1 << a))
        ranks.append(m * predecessor_count + representative)
    return tuple(ranks)


def actual_path(predecessors, start, end):
    path = [end]
    while path[-1] != start:
        path.append(predecessors[start][path[-1]])
    return tuple(reversed(path))


def solve_binary(formula):
    f = source(formula)
    if any(len(clause) > 2 for clause in f):
        return BinaryResult('unsupported', certificate={'kind': 'nonbinary-source', 'source': f})
    f, atoms, implications, adjacency = source_graph(f)
    ops = dict(source_literal_reads=sum(map(len, f)), source_clause_reads=len(f),
        implication_occurrences=len(implications), implication_edges=sum(map(len, adjacency)),
        literal_vertices=len(adjacency), closure_searches=0, closure_edge_reads=0,
        closure_reached_vertices=0, rank_predecessor_slots=0, closure_storage_bits=0)
    base = {'source': f, 'source_sha256': digest(f)}
    empty = next((i for i, clause in enumerate(f) if not clause), None)
    if empty is not None:
        return BinaryResult('unsat', certificate=dict(base, kind='binary-empty-clause', index=empty), operations=ops)
    reachability, predecessors, reads, visits = bfs_closure(adjacency)
    ranks = closure_ranks(reachability)
    m, n = len(adjacency), len(atoms)
    ops.update(closure_searches=m, closure_edge_reads=reads, closure_reached_vertices=visits,
               rank_predecessor_slots=m * m, closure_storage_bits=m * m)
    certificate = dict(base, kind='binary-implications', atoms=atoms,
                       implications=implications, reachability=reachability, ranks=ranks)
    bad = next((i for i in range(n) if reachability[i] & (1 << (n + i))
                and reachability[n + i] & (1 << i)), None)
    if bad is not None:
        certificate['contradiction'] = (bad, actual_path(predecessors, bad, n + bad),
                                        actual_path(predecessors, n + bad, bad))
        return BinaryResult('unsat', certificate=certificate, operations=ops)
    values = {atom: ranks[n + i] < ranks[i] for i, atom in enumerate(atoms)}
    if not satisfies(f, values):
        raise AssertionError('The exact implication predecessor ranking failed source reconstruction.')
    certificate['contradiction'] = None
    return BinaryResult('sat', values, certificate, ops)


def warshall_closure(adjacency):
    # This reader uses neither the producer BFS nor its predecessor choices.
    rows = [(1 << i) | sum(1 << v for v in row) for i, row in enumerate(adjacency)]
    for middle in range(len(rows)):
        bit = 1 << middle
        for start in range(len(rows)):
            if rows[start] & bit:
                rows[start] |= rows[middle]
    return tuple(rows)


def valid_path(path, start, end, adjacency):
    return (isinstance(path, tuple) and 1 <= len(path) <= len(adjacency) + 1
            and path[0] == start and path[-1] == end
            and all(type(v) is int and 0 <= v < len(adjacency) for v in path)
            and all(b in adjacency[a] for a, b in zip(path, path[1:])))


def verify_binary(formula, result):
    try:
        if (not isinstance(result, BinaryResult) or result.status not in ('sat', 'unsat')
                or not isinstance(result.values, dict)
                or any(type(v) is not bool for v in result.values.values())):
            return False
        f, atoms, implications, adjacency = source_graph(formula)
        cert = result.certificate
        if cert.get('source') != f or cert.get('source_sha256') != digest(f):
            return False
        if cert.get('kind') == 'binary-empty-clause':
            index = cert.get('index')
            return (result.status == 'unsat' and not result.values and type(index) is int
                    and 0 <= index < len(f) and not f[index])
        if cert.get('kind') != 'binary-implications' or any(not clause for clause in f):
            return False
        m, n = len(adjacency), len(atoms)
        reachability = cert['reachability']
        if (cert.get('atoms') != atoms or cert.get('implications') != implications
                or not isinstance(reachability, tuple) or len(reachability) != m
                or any(type(mask) is not int or not 0 <= mask < 1 << m for mask in reachability)
                or reachability != warshall_closure(adjacency)):
            return False
        ranks = cert['ranks']
        if (not isinstance(ranks, tuple) or any(type(rank) is not int for rank in ranks)
                or ranks != closure_ranks(reachability)):
            return False
        contradiction = cert['contradiction']
        if result.status == 'unsat':
            if not isinstance(contradiction, tuple) or len(contradiction) != 3 or result.values:
                return False
            variable, forward, backward = contradiction
            return (type(variable) is int and 0 <= variable < n
                    and valid_path(forward, variable, variable + n, adjacency)
                    and valid_path(backward, variable + n, variable, adjacency))
        if contradiction is not None:
            return False
        if any(reachability[i] & (1 << (n + i)) and reachability[n + i] & (1 << i)
               for i in range(n)):
            return False
        values = {atom: ranks[n + i] < ranks[i] for i, atom in enumerate(atoms)}
        return result.values == values and satisfies(f, values)
    except (TypeError, ValueError, AttributeError, KeyError, IndexError):
        return False
