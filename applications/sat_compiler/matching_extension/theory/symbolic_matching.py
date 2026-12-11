"""A source-acquired, shared conditional matching representation.

Acquisition stores no truth table and enumerates no parameter assignments.
For a *given* complete Boolean assignment alpha to the acquired deletion set,
evaluate(alpha) returns an actual source witness or an independently readable
conflict/Hall certificate. This is pointwise existential preservation over the
remaining source atoms. Neither raw counting preservation nor polynomial search
for alpha is asserted. The predicate DAG is encoded by shared incidence lists.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from itertools import combinations
from typing import Any, Mapping

from modulator import parse_blocks, acquire_modulator, verify_modulator
from acquired_matching import acquire, read_certificate, satisfies, solve_matching


@dataclass(frozen=True)
class SymbolicMatching:
    formula: tuple[tuple[int, ...], ...]
    blocks: tuple[tuple[int, ...], ...]
    edges: frozenset[tuple[int, int]]
    atoms: tuple[int, ...]
    deleted: tuple[int, ...]
    packing: tuple[tuple[int, int, int], ...]
    # A fixed partition of *all* outside atoms, including unowned atoms.
    resources: tuple[tuple[int, ...], ...]
    # d_i(alpha) = AND of shared negated parameter nodes listed here.
    demand_inputs: tuple[tuple[int, ...], ...]
    # Candidate availability = AND of its shared negated D-neighbor nodes.
    blocker_inputs: tuple[tuple[int, tuple[int, ...]], ...]
    # A nonempty (block, resource) cell ORs these actual source candidates.
    cells: tuple[tuple[int, int, tuple[int, ...]], ...]
    # Each pair contributes NOT alpha[a] OR NOT alpha[b] to parameter safety.
    safety_inputs: tuple[tuple[int, int], ...]
    acquisition_triple_visits: int

    def evaluate(self, alpha: Mapping[int, bool]) -> SymbolicEvaluation:
        return evaluate(self, alpha)

    def storage(self) -> dict[str, int]:
        return storage_counts(self)


@dataclass(frozen=True)
class Realization:
    selected: frozenset[int]
    demanded_blocks: tuple[int, ...]
    # Only demanded, available cells are materialized. A source atom witnesses
    # each surviving cell; no truth-table branch expansion is used.
    cell_witnesses: tuple[tuple[int, int, int], ...]
    residual: tuple[tuple[int, ...], ...]
    conflict: tuple[int, int] | None


@dataclass
class SymbolicEvaluation:
    status: str
    alpha: dict[int, bool]
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)


def fixed_resources(atoms, edges, deleted):
    outside = set(atoms).difference(deleted)
    adjacency = {v: set() for v in outside}
    for a, b in edges:
        if a in outside and b in outside:
            adjacency[a].add(b)
            adjacency[b].add(a)
    remaining = set(outside)
    components = []
    while remaining:
        start = min(remaining)
        remaining.remove(start)
        pending, component = [start], []
        while pending:
            v = pending.pop()
            component.append(v)
            fresh = adjacency[v].intersection(remaining)
            remaining.difference_update(fresh)
            pending.extend(sorted(fresh))
        components.append(tuple(sorted(component)))
    return tuple(components)


def predicate_lists(blocks, edges, deleted, resources):
    d = set(deleted)
    label = {v: j for j, component in enumerate(resources) for v in component}
    adjacency = {v: set() for block in blocks for v in block if v not in d}
    for a, b in edges:
        if a in adjacency and b in d:
            adjacency[a].add(b)
        if b in adjacency and a in d:
            adjacency[b].add(a)
    demands = tuple(tuple(v for v in block if v in d) for block in blocks)
    blockers = tuple((v, tuple(sorted(adjacency[v]))) for v in sorted(adjacency))
    cells = []
    for i, block in enumerate(blocks):
        row = {}
        for v in block:
            if v not in d:
                row.setdefault(label[v], []).append(v)
        cells.extend((i, j, tuple(row[j])) for j in sorted(row))
    safety = tuple((a, b) for a, b in sorted(edges) if a in d and b in d)
    return demands, blockers, tuple(cells), safety


def acquire_symbolic(formula) -> tuple[SymbolicMatching | None, str]:
    """Acquire every structural field from raw signed source clauses."""
    parsed = parse_blocks(formula)
    if parsed is None:
        return None, 'Outside disjoint positive-block / negative-edge grammar.'
    f, blocks, edges, atoms = parsed
    deleted, packing, scans = acquire_modulator(atoms, edges)
    resources = fixed_resources(atoms, edges, deleted)
    demands, blockers, cells, safety = predicate_lists(blocks, edges, deleted, resources)
    interface = SymbolicMatching(f, blocks, edges, atoms, deleted, packing,
                                 resources, demands, blockers, cells, safety, scans)
    assert verify_interface(interface)
    storage_counts(interface)
    return interface, ''


def verify_interface(interface: SymbolicMatching) -> bool:
    """Re-read source incidences and deletion evidence; trust no predicate lists."""
    parsed = parse_blocks(interface.formula)
    if parsed is None:
        return False
    f, blocks, edges, atoms = parsed
    if (f, blocks, edges, atoms) != (interface.formula, interface.blocks,
                                   interface.edges, interface.atoms):
        return False
    if not verify_modulator(atoms, edges, interface.deleted, interface.packing):
        return False
    resources = fixed_resources(atoms, edges, interface.deleted)
    if resources != interface.resources:
        return False
    # This direct clique check is independent of the packed-P3 check.
    if any(tuple(sorted(pair)) not in edges for component in resources
           for pair in combinations(component, 2)):
        return False
    expected = predicate_lists(blocks, edges, interface.deleted, resources)
    return expected == (interface.demand_inputs, interface.blocker_inputs,
                        interface.cells, interface.safety_inputs)


def checked_alpha(interface, alpha):
    if set(alpha) != set(interface.deleted) or any(type(v) is not bool for v in alpha.values()):
        raise ValueError('alpha must give exactly one Boolean value for every acquired parameter.')
    return dict(alpha)


def realize(interface: SymbolicMatching, alpha: Mapping[int, bool]) -> Realization:
    """Substitute alpha into the shared predicates and retain actual cell witnesses."""
    alpha = checked_alpha(interface, alpha)
    selected = frozenset(v for v in interface.deleted if alpha[v])
    conflict = next((edge for edge in interface.safety_inputs
                     if all(alpha[v] for v in edge)), None)
    demanded = tuple(i for i, inputs in enumerate(interface.demand_inputs)
                     if not any(alpha[v] for v in inputs))
    if conflict is not None:
        return Realization(selected, demanded, (), (), conflict)
    live_candidate = {v: not any(alpha[s] for s in inputs)
                      for v, inputs in interface.blocker_inputs}
    wanted = set(demanded)
    witnesses = []
    rows = {i: [] for i in demanded}
    for i, j, candidates in interface.cells:
        if i not in wanted:
            continue
        witness = next((v for v in candidates if live_candidate[v]), None)
        if witness is not None:
            witnesses.append((i, j, witness))
            rows[i].append(witness)
    eligible = {v for _, _, v in witnesses}
    # One actual source representative per live cell suffices for existence.
    # Original exclusion edges, rather than supplied topology, are retained.
    residual = tuple(tuple(rows[i]) for i in demanded) + tuple(
        (-a, -b) for a, b in sorted(interface.edges) if a in eligible and b in eligible)
    return Realization(selected, demanded, tuple(witnesses), residual, None)


def evaluate(interface: SymbolicMatching, alpha: Mapping[int, bool]) -> SymbolicEvaluation:
    """Polynomial pointwise readout. It does not search for a successful alpha."""
    alpha = checked_alpha(interface, alpha)
    r = realize(interface, alpha)
    operations = {'parameter_assignments_evaluated': 1,
                  'predicate_reference_bound': storage_counts(interface)['predicate_references'],
                  'active_blocks': len(r.demanded_blocks),
                  'active_cells': len(r.cell_witnesses), 'matching_edge_scans': 0}
    if r.conflict is not None:
        return SymbolicEvaluation('unsat', alpha, certificate={
            'kind': 'parameter-conflict', 'edge': list(r.conflict)}, operations=operations)
    result = solve_matching(r.residual)
    assert result.status in ('sat', 'unsat'), 'Every residual is a source-derived cluster instance.'
    operations['matching_edge_scans'] = result.operations['matching_edge_scans']
    certificate = {'kind': 'conditional-matching', 'backend': result.certificate}
    if result.status == 'unsat':
        return SymbolicEvaluation('unsat', alpha, certificate=certificate, operations=operations)
    values = {v: (v in r.selected or result.values.get(v, False)) for v in interface.atoms}
    assert satisfies(interface.formula, values)
    assert all(values[v] == alpha[v] for v in interface.deleted)
    return SymbolicEvaluation('sat', alpha, values, certificate, operations)


def verify_evaluation(interface: SymbolicMatching, result: SymbolicEvaluation) -> bool:
    """Read a proposed answer independently of the matching search procedure."""
    if not verify_interface(interface):
        return False
    try:
        r = realize(interface, result.alpha)
    except (TypeError, ValueError, KeyError):
        return False
    certificate = result.certificate
    if r.conflict is not None:
        return (result.status == 'unsat' and certificate.get('kind') == 'parameter-conflict'
                and tuple(certificate.get('edge', [])) == r.conflict)
    if certificate.get('kind') != 'conditional-matching':
        return False
    acquired, _ = acquire(r.residual)
    if acquired is None:
        return False
    checked = read_certificate(acquired, certificate.get('backend', {}))
    if checked.status != result.status or checked.status not in ('sat', 'unsat'):
        return False
    return result.status == 'unsat' or (
        all(type(v) is bool for v in result.values.values())
        and satisfies(interface.formula, result.values)
        and all(result.values.get(v, False) == result.alpha[v] for v in interface.deleted))


def storage_counts(interface: SymbolicMatching) -> dict[str, int]:
    """Count the shared predicate DAG, with an explicit word-count convention.

    Nodes: two constants; one input and shared NOT per parameter; one AND per
    demand and outside owned candidate; one OR per nonempty cell and inside-D
    exclusion edge; one AND for overall parameter safety. Zero-input AND is true.
    References are DAG input wires, including each shared NOT's input wire.
    Empty cells are the single shared false constant and are not materialized.

    Let n=atoms, b=blocks, e=unique exclusion edges. Disjoint ownership gives
    predicate_nodes <= 3+2*n+b+e and predicate_references <= 2*n+3*e.
    The source and structural certificate are stored separately in O(input)
    integer references; bit-length is charged to the input's integer encoding.
    """
    n, b, e = len(interface.atoms), len(interface.blocks), len(interface.edges)
    k, c, s, h = (len(interface.deleted), len(interface.blocker_inputs),
                  len(interface.cells), len(interface.safety_inputs))
    q = sum(map(len, interface.demand_inputs))
    t = sum(len(inputs) for _, inputs in interface.blocker_inputs)
    members = sum(len(vs) for _, _, vs in interface.cells)
    nodes = 3 + 2*k + b + c + s + h
    references = k + q + t + members + 3*h
    assert members == c and s <= c and q <= k and k+c <= n and t+h <= e
    assert nodes <= 3 + 2*n + b + e
    assert references <= 2*n + 3*e
    source_literals = sum(map(len, interface.formula))
    stored_integer_references = (
        source_literals + sum(map(len, interface.blocks)) + 2*e + n + k
        + sum(map(len, interface.packing)) + sum(map(len, interface.resources))
        + q + c + t + 2*s + members + 2*h)
    stored_integer_bound = 2*source_literals + 6*n + 4*e
    assert stored_integer_references <= stored_integer_bound
    return {'atoms': n, 'blocks': b, 'parameters': k, 'fixed_resources': len(interface.resources),
            'source_literal_occurrences': source_literals, 'unique_exclusion_edges': e,
            'raw_exclusion_clause_occurrences': sum(
                len(clause) == 2 and all(v < 0 for v in clause) for clause in interface.formula),
            'demand_references': q, 'candidate_nodes': c, 'blocker_references': t,
            'nonempty_cells': s, 'cell_candidate_references': members,
            'matching_network_vertices': b + len(interface.resources),
            'matching_network_incidence_slots': s,
            'internal_parameter_edges': h, 'predicate_nodes': nodes,
            'predicate_references': references, 'predicate_node_bound': 3+2*n+b+e,
            'predicate_reference_bound': 2*n+3*e,
            'stored_integer_references': stored_integer_references,
            'stored_integer_reference_bound': stored_integer_bound,
            'materialized_parameter_assignments': 0}
