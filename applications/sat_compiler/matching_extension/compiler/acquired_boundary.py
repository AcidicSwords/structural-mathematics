"""Discover, check and compile exact CNF block boundaries from source clauses.

The implementation is executable Python, with independent semantic tests.  The
typed decomposition/readout theorem is in BoundaryReader.lean; this file is not
a mechanically verified translation of Python.  Literal ordering and duplicate
normalization are explicit here.  No exterior truth table is constructed.

An answer concerns extension of a fixed exterior assignment.  Failure for one
exterior assignment is never reported as global source unsatisfiability.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable, Any

from acquired_matching import Formula, source


def _canonical(formula: Formula) -> Formula:
    """Preserve CNF models under duplicate removal and literal/clause ordering."""
    result: list[tuple[int, ...]] = []
    seen: set[tuple[int, ...]] = set()
    for clause in formula:
        row = tuple(sorted(set(clause), key=lambda l: (abs(l), l < 0)))
        if row not in seen:
            result.append(row)
            seen.add(row)
    return tuple(result)


def _atoms(formula: Formula) -> set[int]:
    return {abs(literal) for clause in formula for literal in clause}


@dataclass(frozen=True)
class Expr:
    op: str
    atom: int | None = None
    left: Expr | None = None
    right: Expr | None = None


def _negative_product(neighbors: tuple[int, ...]) -> Expr:
    result = Expr("one")
    for atom in reversed(neighbors):
        result = Expr("mul", left=Expr("neg_atom", atom=atom), right=result)
    return result


def _compile(neighborhoods: tuple[tuple[int, ...], ...]) -> Expr:
    result = Expr("one")
    for neighbors in reversed(neighborhoods):
        factor = Expr("add", left=Expr("one"), right=_negative_product(neighbors))
        result = Expr("mul", left=factor, right=result)
    return Expr("pred", left=result)


def evaluate(expression: Expr, outside: dict[int, bool]) -> tuple[int, int]:
    """Iterative tree evaluation: returned counter counts arithmetic/leaf nodes."""
    work: list[tuple[Expr, bool]] = [(expression, False)]
    values: list[int] = []
    visits = 0
    while work:
        node, ready = work.pop()
        if node.op == "one":
            values.append(1)
            visits += 1
        elif node.op == "neg_atom":
            if node.atom is None:
                raise ValueError("A negative-atom node needs a variable.")
            values.append(0 if outside[node.atom] else 1)
            visits += 1
        elif not ready:
            if node.op not in {"add", "mul", "pred"} or node.left is None:
                raise ValueError("Malformed arithmetic expression.")
            if node.op != "pred" and node.right is None:
                raise ValueError("A binary arithmetic node needs two children.")
            work.append((node, True))
            if node.op != "pred":
                work.append((node.right, False))
            work.append((node.left, False))
        elif node.op == "pred":
            values.append(max(0, values.pop() - 1))
            visits += 1
        else:
            right, left = values.pop(), values.pop()
            values.append(left + right if node.op == "add" else left * right)
            visits += 1
    if len(values) != 1:
        raise ValueError("Malformed arithmetic evaluation stack.")
    return values[0], visits


@dataclass(frozen=True)
class Proposal:
    block: tuple[int, ...]
    outside: Formula
    edges: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class AcquiredBoundary:
    original: Formula
    protected_goals: Formula
    proposal: Proposal
    outside_atoms: tuple[int, ...]
    neighborhoods: tuple[tuple[int, ...], ...]
    expression: Expr
    operations: dict[str, int] = field(default_factory=dict)


def read_decomposition(
    formula: Iterable[Iterable[int]],
    proposal: Proposal,
    protected_goals: Iterable[Iterable[int]] = (),
) -> tuple[AcquiredBoundary | None, str]:
    """Independently validate and rebuild the entire proposed source syntax.

    Duplicate source literals/clauses and duplicate incidence clauses do not
    create independent hidden variables.  A repeated variable in the proposed
    block itself is rejected because it would corrupt lift multiplicity.
    """
    f, goals = source(formula), source(protected_goals)
    if not isinstance(proposal, Proposal):
        return None, "Expected a finite boundary decomposition proposal."
    try:
        b = tuple(proposal.block)
    except TypeError:
        return None, "The proposed hidden block is not a finite sequence."
    if any(not isinstance(a, int) or isinstance(a, bool) or a <= 0 for a in b):
        return None, "Hidden variables must be positive integer labels."
    if len(set(b)) != len(b):
        return None, "The hidden block must enumerate distinct variables."
    hidden = set(b)
    if hidden & _atoms(goals):
        return None, "A protected goal mentions hidden variables; simple lift counting is unsupported."
    try:
        outside = source(proposal.outside)
    except (TypeError, ValueError):
        return None, "Malformed outside clauses."
    if hidden & _atoms(outside):
        return None, "Outside clauses still mention a hidden variable."
    checked_edges: list[tuple[int, int]] = []
    try:
        proposed_edges = tuple(proposal.edges)
    except TypeError:
        return None, "The proposed incidences are not a finite sequence."
    for edge in proposed_edges:
        if not isinstance(edge, (tuple, list)) or len(edge) != 2:
            return None, "An incidence must contain hidden and exterior endpoints."
        a, v = edge
        if (not isinstance(a, int) or isinstance(a, bool) or
                not isinstance(v, int) or isinstance(v, bool) or
                a not in hidden or v <= 0 or v in hidden):
            return None, "Expected a positive-labelled hidden-to-exterior incidence."
        checked_edges.append((a, v))
    edges = tuple(checked_edges)
    rebuilt = outside + (b,) + tuple((-a, -v) for a, v in edges)
    if set(_canonical(f + goals)) != set(_canonical(rebuilt)):
        return None, "Reconstructed clauses differ from the actual source and protected goals."

    # This simple counted implementation mirrors the proved n|E| acquisition.
    neighborhoods = []
    incidence_visits = 0
    for a in b:
        neighbors = []
        for hidden_atom, outside_atom in edges:
            incidence_visits += 1
            if hidden_atom == a:
                neighbors.append(outside_atom)
        neighborhoods.append(tuple(neighbors))
    neighborhoods_tuple = tuple(neighborhoods)
    payload = sum(map(len, neighborhoods_tuple))
    assert payload == len(edges)
    outside_atoms = tuple(sorted(_atoms(f + goals) - hidden))
    operations = {
        "reader_source_literal_reads": sum(map(len, f + goals)),
        "reader_rebuilt_literal_reads": sum(map(len, rebuilt)),
        "neighborhood_incidence_visits": incidence_visits,
        "neighborhood_payload_entries": payload,
        "compiled_tree_nodes": 2 * len(edges) + 4 * len(b) + 2,
        "hidden_variables": len(b),
        "outside_variables": len(outside_atoms),
    }
    result = AcquiredBoundary(
        f, goals, Proposal(b, outside, edges), outside_atoms,
        neighborhoods_tuple, _compile(neighborhoods_tuple), operations,
    )
    return result, ""


def acquire_boundary(
    formula: Iterable[Iterable[int]],
    protected_goals: Iterable[Iterable[int]] = (),
) -> tuple[AcquiredBoundary | None, str]:
    """Discover a lawful block directly from actual positive source clauses."""
    f, goals = source(formula), source(protected_goals)
    rows = _canonical(f)
    goals_norm = _canonical(goals)
    protected = _atoms(goals)
    candidates = clause_visits = literal_visits = 0
    reasons: list[str] = []
    for block in rows:
        if not all(literal > 0 for literal in block):
            continue
        candidates += 1
        hidden = set(block)
        if hidden & protected:
            reasons.append("A protected goal mentions this candidate block.")
            continue
        outside_rows: list[tuple[int, ...]] = []
        edges: list[tuple[int, int]] = []
        reason = ""
        for clause in rows:
            clause_visits += 1
            literal_visits += len(clause)
            if clause == block:
                continue
            hidden_literals = [literal for literal in clause if abs(literal) in hidden]
            if not hidden_literals:
                outside_rows.append(clause)
                continue
            if (len(clause) != 2 or any(literal > 0 for literal in clause) or
                    len(hidden_literals) != 1):
                reason = "A candidate variable has an unaccounted occurrence or an internal exclusion."
                break
            a = -hidden_literals[0]
            v = next(-literal for literal in clause if abs(literal) not in hidden)
            edges.append((a, v))
        if reason:
            reasons.append(reason)
            continue
        outside_rows.extend(goals_norm)
        proposed = Proposal(block, tuple(outside_rows), tuple(edges))
        acquired, reason = read_decomposition(f, proposed, goals)
        if acquired is None:
            reasons.append(reason)
            continue
        acquired.operations.update({
            "source_symbol_size": sum(len(c) + 1 for c in f + goals),
            "normalization_literal_reads": sum(map(len, f + goals)),
            "candidate_blocks_considered": candidates,
            "candidate_clause_visits": clause_visits,
            "candidate_literal_visits": literal_visits,
        })
        return acquired, ""
    return None, reasons[-1] if reasons else "No positive source block is available."


def _formula_value_counted(formula: Formula, values: dict[int, bool]) -> tuple[bool, int]:
    result, reads = True, 0
    for clause in formula:
        clause_value = False
        for literal in clause:
            reads += 1
            value = values[abs(literal)] == (literal > 0)
            clause_value = clause_value or value
        result = result and clause_value
    return result, reads


def read_boundary(acquired: AcquiredBoundary, outside: dict[int, bool]) -> dict[str, Any]:
    """Exact conditional readout for a complete exterior assignment.

    `support=False` is only infeasibility at this exterior.  `witness`, when
    present, satisfies the original unnormalized source and all protected goals.
    """
    if any(a in outside for a in acquired.proposal.block):
        raise ValueError("An exterior assignment must not bind a hidden variable.")
    missing = set(acquired.outside_atoms) - outside.keys()
    if missing:
        raise ValueError("The exterior assignment is incomplete.")
    if any(type(outside[a]) is not bool for a in acquired.outside_atoms):
        raise ValueError("Exterior values must be Boolean.")
    outside_values = {a: outside[a] for a in acquired.outside_atoms}
    local_count, nodes = evaluate(acquired.expression, outside_values)
    available: list[int] = []
    neighborhood_reads = 0
    for a, neighbors in zip(acquired.proposal.block, acquired.neighborhoods):
        permitted = True
        for v in neighbors:
            neighborhood_reads += 1
            value = outside_values[v]
            permitted = permitted and not value
        if permitted:
            available.append(a)
    assert local_count == (1 << len(available)) - 1
    assert nodes == acquired.operations["compiled_tree_nodes"]
    outside_ok, outside_reads = _formula_value_counted(acquired.proposal.outside, outside_values)
    supported = outside_ok and bool(available)
    witness = None
    verification_reads = witness_writes = 0
    if supported:
        witness = dict(outside_values)
        for a in acquired.proposal.block:
            witness[a] = a == available[0]
        witness_writes = len(witness)
        checked, verification_reads = _formula_value_counted(
            acquired.original + acquired.protected_goals, witness)
        assert checked, "The reconstructed witness failed the original source."
    return {
        "status": "extendible" if supported else "infeasible_at_boundary",
        "support": supported,
        "outside_satisfied": outside_ok,
        "available": tuple(available),
        "raw_lifts": local_count if outside_ok else 0,
        "selector_lifts": len(available) if outside_ok else 0,
        "local_raw_lifts": local_count,
        "local_selector_lifts": len(available),
        "witness": witness,
        "operations": {
            "arithmetic_node_evaluations": nodes,
            "neighborhood_literal_reads": neighborhood_reads,
            "outside_clause_literal_reads": outside_reads,
            "source_witness_literal_reads": verification_reads,
            "witness_coordinate_writes": witness_writes,
        },
    }
