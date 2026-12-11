"""Source-acquired pure and exchange parameter elimination.

The algorithm scans literal occurrences, block memberships, and exclusion
neighbors.  It never queries satisfiability while acquiring a reduction.
Every accepted result supplies an actual residual CNF and a checked witness
lift.  Dominance preserves existence; exact twins additionally provide their
nonconstant counting weight.  This Python implementation is tested against the
Lean semantics, not claimed to have been extracted from Lean.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from typing import Iterable, Mapping

CNF = tuple[tuple[int, ...], ...]


def cnf(formula: Iterable[Iterable[int]]) -> CNF:
    result = tuple(tuple(c) for c in formula)
    if any(type(lit) is not int or lit == 0 for c in result for lit in c):
        raise ValueError("Literals must be nonzero signed integers.")
    return result


def variables(formula: CNF) -> tuple[int, ...]:
    return tuple(sorted({abs(lit) for c in formula for lit in c}))


def satisfies(formula: CNF, values: Mapping[int, bool]) -> bool:
    return all(any(bool(values.get(abs(lit), False)) == (lit > 0) for lit in c)
               for c in formula)


def substitute(formula: CNF, variable: int, value: bool,
               cost: Counter | None = None) -> CNF:
    """Actual CNF substitution, preserving order, multiplicity, and empty clauses."""
    out = []
    for clause in formula:
        hit = False
        for lit in clause:
            if cost is not None:
                cost["substitution_literal_reads"] += 1
            hit |= abs(lit) == variable and (lit > 0) == value
        if hit:
            continue
        kept = []
        for lit in clause:
            if cost is not None:
                cost["substitution_literal_reads"] += 1
            if abs(lit) != variable:
                kept.append(lit)
        out.append(tuple(kept))
    return tuple(out)


def pure_at(formula: CNF, variable: int, value: bool) -> bool:
    return all(abs(lit) != variable or (lit > 0) == value
               for c in formula for lit in c)


@dataclass(frozen=True)
class PureTrace:
    source: CNF
    effective_source: CNF
    steps: tuple[tuple[int, bool], ...]
    residual: CNF
    costs: dict[str, int] = field(default_factory=dict, compare=False)

    def lift(self, values: Mapping[int, bool]) -> dict[int, bool]:
        if not validate_pure_trace(self):
            raise ValueError("The proposed pure trace does not match its source.")
        if not satisfies(self.residual, values):
            raise ValueError("The residual assignment is not a model.")
        out = {v: bool(value) for v, value in values.items()}
        for v in variables(self.effective_source):
            out.setdefault(v, False)
        for variable, value in reversed(self.steps):
            out[variable] = value
        if not satisfies(self.effective_source, out):
            raise AssertionError("Residual witness reconstruction failed.")
        return out


def validate_pure_trace(trace: PureTrace) -> bool:
    try:
        source = cnf(trace.source)
        effective = cnf(trace.effective_source)
        if effective[:len(source)] != source:
            return False
        current = effective
        for variable, value in trace.steps:
            if type(variable) is not int or variable <= 0 or type(value) is not bool:
                return False
            if not pure_at(current, variable, value):
                return False
            current = substitute(current, variable, value)
        return current == trace.residual
    except (TypeError, ValueError):
        return False


def pure_eliminate(formula, *, goals=(), continuation=(), preferred=()) -> PureTrace:
    source = cnf(formula)
    goals = tuple(goals)
    protected = cnf(continuation) + cnf((g,) for g in goals)
    effective = source + protected
    current = effective
    steps = []
    cost = Counter(source_validation_literal_reads=sum(map(len, effective)))
    preferred = tuple(preferred)
    while current:
        signs: dict[int, set[bool]] = {}
        for clause in current:
            cost["polarity_clause_reads"] += 1
            for lit in clause:
                cost["polarity_literal_reads"] += 1
                signs.setdefault(abs(lit), set()).add(lit > 0)
        pure = {v: next(iter(s)) for v, s in signs.items() if len(s) == 1}
        if not pure:
            break
        variable = next((v for v in preferred if v in pure), min(pure))
        value = pure[variable]
        steps.append((variable, value))
        current = substitute(current, variable, value, cost)
    cost["steps"] = len(steps)
    cost["repair_writes"] = len(steps)
    cost["initial_literals"] = sum(map(len, effective))
    cost["residual_literals"] = sum(map(len, current))
    cost["full_scan_upper_bound"] = 3 * len(steps) * cost["initial_literals"]
    cost["final_failed_scan_upper_bound"] = cost["initial_literals"]
    cost["certificate_verification_literal_upper_bound"] = (
        (3 * len(steps) + 2) * cost["initial_literals"])
    cost["witness_recheck_literal_upper_bound"] = cost["initial_literals"]
    trace = PureTrace(source, effective, tuple(steps), current, dict(cost))
    if not validate_pure_trace(trace):
        raise AssertionError("Acquired pure trace failed independent validation.")
    return trace


@dataclass(frozen=True)
class BlockSource:
    formula: CNF
    blocks: tuple[tuple[int, ...], ...]
    edges: tuple[tuple[int, int], ...]
    atoms: tuple[int, ...]


def parse_blocks(formula) -> BlockSource:
    formula = cnf(formula)
    blocks, edges = [], []
    for clause in formula:
        if all(lit > 0 for lit in clause):
            blocks.append(clause)
        elif len(clause) == 2 and all(lit < 0 for lit in clause):
            edges.append((-clause[0], -clause[1]))
        else:
            raise ValueError("Source is not positive blocks plus negative binary exclusions.")
    return BlockSource(formula, tuple(blocks), tuple(edges), variables(formula))


def dominance_condition(source: BlockSource, keep: int, drop: int,
                        cost: Counter | None = None) -> bool:
    if keep == drop or keep not in source.atoms or drop not in source.atoms:
        return False
    for block in source.blocks:
        has_keep = has_drop = False
        for v in block:
            if cost is not None:
                cost["block_literal_reads"] += 1
            has_keep |= v == keep
            has_drop |= v == drop
        if has_drop and not has_keep:
            return False
    keep_neighbors, drop_neighbors = set(), set()
    for a, b in source.edges:
        if cost is not None:
            cost["edge_record_reads"] += 1
        if a == b:
            return False
        if a == keep:
            keep_neighbors.add(b)
        if b == keep:
            keep_neighbors.add(a)
        if a == drop:
            drop_neighbors.add(b)
        if b == drop:
            drop_neighbors.add(a)
    for v in keep_neighbors - {keep, drop}:
        if cost is not None:
            cost["neighbor_membership_tests"] += 1
        if v not in drop_neighbors:
            return False
    return True


@dataclass(frozen=True)
class DominanceReduction:
    source: CNF
    continuation: CNF
    keep: int
    drop: int
    residual: CNF
    costs: dict[str, int] = field(default_factory=dict, compare=False)

    @property
    def effective_source(self):
        return self.source + self.continuation

    def repair(self, values: Mapping[int, bool]) -> dict[int, bool]:
        if not validate_dominance(self):
            raise ValueError("The proposed dominance reduction does not match its source.")
        if not satisfies(self.effective_source, values):
            raise ValueError("The source assignment is not a model.")
        out = {v: bool(value) for v, value in values.items()}
        for v in variables(self.effective_source):
            out.setdefault(v, False)
        out[self.keep] = out.get(self.keep, False) or out.get(self.drop, False)
        out[self.drop] = False
        if not satisfies(self.effective_source, out):
            raise AssertionError("Source repair failed.")
        return out

    def project(self, values: Mapping[int, bool]) -> dict[int, bool]:
        out = self.repair(values)
        out.pop(self.drop, None)
        if not satisfies(self.residual, out):
            raise AssertionError("Dominance projection failed.")
        return out

    def lift(self, values: Mapping[int, bool]) -> dict[int, bool]:
        if not validate_dominance(self):
            raise ValueError("The proposed dominance reduction does not match its source.")
        if not satisfies(self.residual, values):
            raise ValueError("The residual assignment is not a model.")
        out = {v: bool(value) for v, value in values.items()}
        for v in variables(self.effective_source):
            out.setdefault(v, False)
        out[self.drop] = False
        if not satisfies(self.effective_source, out):
            raise AssertionError("Dominance witness lift failed.")
        return out


def acquire_dominance(formula, keep: int, drop: int, *, goals=(), continuation=()):
    source = parse_blocks(formula)
    continuation = cnf(continuation) + cnf((g,) for g in goals)
    if any(lit == drop or lit == -keep for c in continuation for lit in c):
        return None
    cost = Counter()
    if not dominance_condition(source, keep, drop, cost):
        return None
    residual = substitute(source.formula + continuation, drop, False, cost)
    return DominanceReduction(source.formula, continuation, keep, drop, residual, dict(cost))


def validate_dominance(reduction: DominanceReduction) -> bool:
    try:
        acquired = acquire_dominance(reduction.source, reduction.keep, reduction.drop,
                                     continuation=reduction.continuation)
        return acquired is not None and acquired == reduction
    except (TypeError, ValueError):
        return False


@dataclass(frozen=True)
class TwinReduction:
    dominance: DominanceReduction
    internal_exclusion: bool

    def weight(self, values: Mapping[int, bool]) -> int:
        """Full-source conditional raw lift count at this residual assignment."""
        if not validate_twins(self):
            raise ValueError("The proposed twin reduction does not match its source.")
        d = self.dominance
        if not satisfies(d.residual, values):
            return 0
        return (2 if self.internal_exclusion else 3) if values.get(d.keep, False) else 1

    def lifts(self, values: Mapping[int, bool]) -> tuple[dict[int, bool], ...]:
        d = self.dominance
        if not self.weight(values):
            return ()
        out = []
        quotient = bool(values.get(d.keep, False))
        for a, b in ((False, False), (False, True), (True, False), (True, True)):
            if (a or b) != quotient or (self.internal_exclusion and a and b):
                continue
            w = {v: bool(value) for v, value in values.items()}
            for v in variables(d.effective_source):
                w.setdefault(v, False)
            w[d.keep], w[d.drop] = a, b
            if not satisfies(d.effective_source, w):
                raise AssertionError("Twin fiber reconstruction failed.")
            out.append(w)
        return tuple(out)


def acquire_twins(formula, keep: int, drop: int, *, goals=(), continuation=()):
    """Exact count mode rejects all protected occurrences of either pair atom."""
    continuation = cnf(continuation) + cnf((g,) for g in goals)
    if any(abs(lit) in (keep, drop) for c in continuation for lit in c):
        return None
    d = acquire_dominance(formula, keep, drop, continuation=continuation)
    if d is None:
        return None
    source = parse_blocks(formula)
    if not dominance_condition(source, drop, keep):
        return None
    internal = (keep, drop) in source.edges or (drop, keep) in source.edges
    return TwinReduction(d, internal)


def validate_twins(reduction: TwinReduction) -> bool:
    try:
        d = reduction.dominance
        acquired = acquire_twins(d.source, d.keep, d.drop, continuation=d.continuation)
        return acquired is not None and acquired == reduction
    except (TypeError, ValueError):
        return False
