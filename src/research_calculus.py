"""Exact finite planning over source-bound, positive Horn implications.

This module checks a *symbolic* calculus. Fact descriptors identify statements,
not completed proofs. An ``admitted`` rule is an external assumption about an
implication; neither a tag nor its digest proves that implication in mathematics.
Candidate proof attempts are excluded from derivation. No commands are executed.

The constructor uses Dijkstra on accumulated fact sets, so a capability can be
reused without paying twice. Costs are declared nonnegative additive transition
costs, not predictions of the effort needed to discover an unknown proof. Replay
checks feasibility and the stated sum, independently of the search; it does not
certify global optimality. Exhaustion concerns only the finite admitted palette.
"""

from dataclasses import asdict, dataclass
import hashlib
import heapq
from itertools import combinations, count
import json
import re
from typing import Literal


SCOPE = ("Finite symbolic implication calculus under externally admitted rules; "
         "no mathematical claim is established by metadata, planning, or replay.")


def _need(condition, message):
    if not condition:
        raise ValueError(message)


def _text(value, label):
    _need(isinstance(value, str) and value.strip(), f"{label} must be nonempty text")


def _sha(value, label):
    _need(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value),
          f"{label} must be a lowercase SHA256 digest")


def _ids(values, label, *, nonempty=False):
    _need(isinstance(values, (tuple, list)), f"{label} must be a finite list or tuple")
    for value in values:
        _text(value, label)
    _need(len(set(values)) == len(values), f"{label} contains duplicate IDs")
    _need(not nonempty or values, f"{label} must not be empty")
    return tuple(sorted(values))


def _nonnegative(value, label):
    _need(type(value) is int and value >= 0, f"{label} must be a nonnegative integer")


def _hash(value):
    encoded = json.dumps(value, sort_keys=True, ensure_ascii=False,
                         separators=(",", ":"), allow_nan=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


@dataclass(frozen=True)
class Source:
    id: str
    sha256: str

    def __post_init__(self):
        _text(self.id, "source ID")
        _sha(self.sha256, "source digest")


@dataclass(frozen=True)
class Fact:
    id: str
    kind: str
    statement_sha256: str
    source_ids: tuple[str, ...]
    contract_ids: tuple[str, ...]

    def __post_init__(self):
        _text(self.id, "fact ID")
        _text(self.kind, "fact kind")
        _sha(self.statement_sha256, "statement digest")
        for field in ("source_ids", "contract_ids"):
            object.__setattr__(self, field, _ids(getattr(self, field), field, nonempty=True))


@dataclass(frozen=True)
class Rule:
    id: str
    premises: tuple[str, ...]
    conclusion: str
    cost: int
    source_ids: tuple[str, ...]
    contract_ids: tuple[str, ...]
    admission: Literal["candidate", "admitted"] = "candidate"

    def __post_init__(self):
        _text(self.id, "rule ID")
        _text(self.conclusion, "rule conclusion")
        _nonnegative(self.cost, "rule cost")
        object.__setattr__(self, "premises", _ids(self.premises, "rule premises"))
        for field in ("source_ids", "contract_ids"):
            object.__setattr__(self, field, _ids(getattr(self, field), field, nonempty=True))
        _need(isinstance(self.admission, str) and self.admission in {"candidate", "admitted"},
              "unknown rule admission")


@dataclass(frozen=True)
class Problem:
    sources: tuple[Source, ...]
    facts: tuple[Fact, ...]
    rules: tuple[Rule, ...]
    initial_facts: tuple[str, ...]

    def __post_init__(self):
        for field, cls in (("sources", Source), ("facts", Fact), ("rules", Rule)):
            values = getattr(self, field)
            _need(isinstance(values, (tuple, list)), f"{field} must be a finite list or tuple")
            _need(all(isinstance(value, cls) for value in values), f"invalid {field} descriptor")
            _need(len({value.id for value in values}) == len(values), f"duplicate {field} ID")
            object.__setattr__(self, field, tuple(sorted(values, key=lambda value: value.id)))
        sources = {source.id for source in self.sources}
        facts = {fact.id for fact in self.facts}
        for descriptor in (*self.facts, *self.rules):
            _need(set(descriptor.source_ids) <= sources,
                  f"unknown source in {descriptor.id}")
        for rule in self.rules:
            _need({rule.conclusion, *rule.premises} <= facts, f"unknown fact in rule {rule.id}")
        initial = _ids(self.initial_facts, "initial facts")
        _need(set(initial) <= facts, "unknown initial fact")
        object.__setattr__(self, "initial_facts", initial)


@dataclass(frozen=True)
class Application:
    rule_id: str
    rule_sha256: str
    cost: int

    def __post_init__(self):
        _text(self.rule_id, "application rule ID")
        _sha(self.rule_sha256, "application rule digest")
        _nonnegative(self.cost, "application cost")


@dataclass(frozen=True)
class Plan:
    problem_sha256: str
    initial_facts: tuple[str, ...]
    target: str
    applications: tuple[Application, ...]
    total_cost: int

    def __post_init__(self):
        _sha(self.problem_sha256, "problem digest")
        _text(self.target, "plan target")
        _nonnegative(self.total_cost, "plan total cost")
        object.__setattr__(self, "initial_facts", _ids(self.initial_facts, "plan initial facts"))
        _need(isinstance(self.applications, (tuple, list)) and
              all(isinstance(a, Application) for a in self.applications), "invalid applications")
        object.__setattr__(self, "applications", tuple(self.applications))


@dataclass(frozen=True)
class ReplayResult:
    target: str
    total_cost: int
    reached_facts: tuple[str, ...]


@dataclass(frozen=True)
class SearchResult:
    status: Literal["found", "unreachable_in_palette", "unresolved"]
    plan: Plan | None
    expanded_states: int


@dataclass(frozen=True)
class SupportResult:
    status: Literal["complete", "unresolved"]
    problem_sha256: str
    target: str
    optional_facts: tuple[str, ...]
    supports: tuple[tuple[str, ...], ...]
    checked_subsets: int


def problem_digest(problem: Problem) -> str:
    """Bind the whole finite palette, descriptors, source snapshots and seed set."""
    return _hash({"schema": "research-calculus-1", "problem": asdict(problem)})


def rule_digest(problem: Problem, rule_id: str) -> str:
    """Bind an individual rule to its statement descriptors and source snapshots."""
    rules = {rule.id: rule for rule in problem.rules}
    _need(rule_id in rules, f"unknown rule {rule_id}")
    rule = rules[rule_id]
    facts = [fact for fact in problem.facts if fact.id in {*rule.premises, rule.conclusion}]
    source_ids = set(rule.source_ids).union(*(set(f.source_ids) for f in facts))
    sources = [source for source in problem.sources if source.id in source_ids]
    return _hash({"schema": "research-rule-1", "rule": asdict(rule),
                  "facts": [asdict(fact) for fact in facts],
                  "sources": [asdict(source) for source in sources]})


def _query(problem, target):
    _text(target, "target")
    _need(target in {fact.id for fact in problem.facts}, f"unknown target {target}")


def _additional(problem, facts):
    extra = _ids(facts, "additional facts")
    _need(set(extra) <= {fact.id for fact in problem.facts}, "unknown additional fact")
    return extra


def closure(problem: Problem, additional_facts=()) -> frozenset[str]:
    """Least positive closure under admitted rules, assuming all supplied seeds.

    Additional facts are hypotheses, not newly verified statements. Candidate
    rules never enter this closure, even when every premise is present.
    """
    reached = set(problem.initial_facts) | set(_additional(problem, additional_facts))
    while True:
        before = len(reached)
        for rule in problem.rules:
            if rule.admission == "admitted" and set(rule.premises) <= reached:
                reached.add(rule.conclusion)
        if len(reached) == before:
            return frozenset(reached)


def replay(problem: Problem, expected_target: str, plan: Plan) -> ReplayResult:
    """Check a feasible plan without running the constructor or assuming optimality.

    The caller supplies the current source/rule snapshot and requested target;
    accepting the certificate establishes only this finite symbolic derivation.
    """
    _query(problem, expected_target)
    _need(isinstance(plan, Plan), "expected a parsed Plan")
    _need(plan.problem_sha256 == problem_digest(problem), "problem/source snapshot mismatch")
    _need(plan.initial_facts == problem.initial_facts, "initial fact mismatch")
    _need(plan.target == expected_target, "requested target mismatch")
    rules = {rule.id: rule for rule in problem.rules}
    reached = set(problem.initial_facts)
    total = 0
    for application in plan.applications:
        _need(application.rule_id in rules, f"unknown application rule {application.rule_id}")
        rule = rules[application.rule_id]
        _need(rule.admission == "admitted", f"candidate rule is not admitted: {rule.id}")
        _need(application.rule_sha256 == rule_digest(problem, rule.id),
              f"rule/source digest mismatch: {rule.id}")
        _need(set(rule.premises) <= reached, f"missing premise for rule {rule.id}")
        _need(application.cost == rule.cost, f"application cost mismatch: {rule.id}")
        reached.add(rule.conclusion)
        total += rule.cost
    _need(total == plan.total_cost, "total cost mismatch")
    _need(expected_target in reached, "target was not reached")
    return ReplayResult(expected_target, total, tuple(sorted(reached)))


def minimum_plan(problem: Problem, target: str, max_expanded_states=None) -> SearchResult:
    """Find minimum declared cost among plans in the finite admitted palette.

    A state is the accumulated fact set. Adding an already known fact is skipped:
    with nonnegative costs and no deletion this cannot improve a minimum plan.
    Worst-case search is exponential in the number of facts. A cap bounds states
    whose outgoing rules are examined. Popping an already reached target needs
    no expansion. Cap exhaustion means unresolved, never mathematical impossibility.
    """
    _query(problem, target)
    if max_expanded_states is not None:
        _nonnegative(max_expanded_states, "state cap")
    initial = frozenset(problem.initial_facts)
    serial = count()
    frontier = [(0, next(serial), initial)]
    distance = {initial: 0}
    parents = {}
    rules = [rule for rule in problem.rules if rule.admission == "admitted"]
    expanded = 0
    while frontier:
        cost, _, state = heapq.heappop(frontier)
        if cost != distance[state]:
            continue
        if target in state:
            applications = []
            cursor = state
            while cursor != initial:
                previous, rule = parents[cursor]
                applications.append(Application(rule.id, rule_digest(problem, rule.id), rule.cost))
                cursor = previous
            plan = Plan(problem_digest(problem), problem.initial_facts, target,
                        tuple(reversed(applications)), cost)
            return SearchResult("found", plan, expanded)
        if max_expanded_states is not None and expanded >= max_expanded_states:
            return SearchResult("unresolved", None, expanded)
        expanded += 1
        for rule in rules:
            if rule.conclusion in state or not set(rule.premises) <= state:
                continue
            successor = state | {rule.conclusion}
            proposed = cost + rule.cost
            if successor not in distance or proposed < distance[successor]:
                distance[successor] = proposed
                parents[successor] = (state, rule)
                heapq.heappush(frontier, (proposed, next(serial), successor))
    return SearchResult("unreachable_in_palette", None, expanded)


def minimal_supports(problem: Problem, target: str, optional_facts,
                     max_subsets=None) -> SupportResult:
    """Find all inclusion-minimal optional hypotheses sufficient for the target.

    This is a hypothetical support query, not admission of those hypotheses.
    Subsets are examined in increasing cardinality. Each reported support is
    minimal even on an unresolved capped run; only completeness remains unknown.
    The cap counts considered subsets, including supersets pruned by a found
    support. Enumeration is exponential in the optional-fact count.
    """
    _query(problem, target)
    optional = _additional(problem, optional_facts)
    if max_subsets is not None:
        _nonnegative(max_subsets, "subset cap")
    supports = []
    checked = 0
    binding = problem_digest(problem)

    def result(status):
        return SupportResult(status, binding, target, optional, tuple(supports), checked)

    for size in range(len(optional) + 1):
        for candidate in combinations(optional, size):
            if max_subsets is not None and checked >= max_subsets:
                return result("unresolved")
            checked += 1
            if any(set(support) <= set(candidate) for support in supports):
                continue
            if target in closure(problem, candidate):
                supports.append(candidate)
                if not candidate:
                    return result("complete")
    return result("complete")


def plan_to_dict(plan: Plan) -> dict:
    """Return a JSON-compatible certificate; source objects are supplied separately."""
    return {"problem_sha256": plan.problem_sha256, "initial_facts": list(plan.initial_facts),
            "target": plan.target, "applications": [asdict(a) for a in plan.applications],
            "total_cost": plan.total_cost}


def plan_from_dict(value: dict) -> Plan:
    """Strictly parse the certificate shape before independent symbolic replay."""
    fields = {"problem_sha256", "initial_facts", "target", "applications", "total_cost"}
    _need(isinstance(value, dict) and set(value) == fields, "invalid plan fields")
    _need(isinstance(value["applications"], list), "applications must be a finite JSON list")
    applications = []
    for item in value["applications"]:
        _need(isinstance(item, dict) and set(item) == {"rule_id", "rule_sha256", "cost"},
              "invalid application fields")
        applications.append(Application(**item))
    return Plan(value["problem_sha256"], value["initial_facts"], value["target"],
                tuple(applications), value["total_cost"])
