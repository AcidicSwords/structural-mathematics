"""Exact finite tests of symbolic planning/replay, not proofs of project claims.

The independent oracle enumerates every fact subset in cardinality order; it
does not call the heap-based constructor. The fixtures use synthetic statements
and explicitly assumed symbolic rules, with no automatic promotion to Lean facts.
"""

from dataclasses import replace
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import research_calculus as calculus


def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def rule(name, premises, conclusion, cost, admission="admitted"):
    return calculus.Rule(name, tuple(premises), conclusion, cost,
                         ("synthetic_source",), ("DEMO.AND",), admission)


def problem(rules, initial=("seed",), extra_facts=()):
    names = set(initial) | set(extra_facts)
    for item in rules:
        names |= {*item.premises, item.conclusion}
    return calculus.Problem(
        (calculus.Source("synthetic_source", sha("synthetic implication fixture v1")),),
        tuple(calculus.Fact(name, "synthetic_statement", sha(f"synthetic statement: {name}"),
                            ("synthetic_source",), ("DEMO.AND",)) for name in sorted(names)),
        tuple(rules), tuple(initial))


def shared_capability_problem():
    return problem([
        rule("direct_a", ("seed",), "a", 4),
        rule("direct_b", ("seed",), "b", 4),
        rule("shared", ("seed",), "h", 5),
        rule("reuse_a", ("h",), "a", 0),
        rule("reuse_b", ("h",), "b", 0),
        rule("finish", ("a", "b"), "target", 0),
    ])


def missing_assumptions_problem():
    return problem([rule("ux", ("u",), "x", 3), rule("vy", ("v",), "y", 4),
                    rule("xy", ("x", "y"), "target", 0),
                    rule("w", ("w",), "target", 9)])


def certificate(problem, target, names):
    rules = {item.id: item for item in problem.rules}
    applications = tuple(calculus.Application(name, calculus.rule_digest(problem, name),
                                              rules[name].cost) for name in names)
    return calculus.Plan(calculus.problem_digest(problem), problem.initial_facts, target,
                         applications, sum(item.cost for item in applications))


def exhaustive_cost(problem, target):
    """Enumerate the complete monotone fact-state DAG, independently of Dijkstra."""
    bits = {fact.id: 1 << i for i, fact in enumerate(problem.facts)}
    initial = sum(bits[name] for name in problem.initial_facts)
    table = {initial: 0}
    rules = [(sum(bits[name] for name in item.premises), bits[item.conclusion], item.cost)
             for item in problem.rules if item.admission == "admitted"]
    for cardinality in range(len(bits) + 1):
        for state in range(1 << len(bits)):
            if state.bit_count() != cardinality or state not in table:
                continue
            for required, output, cost in rules:
                if required & state == required and not output & state:
                    successor = state | output
                    candidate = table[state] + cost
                    if successor not in table or candidate < table[successor]:
                        table[successor] = candidate
    attained = [cost for state, cost in table.items() if state & bits[target]]
    return min(attained) if attained else None


def reference_closure(problem, extra=()):
    reached = set(problem.initial_facts) | set(extra)
    for _ in range(len(problem.facts)):
        next_stage = reached | {r.conclusion for r in problem.rules
                                if r.admission == "admitted" and
                                all(premise in reached for premise in r.premises)}
        if next_stage == reached:
            return reached
        reached = next_stage
    return reached


def exhaustive_supports(problem, target, optional):
    sufficient = []
    for size in range(len(optional) + 1):
        for subset in combinations(optional, size):
            if target in reference_closure(problem, subset):
                sufficient.append(frozenset(subset))
    return {s for s in sufficient if not any(t < s for t in sufficient)}


class ResearchCalculusTests(unittest.TestCase):
    exhaustive_cost_cases = 0
    exhaustive_support_cases = 0

    def test_shared_capability_defeats_independent_prerequisite_costs(self):
        model = shared_capability_problem()
        result = calculus.minimum_plan(model, "target")
        self.assertEqual(result.status, "found")
        self.assertEqual(result.plan.total_cost, 5)
        self.assertEqual(calculus.replay(model, "target", result.plan).total_cost, 5)
        independent = sum(calculus.minimum_plan(model, name).plan.total_cost for name in ("a", "b"))
        self.assertEqual(independent, 8)
        self.assertGreater(independent, result.plan.total_cost)
        self.assertEqual([step.rule_id for step in result.plan.applications].count("shared"), 1)

    def test_replay_roundtrip_is_independent_of_constructor(self):
        model = shared_capability_problem()
        plan = calculus.minimum_plan(model, "target").plan
        restored = calculus.plan_from_dict(json.loads(json.dumps(calculus.plan_to_dict(plan))))
        self.assertEqual(restored, plan)
        with patch.object(calculus, "minimum_plan", side_effect=RuntimeError("constructor disabled")):
            self.assertIn("target", calculus.replay(model, "target", restored).reached_facts)

    def test_replay_establishes_feasibility_not_optimality(self):
        model = shared_capability_problem()
        expensive = certificate(model, "target", ("direct_a", "direct_b", "finish"))
        self.assertEqual(calculus.replay(model, "target", expensive).total_cost, 8)
        self.assertEqual(calculus.minimum_plan(model, "target").plan.total_cost, 5)

    def test_rejects_missing_premise_identity_target_and_cost(self):
        model = shared_capability_problem()
        plan = calculus.minimum_plan(model, "target").plan
        bad = [
            (replace(plan, applications=(plan.applications[-1],), total_cost=0), "missing premise"),
            (replace(plan, applications=(), total_cost=0), "not reached"),
            (replace(plan, target="a"), "target mismatch"),
            (replace(plan, initial_facts=("seed", "a")), "initial fact mismatch"),
            (replace(plan, total_cost=6), "total cost mismatch"),
            (replace(plan, applications=(replace(plan.applications[0], cost=6),)
                     + plan.applications[1:]), "application cost mismatch"),
            (replace(plan, applications=(replace(plan.applications[0], rule_id="unknown"),)
                     + plan.applications[1:]), "unknown application rule"),
            (replace(plan, applications=(replace(plan.applications[0], rule_sha256=sha("wrong")),)
                     + plan.applications[1:]), "digest mismatch"),
        ]
        for candidate, reason in bad:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                calculus.replay(model, "target", candidate)

    def test_rejects_changed_sources_rules_and_statement_descriptors(self):
        model = shared_capability_problem()
        plan = calculus.minimum_plan(model, "target").plan
        changed_source = replace(model, sources=(replace(model.sources[0], sha256=sha("new source")),))
        changed_rules = replace(model, rules=tuple(replace(r, cost=6) if r.id == "shared" else r
                                                    for r in model.rules))
        changed_claim = replace(model, facts=tuple(replace(f, statement_sha256=sha("new statement"))
                                                    if f.id == "h" else f for f in model.facts))
        for changed in (changed_source, changed_rules, changed_claim):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "snapshot mismatch"):
                calculus.replay(changed, "target", plan)
            # Replacing the broad snapshot alone cannot hide a stale applied rule.
            rebound = replace(plan, problem_sha256=calculus.problem_digest(changed))
            with self.assertRaisesRegex(ValueError, "rule/source digest mismatch"):
                calculus.replay(changed, "target", rebound)

    def test_candidates_cannot_enter_closure_or_replay(self):
        candidate = rule("attempt", ("seed",), "target", 0, "candidate")
        model = problem([candidate])
        self.assertNotIn("target", calculus.closure(model))
        self.assertEqual(calculus.minimum_plan(model, "target").status, "unreachable_in_palette")
        forged = certificate(model, "target", ("attempt",))
        with self.assertRaisesRegex(ValueError, "candidate rule"):
            calculus.replay(model, "target", forged)
        self.assertEqual(calculus.Rule("default", (), "target", 0,
                                       ("synthetic_source",), ("DEMO.AND",)).admission, "candidate")

    def test_budget_exhaustion_is_unresolved_and_initial_target_is_free(self):
        model = shared_capability_problem()
        for cap in (0, 1, 2):
            result = calculus.minimum_plan(model, "target", cap)
            self.assertEqual(result.status, "unresolved")
            self.assertEqual(result.expanded_states, cap)
            self.assertIsNone(result.plan)
        initial = calculus.minimum_plan(model, "seed", 0)
        self.assertEqual(initial.status, "found")
        self.assertEqual(initial.plan.total_cost, 0)
        self.assertEqual(initial.plan.applications, ())

    def test_empty_premises_zero_cost_and_unseeded_cycles(self):
        axiom = problem([rule("assumed", (), "target", 0)])
        self.assertEqual(calculus.minimum_plan(axiom, "target").plan.total_cost, 0)
        cycle = problem([rule("ab", ("a",), "b", 0), rule("ba", ("b",), "a", 0),
                         rule("finish", ("a", "b"), "target", 1)])
        self.assertEqual(calculus.closure(cycle), frozenset(("seed",)))
        self.assertEqual(calculus.minimum_plan(cycle, "target").status, "unreachable_in_palette")
        seeded = replace(cycle, initial_facts=("seed", "a"))
        self.assertEqual(calculus.minimum_plan(seeded, "target").plan.total_cost, 1)

    def test_big_integer_costs_remain_exact(self):
        big = 10**100
        model = problem([rule("direct", ("seed",), "target", big + 2),
                         rule("first", ("seed",), "h", big),
                         rule("second", ("h",), "target", 1)])
        plan = calculus.minimum_plan(model, "target").plan
        self.assertEqual(plan.total_cost, big + 1)
        self.assertEqual(calculus.replay(model, "target", plan).total_cost, big + 1)

    def test_exact_exhaustive_comparison_of_tiny_costed_palettes(self):
        shapes = [("sa", ("seed",), "a"), ("sb", ("seed",), "b"),
                  ("ab", ("a",), "b"), ("ba", ("b",), "a"),
                  ("and", ("a", "b"), "target"), ("direct", ("seed",), "target")]
        models = [problem([rule(name, premises, conclusion, cost)
                           for (name, premises, conclusion), cost in zip(shapes, costs)])
                  for costs in product((0, 1, 3), repeat=6)]
        models += [problem([rule(name, premises, conclusion, i + 1,
                                 "admitted" if mask & (1 << i) else "candidate")
                            for i, (name, premises, conclusion) in enumerate(shapes)])
                   for mask in range(64)]
        unreachable = 0
        for index, model in enumerate(models):
            with self.subTest(case=index):
                expected = exhaustive_cost(model, "target")
                result = calculus.minimum_plan(model, "target")
                if expected is None:
                    unreachable += 1
                    self.assertEqual(result.status, "unreachable_in_palette")
                    self.assertIsNone(result.plan)
                else:
                    self.assertEqual(result.status, "found")
                    self.assertEqual(result.plan.total_cost, expected)
                    calculus.replay(model, "target", result.plan)
        self.assertGreater(unreachable, 0)
        type(self).exhaustive_cost_cases = len(models)

    def test_minimal_missing_assumptions_form_an_antichain(self):
        model = missing_assumptions_problem()
        result = calculus.minimal_supports(model, "target", ("u", "v", "w"))
        self.assertEqual(result.status, "complete")
        self.assertEqual({frozenset(s) for s in result.supports},
                         {frozenset(("w",)), frozenset(("u", "v"))})
        self.assertNotIn("target", calculus.closure(model))
        capped = calculus.minimal_supports(model, "target", ("u", "v", "w"), 4)
        self.assertEqual(capped.status, "unresolved")
        self.assertEqual(capped.supports, (("w",),))
        self.assertEqual(capped.checked_subsets, 4)
        for support in capped.supports:
            self.assertIn(frozenset(support), exhaustive_supports(model, "target", ("u", "v", "w")))

    def test_support_boundaries_and_exhaustive_admission_palettes(self):
        shapes = [("sa", ("seed",), "a"), ("sb", ("seed",), "b"),
                  ("ab", ("a",), "b"), ("ba", ("b",), "a"),
                  ("and", ("a", "b"), "target"), ("direct", ("seed",), "target")]
        for mask in range(64):
            model = problem([rule(name, premises, conclusion, 1,
                                  "admitted" if mask & (1 << i) else "candidate")
                             for i, (name, premises, conclusion) in enumerate(shapes)])
            expected = exhaustive_supports(model, "target", ("a", "b"))
            result = calculus.minimal_supports(model, "target", ("a", "b"))
            self.assertEqual(result.status, "complete")
            self.assertEqual({frozenset(s) for s in result.supports}, expected)
        type(self).exhaustive_support_cases = 64
        model = problem([], extra_facts=("target",))
        self.assertEqual(calculus.minimal_supports(model, "target", ()).supports, ())
        self.assertEqual(calculus.minimal_supports(model, "target", ("target",)).supports,
                         (("target",),))
        self.assertEqual(calculus.minimal_supports(model, "seed", ("seed",), 1).supports, ((),))
        self.assertEqual(calculus.minimal_supports(model, "target", (), 0).status, "unresolved")

    def test_derived_macro_preserves_symbolic_closure_in_every_seed_context(self):
        rules = [rule("ab", ("a",), "b", 1), rule("bc", ("b",), "c", 1)]
        for flags in product((False, True), repeat=3):
            seeds = tuple(name for name, include in zip(("a", "b", "c"), flags) if include)
            base = problem(rules, initial=seeds)
            macro = rule("ac", ("a",), "c", 2)
            extended = replace(base, rules=(*base.rules, macro))
            self.assertEqual(calculus.closure(base), calculus.closure(extended))
        # This finite check does not itself admit a macro in the real project.

    def test_schema_rejects_unsupported_costs_references_and_certificates(self):
        for bad in (-1, True, 0.5):
            with self.subTest(cost=bad), self.assertRaises(ValueError):
                rule("bad", ("seed",), "target", bad)
        model = shared_capability_problem()
        with self.assertRaisesRegex(ValueError, "unknown initial"):
            replace(model, initial_facts=("absent",))
        with self.assertRaisesRegex(ValueError, "duplicate rules"):
            replace(model, rules=(*model.rules, model.rules[0]))
        with self.assertRaisesRegex(ValueError, "unknown fact"):
            replace(model, rules=(rule("bad", ("absent",), "target", 0),))
        with self.assertRaisesRegex(ValueError, "unknown source"):
            replace(model, rules=(replace(model.rules[0], source_ids=("missing",)),))
        with self.assertRaises(ValueError):
            calculus.Source("source", "not a digest")
        with self.assertRaises(ValueError):
            replace(model.rules[0], admission=[])
        with self.assertRaises(ValueError):
            calculus.minimum_plan(model, "target", True)
        with self.assertRaises(ValueError):
            calculus.minimal_supports(model, "target", ("a", "a"))
        with self.assertRaises(ValueError):
            calculus.minimal_supports(model, "target", ("unknown",))
        plan = calculus.plan_to_dict(calculus.minimum_plan(model, "target").plan)
        with self.assertRaisesRegex(ValueError, "plan fields"):
            calculus.plan_from_dict({**plan, "proved": True})
        with self.assertRaises(ValueError):
            calculus.plan_from_dict({**plan, "total_cost": True})
        with self.assertRaises(ValueError):
            calculus.plan_from_dict({**plan, "initial_facts": "seed"})


def main():
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ResearchCalculusTests)
    result = unittest.TextTestRunner(verbosity=1).run(suite)
    if not result.wasSuccessful():
        return 1
    model = shared_capability_problem()
    plan = calculus.minimum_plan(model, "target").plan
    support_model = missing_assumptions_problem()
    supports = calculus.minimal_supports(support_model, "target", ("u", "v", "w"))
    capped = calculus.minimal_supports(support_model, "target", ("u", "v", "w"), 4)
    print(json.dumps({"status": "PASS", "scope": calculus.SCOPE,
                      "tests": result.testsRun,
                      "exhaustive_cost_cases": ResearchCalculusTests.exhaustive_cost_cases,
                      "exhaustive_support_cases": ResearchCalculusTests.exhaustive_support_cases,
                      "shared_capability": {"independent_prerequisite_sum": 8,
                                            "minimum_accumulated_fact_cost": plan.total_cost,
                                            "replayed_plan": calculus.plan_to_dict(plan)},
                      "minimal_missing_assumptions": {
                          "scope": "hypothetical supports; no assumptions admitted to the project",
                          "problem_sha256": supports.problem_sha256,
                          "optional_facts": supports.optional_facts,
                          "status": supports.status, "supports": supports.supports,
                          "checked_subsets": supports.checked_subsets,
                          "cap_four": {"status": capped.status, "supports": capped.supports,
                                       "checked_subsets": capped.checked_subsets}},
                      "optimality_scope": "constructor compared with independent finite exhaustive oracle; "
                                          "replay checks feasibility and additive cost only"},
                     indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
