"""Kernel replay, independently counted search work and negative CO.03 macros."""
from dataclasses import replace
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys
from time import perf_counter
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src import research_calculus as calculus
from src import research_macro as macro
from tools import compile_research_corpus as corpus


def source_fixture():
    return tuple(corpus.read_wire(corpus.FIXTURE / name) for name in ("mod8.request", "mod8.rule"))


def projection():
    """Finite reference mirror for hypothetical support queries in this fixture."""
    source, capability = source_fixture()
    digest = hashlib.sha256((source + "~" + capability).encode("ascii")).hexdigest()
    ref = ("mod8",)
    contracts = ("CO.03",)
    facts = tuple(calculus.Fact(name, "conditional", digest, ref, contracts) for name in macro.FACTS)
    def rule(index, r):
        return calculus.Rule(str(index), tuple(macro.FACTS[p] for p in sorted(r.premises)),
                             macro.FACTS[r.conclusion], 1, ref, contracts, "admitted")
    return calculus.Problem((calculus.Source("mod8", digest),), facts,
                            tuple(rule(i, r) for i, r in enumerate(macro.PRIMITIVES)), ())


def workload():
    """Independent fixed-point reference; a unit is one rule-premise subset check."""
    rule_checks = hits = 0
    premises = sorted(macro.OBSERVATION.premises)
    for n in range(len(premises) + 1):
        for subset in combinations(premises, n):
            known = set(subset)
            while True:
                before = len(known)
                for rule in macro.PRIMITIVES:
                    rule_checks += 1
                    if rule.premises <= known:
                        known.add(rule.conclusion)
                if len(known) == before:
                    break
            direct = macro.OBSERVATION.conclusion in known
            cached = macro.OBSERVATION.premises <= set(subset)
            if direct != cached:
                raise AssertionError((subset, direct, cached))
            hits += direct
    return {"queries": 2 ** len(premises), "proved_queries": hits,
            "reference_subset_checks": rule_checks, "retained_subset_checks": 2 ** len(premises)}


def measure():
    source, capability = source_fixture()
    start = perf_counter()
    candidate = macro.construct(macro.PRIMITIVES, macro.OBSERVATION, max_steps=2, max_states=8)
    wire = macro.encode(source, capability, macro.OBSERVATION, candidate.trace)
    construction = perf_counter() - start
    start = perf_counter()
    macro.kernel_replay(source, capability, wire)
    checked = perf_counter() - start
    enriched = macro.construct((*macro.PRIMITIVES, macro.OBSERVATION), macro.OBSERVATION,
                              max_steps=2, max_states=8)
    return {"request_sha256": hashlib.sha256(source.encode("ascii")).hexdigest(),
            "macro_sha256": hashlib.sha256(wire.encode("ascii")).hexdigest(),
            "serialized_macro_bytes": len(wire), "constructor": vars(candidate),
            "source_and_macro_checker": {"replayed_old_rules": len(candidate.trace),
                                         "old_rule_premise_memberships": sum(
                                             len(macro.PRIMITIVES[i].premises) for i in candidate.trace)},
            "construction_seconds_one_sample": construction,
            "pinned_lean_replay_seconds_one_warm_build": checked,
            "repeated_conditional_queries": workload(),
            "search_with_retained_macro": vars(enriched)}


class MacroTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        macro.build_replay()

    def test_reconstruct_the_exact_retained_certificate(self):
        found = macro.construct(macro.PRIMITIVES, macro.OBSERVATION, max_steps=2, max_states=8)
        self.assertEqual((found.status, found.trace, found.expanded, found.rule_checks),
                         ("candidate", (0, 1), 2, 4))
        self.assertIn("rule 1 missing 4", found.failed)
        self.assertEqual((ROOT / "evidence/research_macro.co03").read_bytes(),
                         macro.encode(*source_fixture(), macro.OBSERVATION, found.trace).encode("ascii"))

    def test_depth_state_and_missing_premises(self):
        for depth, states in ((1, 16), (2, 1), (0, 0)):
            found = macro.construct(macro.PRIMITIVES, macro.OBSERVATION,
                                    max_steps=depth, max_states=states)
            self.assertEqual((found.status, found.trace), ("unresolved", None))
        missing = macro.Clause(frozenset({0, 1, 2}), 5)
        ambient = replace(projection(), initial_facts=("generated",))
        self.assertIn("future", calculus.closure(ambient, macro.FACTS[:3]))
        found = macro.construct(macro.PRIMITIVES, missing, max_steps=8, max_states=16)
        self.assertEqual(found.status, "no_candidate_in_grammar")
        self.assertIn("rule 1 missing 3", found.failed)
        cycle = (macro.Clause(frozenset({0}), 1), macro.Clause(frozenset({1}), 0))
        self.assertIsNone(macro.construct(cycle, macro.Clause(frozenset(), 1),
                                          max_steps=8, max_states=16).trace)

    def test_residual_and_independent_rule_recomputation(self):
        old = projection()
        optional = macro.FACTS[:4]
        boundary = calculus.minimal_supports(old, "future", optional)
        self.assertEqual(macro.conditional_boundary(old, boundary, optional[1:]),
                         ("complete", (("coordinates",),)))
        self.assertEqual(macro.conditional_boundary(old, boundary, optional),
                         ("complete", ((),)))
        new = replace(old, rules=(*old.rules, replace(old.rules[0], id="2",
                      premises=("generated",), conclusion="future")))
        self.assertEqual(macro.conditional_boundary(new, boundary, ()),
                         ("complete", (("generated",),)))
        self.assertEqual(macro.conditional_boundary(new, boundary, (), max_subsets=0),
                         ("unresolved", ()))
        with self.assertRaises(ValueError):
            macro.conditional_boundary(old, boundary, ("future",))

    def test_semantic_conservativity_does_not_preserve_discounted_cost(self):
        base = replace(projection(), initial_facts=macro.FACTS[:4])
        extra = replace(base.rules[0], id="2", premises=macro.FACTS[:4],
                        conclusion="future", cost=0)
        discounted = replace(base, rules=(*base.rules, extra))
        self.assertEqual(calculus.minimum_plan(base, "future").plan.total_cost, 2)
        self.assertEqual(calculus.minimum_plan(discounted, "future").plan.total_cost, 0)

    def test_measured_work_and_search_loss(self):
        self.assertEqual(workload(), {"queries": 16, "proved_queries": 1,
                                      "reference_subset_checks": 36, "retained_subset_checks": 16})
        expanded = macro.construct((*macro.PRIMITIVES, macro.OBSERVATION), macro.OBSERVATION,
                                   max_steps=2, max_states=8)
        self.assertEqual((expanded.trace, expanded.expanded, expanded.rule_checks), ((2,), 2, 6))

    def test_literal_wire_replay_and_rejections_in_kernel(self):
        source, capability = source_fixture()
        cert = corpus.read_wire(ROOT / "evidence/research_macro.co03")
        script = macro.kernel_script(source, capability, cert)
        # Each expression tests actual bytes. For the dropped prerequisite, the
        # independent requested rule loses it too, so only trace replay can reject it.
        omitted = macro.Clause(frozenset({0, 1, 2}), 5)
        dropped = macro.encode(source, capability, omitted, (0, 1))
        bad = [
            ("source", source[:-1] + "6", capability, cert, "observationMacro"),
            ("capability", source, capability + "x", cert, "observationMacro"),
            ("omitted", source, capability, dropped,
             "⟨{.coordinates, .protected, .pullback}, .future⟩"),
            ("self", source, capability, macro.encode(source, capability, macro.OBSERVATION, (2,)),
             "observationMacro"),
            ("circular", source, capability, macro.encode(source, capability, macro.OBSERVATION, (1,0)),
             "observationMacro"),
            ("repeated", source, capability, macro.encode(source, capability, macro.OBSERVATION, (0,0,1)),
             "observationMacro"),
            ("noncanonical", source, capability, cert[:-3] + "00,1", "observationMacro"),
            ("duplicate_inputs", source, capability, cert.replace("~0,1,2,3~", "~0,0,1,2,3~"),
             "observationMacro"),
            ("target", source, capability, cert.replace("~5~", "~4~"), "observationMacro"),
        ]
        for name, expected, cap, text, rule in bad:
            strings = " ".join(corpus.lean_literal(v) for v in (expected, cap, text))
            script += (f"example : check observationRules observationFacts {strings} "
                       f"({rule}) = false := by decide -- {name}\n")
        # Even freshly regenerated trace bytes cannot confer truth on a bad state pair.
        false_source = source[:-4] + "0100"
        false_rule = capability.replace(source, false_source)
        fresh = macro.encode(false_source, false_rule, macro.OBSERVATION, (0, 1))
        args = " ".join(corpus.lean_literal(v) for v in (false_source, false_rule, fresh))
        script += f"example : check observationRules observationFacts {args} observationMacro = true := by decide\n"
        script += (f"example : ¬ CorpusReplay.Accepted {corpus.lean_literal(false_source)} "
                   f"{corpus.lean_literal(false_rule)} := by decide\n")
        result = corpus.run_lean(script)
        report = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, report)
        self.assertIn("'MacroSubmission.observed' depends on axioms:", report)
        self.assertNotIn("sorryAx", report)


if __name__ == "__main__":
    if sys.argv[1:] == ["--measure"]:
        macro.build_replay()
        print(json.dumps(measure(), indent=2))
    else:
        unittest.main()
