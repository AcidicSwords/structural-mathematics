"""Replay the real CO.03 family and exercise its rejection boundary in the kernel."""
import hashlib
from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import compile_research_corpus as corpus
from verify_observation import transition


class CorpusChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.request = corpus.read_wire(corpus.FIXTURE / "mod8.request")
        cls.rule = corpus.read_wire(corpus.FIXTURE / "mod8.rule")
        corpus.build_replay()

    def test_replayed_proofs(self):
        result = corpus.kernel_replay(self.request, self.rule)
        self.assertEqual(set(result), {"observation", "characterization"})
        self.assertTrue(all(set(ax) <= corpus.PERMITTED_AXIOMS for ax in result.values()))

    def test_source_matches_original_observation_system(self):
        _, first, second, observer, _, _ = self.request.split("|")
        self.assertEqual(observer, "1000")
        matrices = [list(map(int, block)) for block in (first, second)]
        for x in product(range(8), repeat=4):
            for a, matrix in enumerate(matrices):
                actual = tuple(sum(row * col for row, col in zip(matrix[i:i+4], x)) % 8
                               for i in range(0, 16, 4))
                self.assertEqual(actual, transition(x, a, 8))
        zero, odd, even = (0, 0, 0, 0), (0, 1, 0, 0), (0, 2, 0, 0)
        self.assertEqual(zero[0], odd[0])
        self.assertEqual((transition(zero, 0, 8)[0], transition(odd, 0, 8)[0]), (0, 4))
        self.assertEqual((even[0], 4 * even[1] % 8), (0, 0))
        self.assertNotEqual(zero[1], even[1])
        x = (1, 0, 0, 0)
        self.assertEqual(transition(transition(x, 0, 8), 1, 8)[0], 1)
        self.assertEqual(transition(transition(x, 1, 8), 0, 8)[0], 5)

    def test_outer_binding(self):
        package = corpus.envelope(self.request, self.rule)
        self.assertEqual(corpus.check_envelope(self.request, package), self.rule)
        for key in ("rule_sha256", "request_sha256", "format"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                corpus.check_envelope(self.request, {**package, key: "stale"})
        with self.assertRaises(ValueError):
            corpus.check_envelope(self.request, {**package, "admitted": True})
        altered = {**package["interface"], "type_sha256": hashlib.sha256(b"False").hexdigest()}
        with self.assertRaises(ValueError):
            corpus.check_envelope(self.request, {**package, "interface": altered})
        with self.assertRaises(ValueError):
            corpus.unique_fields([("rule", "a"), ("rule", "b")])

    def test_kernel_checks_mutations_and_reacquisition(self):
        request, rule = self.request, self.rule
        _, _, witness, premises, palette, conclusion = rule.split(";")
        # Reacquire the same observation on a genuinely different hidden transition.
        changed = request.replace("1400010000010010", "1400010000020010")
        bad_pair = request.replace("|0227", "|0127")
        def rule_for(req=request, chart=witness, inputs=premises, rules=palette, goal=conclusion):
            return ";".join(("RC.05/1", req, chart, inputs, rules, goal))
        identity = "1000010000100001"
        idle = "|".join(("CO.03/Z8", identity, identity, "1000", "0000", "0227"))
        false_digest = hashlib.sha256(b"False").hexdigest()
        cases = {
            "staleSource": (changed, rule),
            "borrowedWitness": (request, rule_for(chart=witness.replace("1011|1401", "1401|1011"))),
            "wrongInterpretation": (request, rule_for(chart=witness.replace("10000400", "10000100"))),
            "missingPullback": (request, rule_for(inputs=premises.replace("pullback@w,", ""))),
            "omittedGeneration": (request, rule_for(inputs=premises.replace(",generated@w", ""))),
            "independentWitness": (request, rule_for(inputs=premises.replace("pullback@w", "pullback@other"))),
            "ungeneratedChart": (idle, rule_for(idle, "1001|1001|10000400|10")),
            "falseCoordinatePremise": (bad_pair, rule_for(bad_pair)),
            "strongerConsumer": (request, rule_for(goal="second-coordinate@w")),
            "forgedNullaryFalse": (request, rule_for(inputs="", rules="admitted@" + false_digest,
                                                      goal="False@" + false_digest)),
            "unknownLetter": (request, rule_for(chart="8" + witness[1:])),
            "trailingField": (request, rule + ";admitted"),
        }
        lines = [f"import {corpus.REPLAY_MODULE}", f"open {corpus.REPLAY_MODULE}",
                 "set_option maxRecDepth 16384", "set_option maxHeartbeats 2000000"]
        lines.append(f"example : retainedRequestBytes = {corpus.lean_literal(request)} ∧ "
                     f"retainedBundleBytes = {corpus.lean_literal(rule)} := by decide")
        for label, (source, candidate) in cases.items():
            # Recompute all external provenance from the modified bytes before the kernel check.
            package = corpus.envelope(source, candidate)
            self.assertEqual(corpus.check_envelope(source, package), candidate)
            lines.append(f"theorem {label} : ¬ Accepted {corpus.lean_literal(source)} "
                         f"{corpus.lean_literal(candidate)} := by decide")
        lines.append(f"example : Accepted {corpus.lean_literal(changed)} "
                     f"{corpus.lean_literal(rule_for(changed))} := by decide")
        result = corpus.run_lean("\n".join(lines) + "\n")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            corpus.kernel_replay(request, cases["forgedNullaryFalse"][1])


if __name__ == "__main__":
    unittest.main(verbosity=2)
