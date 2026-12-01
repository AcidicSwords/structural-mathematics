"""End-to-end tests of construction, independent kernel replay and reduced execution."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.observation_compiler import compile_source, Refused
from tools.run_verified_compiler import ReducedArithmetic, run


def fixture(name):
    return (ROOT / "examples/compiler" / (name + ".json")).read_bytes()


def raw(data):
    return json.dumps(data, separators=(",", ":")).encode("utf-8")


class IntegrationTests(unittest.TestCase):
    def test_replay_and_verified_reduced_output(self):
        result, certificate = run(fixture("two_mode"), state=[1, 0, 0, 0], word=[1, 0])
        self.assertEqual(result["status"], "verified")
        self.assertEqual(result["output"], [5])
        self.assertEqual(result["attained_states"], 16)
        self.assertEqual(result["mode_sizes"], [8, 2])
        self.assertEqual(result["uncertainty_generators"], 0)
        model = ReducedArithmetic(certificate)
        self.assertEqual(model.execute([1, 0, 0, 0], [0, 1])["output"], [1])
        self.assertEqual(model.execute(model.state_from_code([0, 1]), [0])["output"], [4])
        with self.assertRaises(Refused):
            model.state_from_code([0, 2])
        with self.assertRaises(Refused):
            model.execute([0, 0, 0, 0], [2])
        changed = json.loads(fixture("two_mode"))
        changed["precision"] = 4
        with self.assertRaises(Refused):
            run(raw(changed), raw(certificate), word=[])
        self.assertEqual(compile_source(changed)["smith"]["exponents"], [0, 2])

    def test_submitted_compact_code_is_bound_to_the_full_source(self):
        source = fixture("two_mode")
        cert = raw(compile_source(json.loads(source)))
        report, _ = run(source, cert, code=[0, 1], word=[0])
        self.assertEqual((report["initial_code"], report["output"]), ([0, 1], [4]))
        with patch.object(ReducedArithmetic, "state_from_code", return_value=[1, 0, 0, 0]):
            with self.assertRaises(Refused):
                run(source, cert, code=[0, 1], word=[0])

    def test_shared_probe_and_exact_rational_query(self):
        result, cert = run(fixture("shared_probe"), state=["1/3", 3], word=[0, 0])
        self.assertEqual(result["output"], [7])
        self.assertEqual(len(cert["alphabet"]["generators"]), 3)
        self.assertEqual(result["uncertainty_generators"], 3)
        self.assertEqual(result["uncertainty"]["choice"], "independent")
        changed = deepcopy(cert["source"])
        changed["uncertainty"]["choice"] = "tied"
        with self.assertRaises(Refused):
            compile_source(changed)

    def test_current_only_candidate_and_precision_zero(self):
        source = json.loads(fixture("two_mode"))
        bad = compile_source(source)
        bad.update(rank=1, basis=[[1], [0], [0], [0]], tags=[{"word": [], "output": 0}],
                   reduced_actions=[[[1]], [[1]]], reduced_output=[[1]])
        bad["smith"].update(exponents=[0], right=[[1]], right_inverse=[[1]])
        with self.assertRaises(Refused):
            run(raw(source), raw(bad), state=[0, 1, 0, 0], word=[0])
        source["precision"] = 0
        result, _ = run(raw(source), code=[0, 0], word=[0])
        self.assertEqual((result["attained_states"], result["final_code"], result["output"]), (1, [0, 0], [0]))


if __name__ == "__main__":
    unittest.main(verbosity=2)
