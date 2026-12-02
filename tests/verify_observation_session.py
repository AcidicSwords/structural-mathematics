"""Exercise retained-session binding and optionally replay actual table proofs.

The default unit tests mock only the external proof process, to test session
control flow without confusing these checks with kernel evidence.  --kernel
additionally runs the real pinned Lean checker and deliberate table corruptions.
"""

import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.observation_compiler import Refused, compile_source
from src.observation_runtime import TabulatedArithmetic
from src.verified_observation_runtime import open_model, validate_queries
from tools.compile_observation import save_json
from tools.run_verified_compiler import ReducedArithmetic


def wire(value):
    return (json.dumps(value, indent=2) + "\n").encode()


def fixture(name="two_mode"):
    return (ROOT / "examples/compiler" / f"{name}.json").read_bytes()


def fake_verify(source_path, certificate_path, query_path=None):
    """A process-boundary stub, never used in the real-kernel checks below."""
    return {"status": "verified", "axioms": [],
            "source_sha256": hashlib.sha256(source_path.read_bytes()).hexdigest(),
            "certificate_sha256": hashlib.sha256(certificate_path.read_bytes()).hexdigest()}


class SessionTests(unittest.TestCase):
    def test_one_model_replay_for_many_batches(self):
        raw = fixture()
        queries = json.loads((ROOT / "examples/compiler/two_mode_batch.json").read_text())
        with patch("src.verified_observation_runtime.verify", side_effect=fake_verify) as replay:
            model = open_model(raw, backend="smith")
            first = model.execute_many(queries)
            second = model.execute_many(queries)
        self.assertEqual(replay.call_count, 1)
        self.assertEqual(first["results"], second["results"])
        self.assertEqual(first["status"], "evaluated")
        self.assertIsNone(first["query_proofs"])
        self.assertEqual([r["output"] for r in first["results"][:2]], [[5], [1]])
        legacy = ReducedArithmetic(json.loads(model.certificate_bytes))
        for query, result in zip(queries, first["results"]):
            state = query.get("state", legacy.state_from_code(query.get("code", [0, 0])))
            self.assertEqual(result, legacy.execute(state, query["word"]))

    def test_byte_snapshot_and_report_isolation(self):
        raw = bytearray(fixture())
        with patch("src.verified_observation_runtime.verify", side_effect=fake_verify):
            model = open_model(raw, backend="smith")
        original = bytes(raw)
        raw[0] = ord("[")
        model.require_source(original)
        with self.assertRaises(Refused):
            model.require_source(raw)
        report = model.report
        report["source_sha256"] = "wrong"
        report["runtime"]["backend"] = "wrong"
        self.assertEqual(model.report["runtime"]["backend"], "smith")
        self.assertEqual(model.report["source_sha256"], hashlib.sha256(original).hexdigest())

    def test_source_edit_refused_before_replay_or_construction(self):
        original = json.loads(fixture())
        cert = compile_source(original)
        changed = deepcopy(original)
        changed["output"][0][0] += 1
        with patch("src.verified_observation_runtime.verify") as replay, patch(
            "src.verified_observation_runtime.build_runtime"
        ) as build:
            with self.assertRaises(Refused):
                open_model(wire(changed), wire(cert), backend="smith")
        replay.assert_not_called()
        build.assert_not_called()

    def test_supplied_certificate_rejected_before_it_controls_runtime(self):
        raw = fixture()
        cert = compile_source(json.loads(raw))
        cert["basis"][0][0] += 1
        with patch("src.verified_observation_runtime.verify", side_effect=Refused("kernel refusal")), patch(
            "src.verified_observation_runtime.build_runtime"
        ) as build:
            with self.assertRaisesRegex(Refused, "kernel refusal"):
                open_model(raw, wire(cert), backend="smith")
        build.assert_not_called()

    def test_wrong_replay_binding_is_not_admitted(self):
        def wrong(*args):
            result = fake_verify(*args)
            result["source_sha256"] = "different"
            return result
        with patch("src.verified_observation_runtime.verify", side_effect=wrong):
            with self.assertRaisesRegex(RuntimeError, "actual source"):
                open_model(fixture(), backend="smith")

    def test_batch_grammar_and_later_mutation(self):
        for bad in ({}, [None], [{"state": [], "code": [], "word": []}],
                    [{"state": [], "word": ""}], [{"state": None, "word": []}]):
            with self.assertRaises(Refused):
                validate_queries(bad)
        with patch("src.verified_observation_runtime.verify", side_effect=fake_verify):
            model = open_model(fixture(), backend="smith")
        queries = [{"state": [1, 0, 0, 0], "word": [1, 0]}]
        report = model.execute_many(queries)
        queries[0]["word"][:] = [0, 1]
        report["results"][0]["output"][0] = 99
        self.assertEqual(model.execute_many(queries)["results"][0]["output"], [1])

    def test_ground_replay_binds_original_compact_input_and_snapshots(self):
        with patch("src.verified_observation_runtime.verify", side_effect=fake_verify):
            model = open_model(fixture(), backend="smith")
        query = {"code": [1, 1], "word": [0, 1]}
        def replay(jobs):
            reports = []
            for source, certificate, path, expected in jobs:
                payload = json.loads(path.read_bytes())
                self.assertEqual(payload["initial_code"], query["code"])
                self.assertEqual(payload["word"], query["word"])
                self.assertTrue(expected)
                reports.append({**fake_verify(source, certificate),
                                "query_sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
            return reports
        with patch("tools.replay_compiler.replay_batch", side_effect=replay):
            result = model.execute_many([query], replay_queries=True)
        self.assertEqual(result["status"], "ground_queries_verified")
        with patch("tools.replay_compiler.replay_batch", return_value=[{"status": "verified"}]):
            with self.assertRaisesRegex(RuntimeError, "query snapshots"):
                model.execute_many([query], replay_queries=True)


def kernel_checks():
    """Actual source/table replay, ground answers, and adversarial table checks."""
    from tools.replay_observation_table import replay_table

    checked = []
    for name in ("two_mode", "shared_probe"):
        model = open_model(fixture(name))
        if name == "two_mode":
            queries = [{"state": [1, 0, 0, 0], "word": [1, 0]},
                       {"state": [1, 0, 0, 0], "word": [0, 1]}]
        else:
            queries = [{"state": ["1/3", 3], "word": [0, 0]}]
        report = model.execute_many(queries, replay_queries=True)
        if report["status"] != "ground_queries_verified":
            raise AssertionError("Ground queries were not replayed")
        checked.append({"name": name, "model": model.report,
                        "outputs": [row["output"] for row in report["results"]],
                        "ground_replay_ms": report["ground_replay_ms"]})
    with tempfile.TemporaryDirectory(prefix="observation-table-negative-") as tmp:
        folder = Path(tmp)
        sp, cp, tp = (folder / name for name in ("source.json", "certificate.json", "table.json"))
        raw = fixture()
        cert = compile_source(json.loads(raw))
        table = TabulatedArithmetic(cert).export_table()
        sp.write_bytes(raw)
        save_json(cp, cert)
        negatives = {}
        bad = deepcopy(table)
        bad["transitions"][1][0] = (bad["transitions"][1][0] + 1) % len(bad["codes"])
        negatives["transition"] = bad
        bad = deepcopy(table)
        bad["outputs"][1][0] = (bad["outputs"][1][0] + 1) % 8
        negatives["output"] = bad
        bad = deepcopy(table)
        bad["codes"][1] = bad["codes"][0][:]
        negatives["duplicate_code"] = bad
        bad = deepcopy(table)
        bad["transitions"][0][0] = len(bad["codes"])
        negatives["out_of_range"] = bad
        for name, bad in negatives.items():
            save_json(tp, bad)
            try:
                replay_table(sp, cp, tp)
            except Refused:
                continue
            raise AssertionError(f"Corrupted {name} table did not produce a certified refusal")
    return {"models": checked, "corruptions_refused": list(negatives)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SessionTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.wasSuccessful():
        return 1
    report = {"status": "PASS", "session_control_flow_tests": result.testsRun,
              "unit_test_proof_boundary": "External proof process mocked in unit tests", "kernel": None}
    if args.kernel:
        report["kernel"] = kernel_checks()
    if args.output:
        save_json(args.output, report)
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
