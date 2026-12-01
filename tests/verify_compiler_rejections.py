"""Replay genuine constructor output and material corruptions of each proof component."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.observation_compiler import compile_source
from tools import replay_compiler


def modified(value, path, new):
    result = deepcopy(value)
    obj = result
    for key in path[:-1]:
        obj = obj[key]
    obj[path[-1]] = new
    return result


def variants():
    fixtures = ROOT / "examples" / "compiler"
    source = json.loads((fixtures / "two_mode.json").read_bytes())
    rect = json.loads((fixtures / "shared_probe.json").read_bytes())
    cert = compile_source(source)
    alphabet = compile_source(rect)
    cases = []

    def add(name, s, c, query=None, verdict=False):
        cases.append((name, s, c, query, verdict))

    q = {"state": [1, 0, 0, 0], "word": [1, 0], "output": [5]}
    add("two_mode", source, cert, verdict=True)
    add("chronological_noncommuting_query", source, cert, q, True)
    coded = dict(q, initial_code=[1, 0], final_code=[5, 1])
    add("initial_and_final_smith_codes", source, cert, coded, True)
    for label, code in (
        ("wrong_initial_digit", dict(coded, initial_code=[1, 1])),
        ("wrong_final_digit", dict(coded, final_code=[5, 0])),
        ("out_of_bounds_digit", dict(coded, final_code=[5, 3])),
        ("short_smith_code", dict(coded, final_code=[5])),
        ("only_initial_code", dict(q, initial_code=[1, 0])),
        ("only_final_code", dict(q, final_code=[5, 1])),
    ):
        add(label, source, cert, code)
    add("shared_affine_probe_fraction_query", rect, alphabet,
        {"state": [0, "1/3"], "word": [0], "output": [2]}, True)
    tall = dict(rect, uncertainty={"rows": 3, "cols": 2, "probes": 1, "choice": "independent",
                                   "nominal": [[0, "1/3"], [1, 0], [0, 0]]})
    add("transposed_rectangular_alphabet", tall, compile_source(tall), verdict=True)
    odd = dict(source, prime=3, precision=2, dimension=1, outputs=1, actions=[[["-1/2"]]], output=[["2/5"]])
    add("odd_prime_signed_rational", odd, compile_source(odd),
        {"state": ["1/2"], "word": [0], "output": [8], "initial_code": [2], "final_code": [8]}, True)
    for name, path, new in (
        ("rank_too_large", ["rank"], 5),
        ("wrong_rank", ["rank"], 1),
        ("missing_tag", ["tags"], cert["tags"][:1]),
        ("exchanged_word", ["tags", 1, "word"], [1]),
        ("invalid_word_index", ["tags", 1, "word"], [2]),
        ("invalid_output_index", ["tags", 0, "output"], 1),
        ("basis_wrong_over_rationals_but_equal_mod_8", ["basis", 0, 0], 9),
        ("basis_short_row", ["basis", 0], [1]),
        ("forbidden_basis_denominator", ["basis", 0, 0], "1/2"),
        ("reduced_action", ["reduced_actions", 0, 0, 0], 19),
        ("missing_action", ["reduced_actions"], cert["reduced_actions"][:1]),
        ("reduced_output", ["reduced_output", 0, 0], 0),
        ("smith_left", ["smith", "left", 0, 0], 2),
        ("smith_left_inverse", ["smith", "left_inverse", 0, 0], 3),
        ("smith_right", ["smith", "right", 0, 0], 0),
        ("smith_right_inverse", ["smith", "right_inverse", 0, 0], 2),
        ("smith_diagonal", ["smith", "exponents", 1], 1),
        ("smith_unsorted", ["smith", "exponents"], [2, 0]),
        ("unexpected_alphabet", ["alphabet"], alphabet["alphabet"]),
        ("altered_certificate_source", ["source", "output", 1, 0], 4),
    ):
        add(name, source, modified(cert, path, new))
    for name, path, new in (
        ("stale_precision", ["precision"], 4), ("changed_action", ["actions", 0, 1, 0], 5),
        ("changed_observation", ["output", 1, 0], 1),
    ):
        add(name, modified(source, path, new), cert)
    opaque = dict(cert, success=True)
    add("unknown_self_attestation", source, opaque)
    composite = modified(source, ["prime"], 4)
    add("consistently_rebound_composite", composite, dict(cert, source=composite))
    impossible = modified(source, ["actions", 0, 0, 0], "1/2")
    add("consistently_rebound_nonintegral", impossible, dict(cert, source=impossible))
    neutral = dict(source, actions=[[[int(i == j) for j in range(4)] for i in range(4)]] * 2)
    current = dict(compile_source(neutral), source=source)
    if current["rank"] != 1:
        raise AssertionError("The current-output counterexample requires a one-coordinate candidate")
    add("current_output_only", source, current)

    for name, path, new in (
        ("wrong_answer", ["output"], [1]), ("same_answer_reversed_word", ["word"], [0, 1]),
        ("word_out_of_range", ["word"], [2]), ("wrong_state_length", ["state"], [1, 0, 0]),
        ("denominator_at_prime", ["state", 1], "1/2"), ("nonreduced_state", ["state", 1], "2/6"),
        ("noncanonical_residue", ["output"], [13]), ("wrong_output_length", ["output"], []),
    ):
        add(name, source, cert, modified(q, path, new))

    for name, path, new in (
        ("missing_alphabet", ["alphabet"], None),
        ("missing_generator", ["alphabet", "generators"], alphabet["alphabet"]["generators"][:2]),
        ("zero_generator", ["alphabet", "generators", 0], [[0] * 3 for _ in range(2)]),
        ("flipped_generator_entry", ["alphabet", "generators", 0, 0, 0], 0),
        ("generator_not_integral", ["alphabet", "generators", 0, 0, 0], "1/2"),
        ("exchanged_generators", ["alphabet", "generators"], alphabet["alphabet"]["generators"][::-1]),
        ("reducible_polynomial", ["alphabet", "polynomial"], [1, 0, 0, 1]),
        ("different_irreducible_polynomial_same_generators", ["alphabet", "polynomial"], [1, 0, 1, 1]),
        ("noncanonical_residue_polynomial", ["alphabet", "polynomial", 0], 3),
    ):
        add(name, rect, modified(alphabet, path, new))
    for name, path, val in (
        ("tied_occurrences", ["uncertainty", "choice"], "tied"),
        ("zero_probes", ["uncertainty", "probes"], 0),
        ("too_many_shared_rows", ["uncertainty", "probes"], 3),
        ("nonintegral_nominal", ["uncertainty", "nominal", 0, 0], "1/2"),
        ("nominal_bad_shape", ["uncertainty", "nominal", 0], [1, 0]),
    ):
        changed = modified(rect, path, val)
        add(name, changed, dict(alphabet, source=changed))
    add("partial_normalized_chart", rect, dict(alphabet, direction_chart={"vectors": [[1, 0]]}))
    add("duplicate_json_key", source, json.dumps(cert)[:-1] + ', "rank": 2}')
    add("invalid_utf8", source, bytes([255, 123, 125]))
    add("float_even_if_integral", source, dict(cert, rank=2.0))
    add("quoted_integer", source, modified(cert, ["basis", 0, 0], "1"))
    add("leading_zero_in_fraction", source, modified(cert, ["basis", 0, 0], "01/3"))

    empty = dict(source, dimension=0, outputs=0, output=[], actions=[])
    ec = compile_source(empty)
    add("empty_carrier_singleton", empty, ec, {"state": [], "word": [], "output": []}, True)
    add("empty_compact_codes", empty, ec,
        {"state": [], "word": [], "output": [], "initial_code": [], "final_code": []}, True)
    add("word_over_empty_alphabet", empty, ec, {"state": [], "word": [0], "output": []})
    empty_state = dict(empty, outputs=2, actions=[[]])
    add("zero_dimension_nonempty_observation", empty_state, compile_source(empty_state),
        {"state": [], "word": [0, 0], "output": [0, 0], "initial_code": [], "final_code": []}, True)
    no_output = dict(source, outputs=0, output=[[] for _ in range(4)])
    add("zero_observations", no_output, compile_source(no_output),
        {"state": [1, 2, 3, 4], "word": [1, 0], "output": []}, True)
    precision0 = dict(source, precision=0)
    pc = compile_source(precision0)
    add("zero_precision", precision0, pc, {"state": [2, 4, 0, 0], "word": [0], "output": [0]}, True)
    add("zero_precision_collapsed_digits", precision0, pc,
        {"state": [2, 4, 0, 0], "word": [0], "output": [0], "initial_code": [0, 0], "final_code": [0, 0]}, True)
    add("zero_precision_still_requires_exact_rational_chart", precision0,
        modified(pc, ["smith", "left_inverse", 0, 0], 2))
    add("zero_precision_only_zero_is_canonical", precision0, pc,
        {"state": [2, 4, 0, 0], "word": [0], "output": [1]})
    return cases


class CompilerReplay(unittest.TestCase):
    def test_actual_files(self):
        replay_compiler.build()
        data = variants()
        with TemporaryDirectory(prefix="verify-compiler-mutations-") as tmp:
            root = Path(tmp)
            jobs = []
            for name, s, c, query, expected in data:
                paths = []
                for role, obj in (("s", s), ("c", c), ("q", query)):
                    if obj is None:
                        paths.append(None)
                        continue
                    path = root / f"{name}-{role}.json"
                    if isinstance(obj, bytes):
                        path.write_bytes(obj)
                    else:
                        path.write_text(obj if isinstance(obj, str) else json.dumps(obj), encoding="utf-8")
                    paths.append(path)
                jobs.append((*paths, expected))
            for start in range(0, len(jobs), 10):
                batch = jobs[start:start + 10]
                with self.subTest(names=[row[0] for row in data[start:start + 10]]):
                    reports = replay_compiler.replay_batch(batch)
                    for (s,c,q,expected), report in zip(batch, reports, strict=True):
                        self.assertEqual(report["status"], "verified" if expected else "rejection_verified")
                        for role, path in (("source", s), ("certificate", c), ("query", q)):
                            if path is not None:
                                self.assertEqual(report[role + "_sha256"], hashlib.sha256(path.read_bytes()).hexdigest())
            names = [row[0] for row in data]
            for name in ("current_output_only", "duplicate_json_key"):
                if name in names:
                    s, c, q, _ = jobs[names.index(name)]
                    with self.subTest(public_refusal=name), self.assertRaises(replay_compiler.Refused):
                        replay_compiler.replay_batch([(s, c, q, True)])
            with self.assertRaises(replay_compiler.Unresolved):
                replay_compiler.replay_batch([jobs[0]], timeout=0.001)
            positives = sum(expected for _, _, _, expected in jobs)
            print(f"Replayed {positives} accepted submissions and {len(jobs) - positives} rejected submissions.")


if __name__ == "__main__":
    unittest.main(verbosity=2)
