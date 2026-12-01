"""Independent arithmetic checks for the exact rational compiler constructor."""
from copy import deepcopy
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from observation_compiler import Budget, Refused, Unresolved, compile_source
from fractions import Fraction


def read_source(name):
    path = ROOT / "examples/compiler" / (name + ".json")
    return json.loads(path.read_bytes())


def residue(x, modulus):
    f = Fraction(x)
    return f.numerator * pow(f.denominator, -1, modulus) % modulus


def multiply(row, M, width, modulus):
    return tuple(sum(x * residue(a[j], modulus) for x, a in zip(row, M)) % modulus
                 for j in range(width))


def finite_outputs(generators, x, p):
    if not generators:
        raise AssertionError("Expected a nonzero alphabet")
    width = len(generators[0][0])
    values = {tuple(0 for _ in range(len(x) * width))}
    for g in generators:
        image = sum((multiply(row, g, width, p) for row in x), ())
        values = {tuple((v + n * z) % p for v, z in zip(old, image))
                  for old in values for n in range(p)}
    return values


class ConstructorChecks(unittest.TestCase):
    def test_all_mod8_states_and_actual_tags(self):
        source = read_source("two_mode")
        cert = compile_source(source)
        self.assertEqual(cert["smith"]["exponents"], [0, 2])
        self.assertEqual(cert["tags"], [{"word": [], "output": 0}, {"word": [0], "output": 0}])
        codes = set()
        for x in product(range(8), repeat=4):
            code = multiply(x, cert["basis"], cert["rank"], 8)
            codes.add(code)
            self.assertEqual(multiply(code, cert["reduced_output"], 1, 8), (x[0],))
            for a, A in enumerate(source["actions"]):
                full = multiply(x, A, 4, 8)
                self.assertEqual(multiply(full, cert["basis"], 2, 8),
                                 multiply(code, cert["reduced_actions"][a], 2, 8))
        self.assertEqual(len(codes), 16)

    def test_fractional_source_and_complete_rectangular_images(self):
        source = read_source("shared_probe")
        for a, b, k in ((2, 3, 1), (3, 2, 1), (2, 3, 2)):
            with self.subTest(rows=a, cols=b, probes=k):
                s = deepcopy(source)
                s["uncertainty"].update(rows=a, cols=b, probes=k, nominal=[[0]*b for _ in range(a)])
                c = compile_source(s)
                self.assertEqual(c["smith"]["exponents"], [0, 1])
                gs = c["alphabet"]["generators"]
                self.assertEqual(len(gs), k * max(a, b))
                units = [[[int(i == x and j == y) for j in range(b)] for i in range(a)]
                         for x in range(a) for y in range(b)]
                for flat in product(range(2), repeat=k * a):
                    probe = [flat[i:i+a] for i in range(0, k*a, a)]
                    self.assertEqual(finite_outputs(gs, probe, 2), finite_outputs(units, probe, 2))

    def test_zero_cases_and_empty_alphabet(self):
        for d, m in ((0, 0), (0, 2), (2, 0), (2, 1)):
            s = dict(version="operator-observation/1", prime=3, precision=0, dimension=d,
                     outputs=m, actions=[], output=[[0]*m for _ in range(d)], uncertainty=None)
            c = compile_source(s)
            self.assertEqual(c["rank"], 0)
            self.assertEqual(c["smith"]["exponents"], [])
            self.assertEqual(c["reduced_actions"], [])
        s.update(output=[[3], [0]], precision=3)
        self.assertEqual(compile_source(s)["smith"]["exponents"], [1])

    def test_canonical_inputs_and_caps(self):
        for bad in (True, 0.5, "2/4", "0/3", "1/2", "-1/-3", "3/1", "01/3"):
            with self.subTest(value=bad), self.assertRaises(Refused):
                s = read_source("two_mode")
                s["output"][0][0] = bad
                compile_source(s)
        for key, bad in (("prime", 9), ("dimension", -1), ("outputs", 3), ("precision", False)):
            with self.subTest(key=key), self.assertRaises(Refused):
                s = read_source("two_mode")
                s[key] = bad
                compile_source(s)
        s = read_source("shared_probe")
        s["uncertainty"]["choice"] = "tied"
        with self.assertRaises(Refused):
            compile_source(s)
        with self.assertRaises(Unresolved):
            compile_source(read_source("two_mode"), Budget(remaining=0))
        with self.assertRaises(Unresolved):
            compile_source(read_source("two_mode"), Budget(max_bits=1))

    def test_integral_lattice_can_grow_at_unchanged_field_rank(self):
        s = dict(version="operator-observation/1", prime=2, precision=4, dimension=2,
                 outputs=2, actions=[[[0, 1], [1, 0]]], output=[[8, 0], [0, 1]], uncertainty=None)
        c = compile_source(s)
        self.assertEqual(c["rank"], 2)
        self.assertEqual(c["smith"]["exponents"], [0, 0])
        self.assertTrue(any(t["word"] for t in c["tags"]))

    def test_single_seed_with_a_row_swap_retains_its_source_tag(self):
        s = dict(version="operator-observation/1", prime=2, precision=3, dimension=2,
                 outputs=1, actions=[[[0, 1], [0, 0]]], output=[[0], [1]],
                 uncertainty=dict(rows=2, cols=2, probes=1, choice="independent",
                                  nominal=[[0, 1], [0, 0]]))
        c = compile_source(s)
        self.assertEqual(c["rank"], 2)
        self.assertEqual(c["smith"]["exponents"], [0, 0])
        expected = {(): [0, 1], (0,): [1, 0]}
        self.assertEqual({tuple(t["word"]) for t in c["tags"]}, set(expected))
        for column, tag in enumerate(c["tags"]):
            self.assertEqual(tag["output"], 0)
            self.assertEqual([row[column] for row in c["basis"]], expected[tuple(tag["word"])])
        self.assertEqual(c["source"]["output"], [[0], [1]])

    def test_length_two_tag_has_chronological_source_order(self):
        a = [[0, 1, 0], [0, 0, 0], [0, 0, 0]]
        b = [[0, 0, 0], [0, 0, 1], [0, 0, 0]]
        s = dict(version="operator-observation/1", prime=3, precision=2, dimension=3,
                 outputs=1, actions=[a, b], output=[[0], [0], [1]], uncertainty=None)
        c = compile_source(s)
        tags = {tuple(t["word"]): j for j, t in enumerate(c["tags"])}
        self.assertEqual(set(tags), {(), (1,), (0, 1)})
        self.assertEqual([row[tags[(0, 1)]] for row in c["basis"]], [1, 0, 0])
        initial = (1, 0, 0)
        for word, expected in (((0, 1), (1,)), ((1, 0), (0,))):
            reduced = multiply(initial, c["basis"], 3, 9)
            for i in word:
                reduced = multiply(reduced, c["reduced_actions"][i], 3, 9)
            self.assertEqual(multiply(reduced, c["reduced_output"], 1, 9), expected)

    def test_acquired_source_is_independent_of_later_edits(self):
        source = read_source("two_mode")
        certificate = compile_source(source)
        source["actions"][0][3][2] = 2
        self.assertEqual(certificate["source"]["actions"][0][3][2], 1)

    def test_cli_preserves_previous_certificate_on_failure(self):
        with TemporaryDirectory() as tmp:
            source, output = Path(tmp) / "source.json", Path(tmp) / "model.json"
            source.write_bytes((ROOT / "examples/compiler/two_mode.json").read_bytes())
            command = [sys.executable, str(ROOT / "tools/compile_observation.py"),
                       "--source", str(source), "--output", str(output)]
            good = subprocess.run(command, capture_output=True, check=True)
            self.assertEqual(json.loads(good.stdout)["status"], "candidate")
            original = output.read_bytes()
            capped = subprocess.run([*command, "--budget", "0"], capture_output=True)
            self.assertEqual((capped.returncode, json.loads(capped.stdout)["status"]), (3, "unresolved"))
            self.assertEqual(output.read_bytes(), original)
            source.write_text('{"prime":2,"prime":3}', encoding="utf-8")
            invalid = subprocess.run(command, capture_output=True)
            self.assertEqual((invalid.returncode, json.loads(invalid.stdout)["status"]), (2, "refused"))
            self.assertEqual(output.read_bytes(), original)

    @unittest.skipUnless(hasattr(sys, "get_int_max_str_digits"), "Runtime has no decimal digit limit")
    def test_runtime_digit_cap_is_unresolved_for_valid_integer_and_rational(self):
        with TemporaryDirectory() as tmp:
            source, output = Path(tmp) / "source.json", Path(tmp) / "model.json"
            template = read_source("two_mode")
            template["output"][0][0] = 12345
            text = json.dumps(template)
            numeral = "1" + "0" * 700
            for token in (numeral, json.dumps(numeral + "/3")):
                source.write_text(text.replace("12345", token), encoding="utf-8")
                attempt = subprocess.run([sys.executable, str(ROOT / "tools/compile_observation.py"),
                    "--source", str(source), "--output", str(output)], capture_output=True,
                    env=dict(os.environ, PYTHONINTMAXSTRDIGITS="640"))
                self.assertEqual((attempt.returncode, json.loads(attempt.stdout)["status"]), (3, "unresolved"))
                self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)
