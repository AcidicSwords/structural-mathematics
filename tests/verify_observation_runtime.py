"""Independent finite-state and adversarial checks for retained observation runtimes.

These are executable implementation checks, not new kernel proof authority.
The oracle executes the original source matrices and encodes its final ambient
state through the original detector/Smith certificate, independently of the new
runtime's direct-coordinate transition implementation.
"""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.observation_compiler import Refused, Unresolved, compile_source
from src.observation_runtime import (ReducedArithmetic, SmithArithmetic,
                                     TabulatedArithmetic, build_runtime)


def source_fixture(name):
    return json.loads((ROOT / "examples/compiler" / (name + ".json")).read_bytes())


def residue(value, modulus):
    f = Fraction(value)
    return f.numerator * pow(f.denominator, -1, modulus) % modulus


def row_product(row, matrix, width, modulus):
    return tuple(sum(x * residue(matrix[i][j], modulus) for i, x in enumerate(row)) % modulus
                 for j in range(width))


class AmbientOracle:
    """Full-state source execution; no reduced transition matrix is consulted."""

    def __init__(self, source, certificate):
        self.source, self.certificate = deepcopy(source), deepcopy(certificate)
        self.modulus = source["prime"] ** source["precision"]
        self.sizes = tuple(source["prime"] ** max(0, source["precision"] - e)
                           for e in certificate["smith"]["exponents"])

    def code(self, state):
        cert, m = self.certificate, self.modulus
        z = row_product(state, cert["basis"], cert["rank"], m)
        diagonal = row_product(z, cert["smith"]["right"], cert["rank"], m)
        scales = [self.source["prime"] ** min(self.source["precision"], e)
                  for e in cert["smith"]["exponents"]]
        return [x // scale for x, scale in zip(diagonal, scales)]

    def execute(self, state, word):
        s, m = self.source, self.modulus
        x = tuple(residue(v, m) for v in state)
        initial = self.code(x)
        for a in word:
            x = row_product(x, s["actions"][a], s["dimension"], m)
        return {"initial_code": initial, "final_code": self.code(x),
                "output": list(row_product(x, s["output"], s["outputs"], m))}


def aggregate_source(dimension=12, seed=631987, precision=3):
    """A dense switching machine with two exact aggregates, using every coordinate.

    P has columns (1,...,1) and alternating 0/1. With CP=I, the
    independently generated T=P R C+J(I-PC) obey T P=P R. Every source
    coordinate contributes to an output; there is no padded zero block.
    """
    if dimension < 2:
        raise ValueError("Need at least two coordinates")
    rng = random.Random(seed)
    P = [[1, i % 2] for i in range(dimension)]
    C = [[1] + [0] * (dimension - 1), [-1, 1] + [0] * (dimension - 2)]
    IminusPC = [[int(i == j) - sum(P[i][h] * C[h][j] for h in range(2))
                 for j in range(dimension)] for i in range(dimension)]
    actions = []
    for R in ([[1, 1], [0, 1]], [[1, 0], [1, 1]], [[0, 1], [1, 1]]):
        J = [[rng.randrange(-3, 4) for _ in range(dimension)] for _ in range(dimension)]
        T = [[sum(P[i][h] * R[h][l] * C[l][j] for h in range(2) for l in range(2))
              + sum(J[i][h] * IminusPC[h][j] for h in range(dimension))
              for j in range(dimension)] for i in range(dimension)]
        actions.append(T)
    return dict(version="operator-observation/1", prime=2, precision=precision,
                dimension=dimension, outputs=2, actions=actions, output=P, uncertainty=None)


def full_rank_source():
    return dict(version="operator-observation/1", prime=2, precision=2, dimension=3,
                outputs=3, actions=[[[1, 1, 0], [0, 1, 1], [1, 0, 1]],
                                    [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
                                    [[1, "1/3", 1], [1, 0, -1], [0, 1, 1]]],
                output=[[1, 0, 0], [0, 1, 0], [0, 0, 1]], uncertainty=None)


class RuntimeChecks(unittest.TestCase):
    def check_source(self, source, states, words):
        cert = compile_source(source)
        oracle = AmbientOracle(source, cert)
        models = [ReducedArithmetic(cert), SmithArithmetic(cert), TabulatedArithmetic(cert)]
        for state in states:
            for word in words:
                expected = oracle.execute(list(state), list(word))
                for model in models:
                    self.assertEqual(model.execute(list(state), list(word)), expected)
                    code = expected["initial_code"]
                    self.assertEqual(model.execute_code(code, list(word)), expected)
        return cert, oracle, models

    def test_every_existing_source_state_and_transition(self):
        counts = []
        for name in ("two_mode", "shared_probe"):
            source = source_fixture(name)
            m, d = source["prime"] ** source["precision"], source["dimension"]
            words = [()] + [(a,) for a in range(len(source["actions"]))]
            cert, oracle, models = self.check_source(source, product(range(m), repeat=d), words)
            codes = list(product(*(range(n) for n in oracle.sizes)))
            for code in codes:
                for model in models:
                    representative = model.state_from_code(list(code))
                    self.assertEqual(oracle.code(representative), list(code))
            counts.append(m ** d)
        self.assertEqual(counts, [4096, 64])

    def test_unseen_words_rational_inputs_and_noncommuting_order(self):
        rng = random.Random(835719)
        for name in ("two_mode", "shared_probe"):
            source = source_fixture(name)
            states = [[rng.randrange(-40, 41) for _ in range(source["dimension"])] for _ in range(9)]
            states.append(["1/3"] * source["dimension"])
            words = [[], [0] * 71, [rng.randrange(len(source["actions"])) for _ in range(137)]]
            self.check_source(source, states, words)
        cert = compile_source(source_fixture("two_mode"))
        for factory in (ReducedArithmetic, SmithArithmetic, TabulatedArithmetic):
            model = factory(cert)
            self.assertNotEqual(model.execute([1, 0, 0, 0], [0, 1])["output"],
                                model.execute([1, 0, 0, 0], [1, 0])["output"])

    def test_dense_chart_change_uses_every_coordinate(self):
        source = aggregate_source(7, seed=786353)
        rng = random.Random(999901)
        states = [[rng.randrange(8) for _ in range(7)] for _ in range(16)]
        words = [[], [0, 1], [1, 0], [rng.randrange(3) for _ in range(111)]]
        cert, _, _ = self.check_source(source, states, words)
        self.assertEqual(cert["rank"], 2)
        self.assertTrue(all(source["output"][i][0] == 1 for i in range(7)))

    def test_full_rank_control_and_big_integer_fallback(self):
        source = full_rank_source()
        self.check_source(source, product(range(4), repeat=3), [[], [0], [1], [2], [0, 1, 2]])
        source = source_fixture("two_mode")
        source["precision"] = 80
        cert = compile_source(source)
        oracle = AmbientOracle(source, cert)
        model = build_runtime(cert, backend="auto", max_states=65536)
        self.assertEqual(model.runtime_info["backend"], "smith")
        state = [2 ** 93 + 17, "-5/3", -(2 ** 89), 12]
        word = [0, 1, 1, 0, 1] * 81
        self.assertEqual(model.execute(state, word), oracle.execute(state, word))
        with self.assertRaises(Unresolved):
            TabulatedArithmetic(cert, max_states=65536)

    def test_zero_precision_empty_dimensions_and_empty_alphabet(self):
        for d, outputs, n in ((0, 0, 0), (0, 2, 2), (2, 0, 3), (2, 1, 0), (2, 1, 3)):
            source = dict(version="operator-observation/1", prime=3, precision=n,
                          dimension=d, outputs=outputs, actions=[],
                          output=[[0] * outputs for _ in range(d)], uncertainty=None)
            self.check_source(source, [[0] * d], [[]])
        source = source_fixture("two_mode")
        source["precision"] = 0
        self.check_source(source, [[9, -4, "1/3", 8]], [[], [1, 0, 1]])

    def test_finite_precision_drops_modes_and_precision_edit_reopens(self):
        source = dict(version="operator-observation/1", prime=2, precision=3, dimension=2,
                      outputs=2, actions=[[[1, 0], [0, 3]]], output=[[1, 0], [0, 8]], uncertainty=None)
        cert, _, models = self.check_source(source, product(range(8), repeat=2), [[], [0], [0] * 9])
        self.assertEqual(cert["smith"]["exponents"], [0, 3])
        self.assertEqual(models[1].runtime_info["active_modes"], 1)
        self.assertEqual(models[2].runtime_info["attained_states"], 8)
        source["precision"] = 4
        changed = TabulatedArithmetic(compile_source(source))
        self.assertNotEqual(changed.execute([0, 0], [])["output"], changed.execute([0, 1], [])["output"])

    def test_bad_query_inputs_caps_and_mutation_isolation(self):
        cert = compile_source(source_fixture("two_mode"))
        for factory in (ReducedArithmetic, SmithArithmetic, TabulatedArithmetic):
            model = factory(cert)
            for state in ([0], (0, 0, 0, 0), [True, 0, 0, 0], ["1/2", 0, 0, 0], ["2/6", 0, 0, 0]):
                with self.subTest(factory=factory.__name__, state=state), self.assertRaises(Refused):
                    model.execute(state, [])
            for word in ((0,), [True], [-1], [2], [0.0]):
                with self.assertRaises(Refused):
                    model.execute([0] * 4, word)
            for code in ([0], [0, 2], [-1, 0], [True, 0], (0, 0)):
                with self.assertRaises(Refused):
                    model.execute_code(code, [])
            own = deepcopy(cert)
            isolated = factory(own)
            expected = isolated.execute([1, 0, 0, 0], [1, 0])
            own["source"]["actions"][0][0][0] = 999
            own["reduced_actions"][0][0][0] = 999
            own["smith"]["left"][0][0] = 999
            self.assertEqual(isolated.execute([1, 0, 0, 0], [1, 0]), expected)
            returned = isolated.execute([1, 0, 0, 0], [1, 0])
            returned["final_code"][0] = 999
            returned["output"][0] = 999
            self.assertEqual(isolated.execute([1, 0, 0, 0], [1, 0]), expected)
            if isinstance(isolated, TabulatedArithmetic):
                exported = isolated.export_table()
                exported["codes"][0][0] = 999
                exported["transitions"][0][0] = 999
                exported["outputs"][0][0] = 999
                self.assertEqual(isolated.execute([1, 0, 0, 0], [1, 0]), expected)
        for limit in (dict(max_states=0), dict(max_entries=0)):
            with self.assertRaises(Unresolved):
                TabulatedArithmetic(cert, **limit)
            self.assertEqual(build_runtime(cert, backend="auto", **limit).runtime_info["backend"], "smith")


if __name__ == "__main__":
    unittest.main(verbosity=2)
