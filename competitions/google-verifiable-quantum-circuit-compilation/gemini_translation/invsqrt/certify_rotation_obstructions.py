"""Exact integer relation certificates for the current inverse phase features.

An integer relation annihilating the retained Boolean feature columns must
also annihilate their angle contribution modulo one turn, for ANY angles.
We independently replay each actual witness input and enclose its exact
inverse-square-root acceptance interval using integer square roots. A
nonempty gap modulo one turn proves that removing the named rotation cannot
be repaired by reassigning the remaining angles in this fixed circuit.

This is a source-specific phase-language obstruction, not a lower bound on
arbitrary quantum circuits. It needs neither SciPy nor the large discovery
cache. All arithmetic used in acceptance is integer or Fraction arithmetic.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.util
import importlib.metadata
import io
import json
import math
from pathlib import Path
import time

import kickmix as km

HERE = Path(__file__).resolve().parent
COMP = HERE.parents[1]
SOURCE = COMP / "structure_transport/reference_inputs/invsqrt.kmb"
SOURCE_SHA = "4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09"
CHECKER = COMP / "contextual_compilation/invsqrt/check_exact_phase.py"
CHECKER_SHA = "8df2846fe7c2e8a44e3744d14cc622d792497e47c9c48a8653aa993b1d68cbaf"
KICKMIX_SHA = "d965e0ad42e7e3a147d4b28d6971a517f772dd79795cfc364be2fe9ffe3a7b80"
ROOT_BITS = 192
REL_SCALE = 1 << 24


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require_digest(path, expected):
    if sha(path) != expected:
        raise ValueError("source or evaluator hash mismatch")


class Replay:
    def __init__(self):
        require_digest(SOURCE, SOURCE_SHA)
        require_digest(CHECKER, CHECKER_SHA)
        if sha(km.__file__) != KICKMIX_SHA or importlib.metadata.version("kickmix") != "1.0.0":
            raise ValueError("Kickmix parser runtime does not match the frozen verifier")
        self.circuit = km.Circuit.from_file(io.BytesIO(SOURCE.read_bytes()))
        self.text = str(self.circuit)
        spec = importlib.util.spec_from_file_location("independent_single_input_phase", CHECKER)
        self.module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.module)
        self.phase_lines = [(i, line) for i, line in enumerate(self.text.splitlines())
                            if line.split()[0] in {"Z", "CZ", "CCZ", "NEG", "Z_POW"}]
        self.variables = [(i, line) for i, line in self.phase_lines
                          if line.split()[0] == "Z_POW"
                          and Fraction(line.split()[2]).denominator > 4]
        if len(self.variables) != 33:
            raise ValueError("source must have 33 arbitrary rotation sites")
        self.cache = {}

    def one(self, x):
        if x in self.cache:
            return self.cache[x]
        if type(x) is not int or not 1 <= x <= 3_133_452:
            raise ValueError("witness input outside actual domain")
        captures = []
        original = self.module.DyadicPhase

        class Capture(original):
            def add(self, mask, amount):
                captures.append((mask, amount))
                return super().add(mask, amount)

        self.module.DyadicPhase = Capture
        try:
            phase, _ = self.module.execute_zero_record(
                self.text, qubit_count=self.circuit.num_qubits,
                bit_count=self.circuit.num_bits,
                input_qubits=[int(str(q)[1:]) for q in self.circuit.register_data["x"]],
                minimum=x, maximum=x)
        finally:
            self.module.DyadicPhase = original
        if len(captures) != len(self.phase_lines):
            raise ValueError("phase-capture alignment mismatch")
        features = []
        for (_, line), (mask, _) in zip(self.phase_lines, captures, strict=True):
            tokens = line.split()
            if tokens[0] == "Z_POW" and Fraction(tokens[2]).denominator > 4:
                if mask not in (0, 1):
                    raise ValueError("not a single-input Boolean feature")
                features.append(mask)
        numerator = sum(mask << i for i, mask in enumerate(phase.bits))
        value = Fraction(numerator, 1 << phase.width)
        root = math.isqrt((1 << (2 * ROOT_BITS)) // x)
        if not root * root * x <= 1 << (2 * ROOT_BITS) < (root+1) ** 2 * x:
            raise ValueError("integer root enclosure failure")
        # Enclose [(1-eps)/sqrt(x), (1+eps)/sqrt(x)] with common denominator.
        low = root * (REL_SCALE - 1)
        high = (root + 1) * (REL_SCALE + 1)
        result = {"phase": value, "features": features,
                  "root_floor": root, "low": low, "high": high}
        self.cache[x] = result
        return result


def certificate_rows():
    data = json.loads((HERE / "rotation_witnesses.json").read_text())
    if data["source_sha256"] != SOURCE_SHA:
        raise ValueError("witness source mismatch")
    results = []
    for row in data["rotations"]:
        j = row["rotation"]
        coefficients = [(r["x"], r["coefficient"]) for r in row["coefficients"]]
        origin = row["origin"]
        results.append((j, coefficients, origin))
    if sorted(j for j, _, _ in results) != list(range(33)):
        raise ValueError("missing or duplicate source rotation")
    return results


def check_one(replay, j, coefficients, origin):
    if not coefficients or len({x for x, _ in coefficients}) != len(coefficients):
        raise ValueError("empty or duplicate witness rows")
    if any(type(a) is not int or not a for _, a in coefficients):
        raise ValueError("noninteger or zero relation coefficient")
    # Including a free global phase strengthens the obstruction.
    if sum(a for _, a in coefficients) != 0:
        raise ValueError("relation does not annihilate a global constant")
    values = [(x, a, replay.one(x)) for x, a in coefficients]
    residual = [sum(a * v["features"][k] for _, a, v in values) for k in range(33)]
    if any(v for k, v in enumerate(residual) if k != j):
        raise ValueError("retained feature relation is false")
    line_number, line = replay.variables[j]
    removed_angle = Fraction(line.split()[2]) / 2
    fixed_phase = sum((a * (v["phase"] - removed_angle * v["features"][j])
                       for _, a, v in values), Fraction())
    low = sum(a * (v["low"] if a > 0 else v["high"]) for _, a, v in values)
    high = sum(a * (v["high"] if a > 0 else v["low"]) for _, a, v in values)
    denominator = 1 << (ROOT_BITS + 24)
    fixed_scaled = fixed_phase * denominator
    if fixed_scaled.denominator != 1:
        raise ValueError("phase denominator exceeds exact enclosure grid")
    fixed_scaled = int(fixed_scaled)
    # An accepted phase vector would give an integer k in this closed interval.
    minimum_k = -(-(low - fixed_scaled) // denominator)
    maximum_k = (high - fixed_scaled) // denominator
    if minimum_k <= maximum_k:
        raise ValueError("witness fails to separate target interval modulo one turn")
    # Every Clifford/T angle is an integer multiple of one eighth of a turn.
    # Replacing the deleted site by one of these adds a multiple of1/8 to the
    # weighted relation; checking the entire1/8 lattice is conservative.
    clifford_t_period = denominator // 8
    clifford_t_minimum = -(-(low - fixed_scaled) // clifford_t_period)
    clifford_t_maximum = (high - fixed_scaled) // clifford_t_period
    if clifford_t_minimum <= clifford_t_maximum:
        raise ValueError("witness does not exclude all Clifford/T replacement angles")
    # Distance to the nearest allowed lattice point, for a diagnostic only.
    below = fixed_scaled + maximum_k * denominator
    above = fixed_scaled + minimum_k * denominator
    gap = min(low - below, above - high)
    return {"status": "PASS_EXACT_OBSTRUCTION", "removed_rotation": j,
            "source_line_number_zero_based": line_number, "source_instruction": line,
            "origin": origin, "witness_input_count": len(coefficients),
            "coefficients": [{"x": x, "coefficient": a} for x, a in coefficients],
            "sum_integer_coefficients": 0, "remaining_feature_residuals_zero": True,
            "removed_feature_residual": residual[j],
            "weighted_fixed_phase": str(fixed_phase),
            "target_outer_interval": {"lower_numerator": low, "upper_numerator": high,
                                      "denominator_power_of_two": ROOT_BITS + 24},
            "minimum_possible_integer": minimum_k, "maximum_possible_integer": maximum_k,
            "clifford_t_replacement_excluded": True,
            "minimum_possible_eighth_integer": clifford_t_minimum,
            "maximum_possible_eighth_integer": clifford_t_maximum,
            "separation_turns_diagnostic": float(Fraction(gap, denominator))}


def audit_refusals(replay):
    """Corrupt proof obligations deliberately; none may be silently accepted."""
    tests = [
        ("out-of-domain input", 0, [(0, 1), (2, -1)]),
        ("noninteger coefficient", 0, [(2, 0.5), (3, -0.5)]),
        ("unbalanced global coefficient", 0, [(2, 1), (3, -2)]),
        ("duplicate source input", 0, [(2, 1), (2, -1)]),
        ("forged retained-feature relation", 0, [(2, 1), (3, -1)]),
        ("wrong deleted rotation", 1, [(2_174_979, 1), (2_174_980, -1)]),
    ]
    results = []
    try:
        require_digest(SOURCE, "0" * 64)
    except ValueError as exc:
        results.append({"case": "wrong source hash", "status": "REFUSED", "reason": str(exc)})
    else:
        raise AssertionError("wrong source hash was accepted")
    for name, j, coefficients in tests:
        try:
            check_one(replay, j, coefficients, "deliberately corrupted witness")
        except ValueError as exc:
            results.append({"case": name, "status": "REFUSED", "reason": str(exc)})
        else:
            raise AssertionError(f"bad witness accepted: {name}")
    # Exercise the final interval exclusion independently of earlier guards.
    class BroadIntervals:
        variables = replay.variables
        def one(self, x):
            original = dict(replay.one(x))
            original.update(low=-(1 << (ROOT_BITS + 24)), high=1 << (ROOT_BITS + 24))
            return original
    try:
        check_one(BroadIntervals(), 0, [(2_174_979, 1), (2_174_980, -1)], "insufficient separation")
    except ValueError as exc:
        results.append({"case": "nonseparating interval", "status": "REFUSED", "reason": str(exc)})
    else:
        raise AssertionError("a nonseparating interval was accepted")
    return results


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=HERE / "rotation_obstructions.json")
    args = ap.parse_args()
    started = time.perf_counter()
    replay = Replay()
    results = []
    for j, coefficients, origin in certificate_rows():
        result = check_one(replay, j, coefficients, origin)
        results.append(result)
        print(json.dumps({k: result[k] for k in ["status", "removed_rotation", "witness_input_count", "separation_turns_diagnostic"]}), flush=True)
    witness_input_count = len(replay.cache)
    refused = audit_refusals(replay)
    result = {"status": "PASS_ALL_33_ROTATION_OBSTRUCTIONS",
              "source_sha256": SOURCE_SHA, "source_qubits": replay.circuit.num_qubits,
              "checker_sha256": sha(__file__), "frozen_evaluator_sha256": CHECKER_SHA,
              "witness_sha256": sha(HERE / "rotation_witnesses.json"),
              "kickmix_version": importlib.metadata.version("kickmix"),
              "kickmix_module_sha256": sha(km.__file__),
              "exact_acceptance_arithmetic": "integer Boolean observations; integer relations; dyadic Fraction phases; integer-square-root target enclosures; exact modulo-one interval exclusion",
              "rotation_count": 33, "unique_witness_inputs": witness_input_count,
              "pair_certificates": sum(r["witness_input_count"] == 2 for r in results),
              "multi_input_certificates": sum(r["witness_input_count"] > 2 for r in results),
              "certificates": results, "seconds": time.perf_counter() - started,
              "deliberate_refusals": refused,
              "claim": "For this fixed reversible computation and fixed other phase gates, none of the 33 arbitrary-rotation sites can be deleted or replaced by a Clifford/T angle and compensated solely by arbitrary real reassignment of the remaining32 angles, even allowing a free global phase.",
              "scope": "Zero measurement record is a necessary branch of any valid all-record implementation. These finite countercertificates exclude all angles in the stated fixed observation language. They do not exclude new Boolean observations, changes to the nonlinear computation, different locations, added gates, or a different circuit. Not a Toffoli lower bound, Lean theorem, official-verifier result, or score gain."}
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
