"""Bind the phase-separation bridge to the recovered, unmodified host verifier.

The complete target/tolerance table is checked by integer squared inequalities.
The tracked-phase rounding expression is bound by its exact AST and the host
source digest. README.md gives the universal rounding/interval implication.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

import numpy as np


HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parents[1]
UNITS = 1 << 64
EXPECTED_HOST = "ddef520dec6b68d1cf0a6f328ddd36d79eb84570b9192cf3f7acaf073f06733a"
EXPECTED_RUNTIME = "c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expression(text):
    return ast.dump(ast.parse(text, mode="eval").body, include_attributes=False)


def bind_predicate_ast(source):
    tree = ast.parse(source)
    functions = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    readout = functions["half_turns_to_units"]
    body = readout.body[1:] if isinstance(readout.body[0], ast.Expr) else readout.body
    require(len(body) == 2 and isinstance(body[0], ast.Assign) and isinstance(body[1], ast.Return),
            "Tracked-phase rounding function body changed")
    assignment = ast.parse("n, d = half_turns.as_integer_ratio()").body[0]
    require(ast.dump(body[0], include_attributes=False) == ast.dump(assignment, include_attributes=False),
            "Tracked-phase exact rational conversion changed")
    readout_expression = "(((n << 64) // d + 1) >> 1) & MASK64"
    require(ast.dump(body[1].value, include_attributes=False) == expression(readout_expression),
            "Tracked-phase rounding expression changed")
    expected = {
        "allowed": "tol[xs - np.uint64(1)]",
        "error": "(theta - target[xs - np.uint64(1)]).view(np.int64)",
        "used": "np.abs(error).view(np.uint64)",
        "bad": "np.flatnonzero(used > allowed)",
    }
    seen = {}
    for node in ast.walk(functions["verify"]):
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id in expected:
                    require(target.id not in seen, "Repeated host predicate assignment")
                    seen[target.id] = ast.dump(node.value, include_attributes=False)
    require(seen == {name: expression(value) for name, value in expected.items()},
            "Host circular phase acceptance predicate changed")
    return {
        "half_turns_to_units_return_expression": readout_expression,
        "half_turns_to_units_ast_sha256": hashlib.sha256(
            ast.dump(readout, include_attributes=False).encode()).hexdigest(),
        "host_acceptance_assignment_expressions": expected,
    }


def audit(host_path, runtime):
    host_path, runtime = host_path.resolve(strict=True), runtime.resolve(strict=True)
    require(digest(host_path) == EXPECTED_HOST, "Recovered host bytes differ from the retained verifier")
    require(digest(runtime / "kickmix.so") == EXPECTED_RUNTIME, "Kickmix runtime digest mismatch")
    v6_path = COMPETITION / "leaderboard_run/evidence/priced_portfolio_v6.json"
    v6 = json.loads(v6_path.read_text())
    require(v6["host_verifier_sha256"]["verifiers/invsqrt/verify_submission_invsqrt.py"] == EXPECTED_HOST,
            "Retained portfolio host digest changed")
    ast_binding = bind_predicate_ast(host_path.read_text())
    sys.path.insert(0, str(runtime))
    import kickmix
    require(Path(kickmix.__file__).resolve() == runtime / "kickmix.so", "Wrong loaded native runtime")
    module_spec = importlib.util.spec_from_file_location("rounding_invsqrt_host", host_path)
    host = importlib.util.module_from_spec(module_spec)
    sys.modules[module_spec.name] = host
    module_spec.loader.exec_module(host)
    spec = host.ProblemSpecInvSqrt.for_n_p(10)
    require((spec.max_x, spec.width, spec.beta, spec.precision_bits) == (3_133_452, 22, Fraction(1), 24),
            "Unexpected organizer phase instance")
    maximum, scale = spec.max_x, 1 << spec.precision_bits
    targets, tolerances = host.reference_values(spec, np.arange(1, maximum + 1, dtype=np.uint64))
    require(targets.dtype == tolerances.dtype == np.uint64, "Host target table type changed")
    four_units_squared = 4 * UNITS * UNITS
    minimum_gap = None
    minimum_pair = None
    previous_lower = None
    tail_low, tail_high = UNITS, 0
    for x, target_raw, tolerance_raw in zip(range(1, maximum + 1), targets, tolerances, strict=True):
        target, tolerance = int(target_raw), int(tolerance_raw)
        if x == 1:
            require(target == 0, "Target at one must wrap to zero")
            target += UNITS
        # target = nearest integer to U/sqrt(x), with upward tie convention.
        require((2 * target - 1) ** 2 * x <= four_units_squared
                < (2 * target + 1) ** 2 * x, f"Target exceeds half-unit error at x={x}")
        # tol = floor(U/(E*sqrt(x))). This also checks that the cap is inactive.
        require((tolerance * scale) ** 2 * x <= UNITS * UNITS
                < ((tolerance + 1) * scale) ** 2 * x, f"Tolerance floor differs at x={x}")
        require(0 <= tolerance < UNITS // 2, "Unexpected tolerance cap or signed-distance ambiguity")
        lower, upper = target - tolerance, target + tolerance
        if previous_lower is not None:
            gap = previous_lower - upper
            require(gap > 1, f"Host pre-readout intervals meet at pair {x - 1}, {x}")
            if minimum_gap is None or gap < minimum_gap:
                minimum_gap, minimum_pair = gap, [x - 1, x]
        previous_lower = lower
        if x >= 65:
            # Half a unit on each side covers the tracked phase before rounding.
            require(2 * lower > 1 and 2 * upper + 1 < UNITS // 4,
                    "Tail pre-readout interval crosses zero or an eighth turn")
            tail_low, tail_high = min(tail_low, lower), max(tail_high, upper)
    # The x=1 wrapped interval has radius tol[0] integer units, plus half a
    # readout unit. Check its near-zero component against the lowest other one.
    last_lower = int(targets[-1]) - int(tolerances[-1])
    require(last_lower - int(tolerances[0]) > 1, "Wrapped host interval meets another input")
    require(digest(host_path) == EXPECTED_HOST, "Host source changed while binding")
    return {
        "status": "PASS_DIRECT_HOST_ROUNDING_AND_SEPARATION_BINDING",
        "checker_sha256": digest(Path(__file__)),
        "host_verifier_sha256": EXPECTED_HOST,
        "kickmix_runtime_sha256": EXPECTED_RUNTIME,
        "prior_portfolio_receipt_sha256": digest(v6_path),
        "direct_host_source_checked": True,
        "input_count": maximum, "relative_tolerance_denominator": scale,
        "uint64_turn_units": UNITS,
        "targets_uint64_le_sha256": hashlib.sha256(targets.astype("<u8", copy=False).tobytes()).hexdigest(),
        "tolerances_uint64_le_sha256": hashlib.sha256(tolerances.astype("<u8", copy=False).tobytes()).hexdigest(),
        "target_half_unit_error_checked_for_every_input": True,
        "exact_tolerance_floor_checked_for_every_input": True,
        "readout_half_unit_bound": "nearest rounding of the exact returned half-turn rational, with upward ties",
        "host_acceptance_implies_ideal_interval_plus_radius": {"numerator": 1, "denominator": UNITS},
        "minimum_host_integer_interval_gap_units": minimum_gap,
        "minimum_gap_pair": minimum_pair,
        "minimum_host_pre_readout_interval_gap_units": minimum_gap - 1,
        "host_tail_first_x_modulo_eighth_turn": 65,
        "host_tail_distinct_phase_classes_modulo_eighth_turn": maximum - 64,
        "host_tail_lowest_integer_endpoint_units": tail_low,
        "host_tail_highest_integer_endpoint_units": tail_high,
        "all_adjacent_host_intervals_checked": maximum - 1,
        "x1_wrap_checked": True,
        "predicate_ast_binding": ast_binding,
        "scope": "Direct binding to the actual pinned host simulator-phase predicate. Every target and tolerance is checked exactly; the readout expression has a universal written nearest-rounding proof. Accepted pre-readout tracked phases lie in the ideal interval enlarged by one uint64 unit. This is a necessary consequence, not an equivalence to the host's additional restoration, register, or synthesis-margin requirements. No physical synthesized circuit is simulated here.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", required=True, type=Path)
    parser.add_argument("--runtime", required=True, type=Path)
    parser.add_argument("--output", type=Path, default=HERE / "host_rounding_audit.json")
    args = parser.parse_args()
    result = audit(args.host, args.runtime)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
