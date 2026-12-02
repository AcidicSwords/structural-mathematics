"""Build an exact inverse-phase separation certificate; no circuit-cost claim.

Only standard-library integer/rational arithmetic is used. This generator is
untrusted: check_separation.py independently verifies its certificate and binds
the retained source bytes. Read README.md for the quantified statement and the
distinction between the ideal contract and host integer-rounding assumptions.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parents[1]
SOURCES = {
    "inherited_separation_theory": "contextual_compilation/phase_contract/THEORY.md",
    "inherited_separation_checker": "contextual_compilation/phase_contract/verify_phase_separation.py",
    "inherited_separation_receipt": "contextual_compilation/phase_contract/phase_separation.json",
    "exact_phase_checker": "contextual_compilation/invsqrt/check_exact_phase.py",
    "integer_phase_audit": "leaderboard_run/phase_spectrum.py",
    "integer_phase_receipt": "leaderboard_run/evidence/phase_spectrum.json",
    "portfolio_receipt": "leaderboard_run/evidence/priced_portfolio_v6.json",
    "host_rounding_checker": "observer_compilation/inverse/bind_host_rounding.py",
    "host_rounding_receipt": "observer_compilation/inverse/host_rounding_audit.json",
}


def rational(value):
    value = Fraction(value)
    return {"numerator": value.numerator, "denominator": value.denominator}


def source_integer(path, name):
    def evaluate(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.LShift):
            return evaluate(node.left) << evaluate(node.right)
        raise ValueError(f"Unsupported integer expression for {name}")

    assignments = [node for node in ast.parse(path.read_text()).body
                   if isinstance(node, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == name
                           for t in node.targets)]
    if len(assignments) != 1:
        raise ValueError(f"Expected one top-level assignment for {name}")
    return evaluate(assignments[0].value)


def floor_sqrt_fraction(numerator, denominator):
    return isqrt(numerator // denominator)


def ceil_sqrt_fraction(numerator, denominator):
    root = floor_sqrt_fraction(numerator, denominator)
    return root + (root * root * denominator != numerator)


def common_phase(x, scale, denominator_bits=96):
    """Exact rational point in the intersection of two adjacent ideal intervals."""
    denominator = 1 << denominator_bits
    lows, highs = [], []
    for value in (x, x + 1):
        divisor = value * scale * scale
        lows.append(ceil_sqrt_fraction((denominator * (scale - 1)) ** 2, divisor))
        highs.append(floor_sqrt_fraction((denominator * (scale + 1)) ** 2, divisor))
    lo, hi = max(lows), min(highs)
    if lo > hi:
        raise ValueError("The requested overlap has no point at this precision")
    return rational(Fraction((lo + hi) // 2, denominator))


def build():
    checker = COMPETITION / SOURCES["exact_phase_checker"]
    maximum = source_integer(checker, "MAX_X")
    scale = source_integer(checker, "REL_SCALE")
    epsilon = Fraction(1, scale)
    ceiling_root = isqrt(maximum) + (isqrt(maximum) ** 2 != maximum)
    margin = (1 - epsilon) ** 2 - 4 * epsilon * (maximum - 1)
    denominator_bound = 2 * maximum * ceiling_root
    separation = margin / denominator_bound
    spectrum = json.loads((COMPETITION / SOURCES["integer_phase_receipt"]).read_text())
    portfolio = json.loads((COMPETITION / SOURCES["portfolio_receipt"]).read_text())
    units = spectrum["units_per_turn"]
    host_hash = spectrum["host_inverse_verifier_sha256"]
    host_key = "verifiers/invsqrt/verify_submission_invsqrt.py"
    if portfolio["host_verifier_sha256"][host_key] != host_hash:
        raise ValueError("Retained organizer verifier hashes disagree")
    host_rounding = json.loads((COMPETITION / SOURCES["host_rounding_receipt"]).read_text())
    if (host_rounding["status"] != "PASS_DIRECT_HOST_ROUNDING_AND_SEPARATION_BINDING"
            or host_rounding["host_verifier_sha256"] != host_hash):
        raise ValueError("Direct host rounding audit does not match the retained verifier")
    tail_first = 65
    root65_lower = Fraction(257, 32)
    root2_lower = Fraction(7, 5)
    models = []
    for name, radius, status in (
        ("exact_real_contract", Fraction(0), "unconditional_for_retained_exact_contract"),
        ("host_two_half_unit_roundings", Fraction(1, units), "direct_source_bound_host_necessary_envelope"),
        ("two_uint64_quantizations", Fraction(2, units), "conservative_superset_of_bound_host_envelope"),
        ("additional_2^-40_turn_envelope", Fraction(1, 1 << 40), "conservative_superset_of_bound_host_envelope"),
    ):
        models.append({
            "name": name, "radius_turns": rational(radius), "bridge_status": status,
            "adjacent_gap_lower_bound_turns": rational(separation - 2 * radius),
            "tail_phase_lower_bound_turns": rational((1 - epsilon) / ceiling_root - radius),
            "tail_phase_upper_bound_turns": rational((1 + epsilon) / root65_lower + radius),
            "full_period_x1_lower_separation": rational((1 - epsilon) / ceiling_root - epsilon - 2 * radius),
            "full_period_x1_upper_separation": rational(1 - epsilon - (1 + epsilon) / root2_lower - 2 * radius),
        })
    boundary = (1 - epsilon) ** 2 / (4 * epsilon)
    first_overlap_x = boundary.numerator // boundary.denominator + 1
    breakers = []
    for name, x, trial_scale, changed in (
        ("double_relative_tolerance", maximum - 1, scale // 2, "epsilon"),
        ("extend_domain_past_separation_boundary", first_overlap_x, scale, "maximum_x"),
    ):
        trial_epsilon = Fraction(1, trial_scale)
        breakers.append({
            "name": name, "changed_hypothesis": changed,
            "x_pair": [x, x + 1], "relative_scale": trial_scale,
            "squared_margin": rational((1 - trial_epsilon) ** 2 - 4 * trial_epsilon * x),
            "common_accepted_phase_turns": common_phase(x, trial_scale),
        })
    return {
        "schema": "inverse-phase-statistic-separation/v2",
        "certificate_kind": "exact_rational_separation_and_classical_statistic_bound",
        "inheritance": {
            "already_established": ["full_phase_22_bit_classical_statistic_bound", "adjacent_squared_margin", "first_overlap_boundary"],
            "extension_checked_here": ["arbitrary_input_dependent_eighth_turn_corrections", "explicit_additive_rounding_envelopes", "rational_overlap_witnesses"],
            "new_circuit_gain_claimed": False,
        },
        "source_bindings": [
            {"role": role, "path_relative_to_competition": path,
             "sha256": hashlib.sha256((COMPETITION / path).read_bytes()).hexdigest()}
            for role, path in SOURCES.items()
        ],
        "contract": {
            "minimum_x": 1, "maximum_x": maximum, "relative_scale": scale,
            "epsilon": rational(epsilon), "full_phase_period_turns": rational(1),
            "free_correction_period_turns": rational(Fraction(1, 8)),
            "tail_first_x": tail_first, "full_domain_cardinality": maximum,
            "tail_cardinality": maximum - tail_first + 1,
            "minimum_classical_statistic_bits": (maximum - tail_first).bit_length(),
        },
        "rounding_provenance": {
            "retained_host_verifier_sha256": host_hash,
            "host_integer_units_per_turn": units,
            "direct_host_source_checked": True,
            "exact_real_contract_source": SOURCES["exact_phase_checker"],
            "direct_host_rounding_receipt": SOURCES["host_rounding_receipt"],
            "host_phase_envelope_radius_turns": rational(Fraction(1, units)),
            "host_minimum_pre_readout_interval_gap_units": host_rounding["minimum_host_pre_readout_interval_gap_units"],
            "bridge": "The actual pinned host rounds target and tracked phase to nearest uint64 units, each within half a unit, and floors its tolerance. Host phase acceptance therefore implies the ideal interval enlarged by one unit. This is a necessary implication, not equivalence to all host register, restoration, or synthesis-margin checks.",
            "host_acceptance_equivalence_claimed": False,
        },
        "proof_constants": {
            "ceil_sqrt_maximum": ceiling_root,
            "sqrt65_strict_lower_bound": rational(root65_lower),
            "sqrt2_strict_lower_bound": rational(root2_lower),
            "last_adjacent_x": maximum - 1,
            "minimum_squared_margin": rational(margin),
            "rationalized_denominator_upper_bound": denominator_bound,
            "uniform_ideal_gap_lower_bound_turns": rational(separation),
            "gap_in_uint64_turn_units": rational(separation * units),
            "strict_separation_threshold_x": rational(boundary),
            "first_overlapping_adjacent_x": first_overlap_x,
        },
        "interval_models": models,
        "hypothesis_breakers": breakers,
        "excluded_conclusions": [
            "quantum_qubit_lower_bound", "Toffoli_or_gate_lower_bound", "optimal_circuit_claim",
            "host_verifier_acceptance_equivalence", "new_competition_score", "Lean_formalized_theorem",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "separation_certificate.json")
    args = parser.parse_args()
    certificate = build()
    args.output.write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "GENERATED_UNCHECKED_CERTIFICATE", "output": str(args.output),
                      "maximum_x": certificate["contract"]["maximum_x"],
                      "statistic_bits": certificate["contract"]["minimum_classical_statistic_bits"]}))


if __name__ == "__main__":
    main()
