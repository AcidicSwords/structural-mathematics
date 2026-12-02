"""Independent integer/rational checker for the inverse statistic certificate.

This module never imports the generator. It checks all 3,133,451 adjacent squared
inequalities directly, validates the rational enclosure used in the proof, and
verifies explicit common-phase witnesses when a hypothesis is relaxed.
"""
from __future__ import annotations

import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import json
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parents[1]
EXPECTED_SOURCES = {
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


class Rejected(ValueError):
    pass


def require(condition, explanation):
    if not condition:
        raise Rejected(explanation)


def integer(value):
    require(type(value) is int, "expected an integer, excluding booleans")
    return value


def fraction(value):
    require(set(value) == {"numerator", "denominator"}, "malformed rational")
    n, d = integer(value["numerator"]), integer(value["denominator"])
    require(d > 0 and gcd(n, d) == 1, "rational must be reduced with positive denominator")
    return Fraction(n, d)


def retained_constants():
    tree = ast.parse((COMPETITION / EXPECTED_SOURCES["exact_phase_checker"]).read_text())
    assignments = {}
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id in {"MAX_X", "REL_SCALE"}:
                    require(target.id not in assignments, "duplicate retained contract constant")
                    assignments[target.id] = node.value
    maximum, scale = assignments["MAX_X"], assignments["REL_SCALE"]
    require(isinstance(maximum, ast.Constant), "unexpected domain constant grammar")
    require(isinstance(scale, ast.BinOp) and isinstance(scale.op, ast.LShift),
            "unexpected tolerance constant grammar")
    require(isinstance(scale.left, ast.Constant) and isinstance(scale.right, ast.Constant),
            "unexpected tolerance operands")
    return integer(maximum.value), integer(scale.left.value) << integer(scale.right.value)


def check_sources(certificate):
    bindings = certificate["source_bindings"]
    require(len(bindings) == len(EXPECTED_SOURCES), "source binding count")
    seen = set()
    for entry in bindings:
        role, relative = entry["role"], entry["path_relative_to_competition"]
        require(role in EXPECTED_SOURCES and role not in seen, "unknown or duplicate source role")
        require(relative == EXPECTED_SOURCES[role], "source path changed")
        digest = hashlib.sha256((COMPETITION / relative).read_bytes()).hexdigest()
        require(entry["sha256"] == digest, f"source digest mismatch: {role}")
        seen.add(role)
    spectrum = json.loads((COMPETITION / EXPECTED_SOURCES["integer_phase_receipt"]).read_text())
    portfolio = json.loads((COMPETITION / EXPECTED_SOURCES["portfolio_receipt"]).read_text())
    provenance = certificate["rounding_provenance"]
    digest = spectrum["host_inverse_verifier_sha256"]
    require(digest == portfolio["host_verifier_sha256"]["verifiers/invsqrt/verify_submission_invsqrt.py"],
            "retained host verifier receipts disagree")
    require(digest == provenance["retained_host_verifier_sha256"], "host digest claim changed")
    require(spectrum["units_per_turn"] == provenance["host_integer_units_per_turn"] == 1 << 64,
            "host turn-unit convention changed")
    host_rounding = json.loads((COMPETITION / EXPECTED_SOURCES["host_rounding_receipt"]).read_text())
    require(host_rounding["status"] == "PASS_DIRECT_HOST_ROUNDING_AND_SEPARATION_BINDING"
            and host_rounding["direct_host_source_checked"] is True
            and host_rounding["host_verifier_sha256"] == digest, "invalid direct host audit")
    require(host_rounding["checker_sha256"] == hashlib.sha256(
        (COMPETITION / EXPECTED_SOURCES["host_rounding_checker"]).read_bytes()).hexdigest(),
        "host binding checker changed")
    require(provenance["direct_host_source_checked"] is True, "direct host-source status mismatch")
    require(provenance["exact_real_contract_source"] == EXPECTED_SOURCES["exact_phase_checker"],
            "exact contract source changed")
    require(provenance["direct_host_rounding_receipt"] == EXPECTED_SOURCES["host_rounding_receipt"],
            "wrong host rounding receipt")
    require(fraction(provenance["host_phase_envelope_radius_turns"]) == Fraction(1, 1 << 64)
            == fraction(host_rounding["host_acceptance_implies_ideal_interval_plus_radius"]),
            "host rounding envelope mismatch")
    require(host_rounding["input_count"] == 3_133_452
            and host_rounding["all_adjacent_host_intervals_checked"] == 3_133_451
            and host_rounding["target_half_unit_error_checked_for_every_input"] is True
            and host_rounding["exact_tolerance_floor_checked_for_every_input"] is True,
            "incomplete host rounding evidence")
    require(provenance["host_minimum_pre_readout_interval_gap_units"] ==
            host_rounding["minimum_host_pre_readout_interval_gap_units"] > 0,
            "host gap binding mismatch")
    require(provenance["host_acceptance_equivalence_claimed"] is False,
            "necessary host implication was promoted to equivalence")


def check(certificate, *, exhaustive=True):
    require(certificate["schema"] == "inverse-phase-statistic-separation/v2", "wrong schema")
    require(certificate["certificate_kind"] == "exact_rational_separation_and_classical_statistic_bound",
            "wrong certificate kind")
    check_sources(certificate)
    require(certificate["inheritance"] == {
        "already_established": ["full_phase_22_bit_classical_statistic_bound", "adjacent_squared_margin", "first_overlap_boundary"],
        "extension_checked_here": ["arbitrary_input_dependent_eighth_turn_corrections", "explicit_additive_rounding_envelopes", "rational_overlap_witnesses"],
        "new_circuit_gain_claimed": False,
    }, "inherited result or extension scope changed")
    maximum, scale = retained_constants()
    require(maximum == 3_133_452 and scale == 1 << 24, "review required for changed retained contract")
    contract, proof = certificate["contract"], certificate["proof_constants"]
    require(contract["minimum_x"] == 1 and contract["maximum_x"] == maximum
            and contract["relative_scale"] == scale, "contract/source disagreement")
    epsilon = fraction(contract["epsilon"])
    require(epsilon == Fraction(1, scale), "relative tolerance mismatch")
    require(fraction(contract["full_phase_period_turns"]) == 1, "full phase period")
    require(fraction(contract["free_correction_period_turns"]) == Fraction(1, 8), "free phase period")
    first = integer(contract["tail_first_x"])
    require(first == 65, "unreviewed tail boundary")
    count = maximum - first + 1
    require(contract["full_domain_cardinality"] == maximum
            and contract["tail_cardinality"] == count, "domain cardinality mismatch")
    bits = integer(contract["minimum_classical_statistic_bits"])
    require(bits > 0 and (1 << (bits - 1)) < count <= 1 << bits, "classical bit bound")
    root = integer(proof["ceil_sqrt_maximum"])
    require(root > 0 and (root - 1) ** 2 < maximum <= root ** 2, "invalid ceiling square root")
    low65, low2 = fraction(proof["sqrt65_strict_lower_bound"]), fraction(proof["sqrt2_strict_lower_bound"])
    require(low65 > 0 and low65 ** 2 < first, "invalid tail square-root lower bound")
    require(low2 > 0 and low2 ** 2 < 2, "invalid sqrt(2) lower bound")
    require(proof["last_adjacent_x"] == maximum - 1, "adjacency boundary")
    # Independent direct cross-products. No floating square roots; no generator import.
    left_scale, right_scale = (scale - 1) ** 2, (scale + 1) ** 2
    minimum_margin_integer = left_scale * maximum - right_scale * (maximum - 1)
    if exhaustive:
        minimum_seen = None
        for x in range(1, maximum):
            direct = left_scale * (x + 1) - right_scale * x
            require(direct > 0, f"overlapping ideal intervals at {x}, {x + 1}")
            minimum_seen = direct if minimum_seen is None else min(minimum_seen, direct)
        require(minimum_seen == minimum_margin_integer, "incorrect minimum adjacent margin")
    require(minimum_margin_integer > 0, "nonpositive endpoint margin")
    margin = fraction(proof["minimum_squared_margin"])
    require(margin == Fraction(minimum_margin_integer, scale * scale), "wrong exact squared margin")
    denom_bound = integer(proof["rationalized_denominator_upper_bound"])
    require(denom_bound == 2 * maximum * root, "wrong rationalized denominator bound")
    gap = fraction(proof["uniform_ideal_gap_lower_bound_turns"])
    require(gap > 0 and gap * denom_bound == margin, "wrong uniform gap lower bound")
    require(fraction(proof["gap_in_uint64_turn_units"]) == gap * (1 << 64), "wrong uint64 gap")
    threshold = fraction(proof["strict_separation_threshold_x"])
    require(threshold == Fraction(left_scale, 4 * scale), "wrong exact separation threshold")
    boundary = integer(proof["first_overlapping_adjacent_x"])
    require(boundary - 1 < threshold < boundary, "wrong first overlap boundary")
    inherited = json.loads((COMPETITION / EXPECTED_SOURCES["inherited_separation_receipt"]).read_text())
    require(inherited["domain"] == [1, maximum]
            and inherited["last_domain_pair_strict_gap_numerator"] == minimum_margin_integer
            and inherited["first_overlapping_consecutive_pair"] == [boundary, boundary + 1],
            "inherited separation receipt disagrees")

    expected_models = {
        "exact_real_contract": (Fraction(0), "unconditional_for_retained_exact_contract"),
        "host_two_half_unit_roundings": (Fraction(1, 1 << 64), "direct_source_bound_host_necessary_envelope"),
        "two_uint64_quantizations": (Fraction(1, 1 << 63), "conservative_superset_of_bound_host_envelope"),
        "additional_2^-40_turn_envelope": (Fraction(1, 1 << 40), "conservative_superset_of_bound_host_envelope"),
    }
    require(len(certificate["interval_models"]) == len(expected_models), "interval model count")
    seen = set()
    for model in certificate["interval_models"]:
        name = model["name"]
        require(name in expected_models and name not in seen, "unknown or duplicate interval model")
        seen.add(name)
        radius, status = expected_models[name]
        require(fraction(model["radius_turns"]) == radius and model["bridge_status"] == status,
                "interval radius or applicability changed")
        values = {
            "adjacent_gap_lower_bound_turns": gap - 2 * radius,
            "tail_phase_lower_bound_turns": (1 - epsilon) / root - radius,
            "tail_phase_upper_bound_turns": (1 + epsilon) / low65 + radius,
            "full_period_x1_lower_separation": (1 - epsilon) / root - epsilon - 2 * radius,
            "full_period_x1_upper_separation": 1 - epsilon - (1 + epsilon) / low2 - 2 * radius,
        }
        for key, expected in values.items():
            require(fraction(model[key]) == expected and expected > 0, f"invalid bound: {name}/{key}")
        require(values["tail_phase_upper_bound_turns"] < Fraction(1, 8), "tail wraps modulo an eighth")

    expected_breakers = {
        "double_relative_tolerance": (maximum - 1, scale // 2, "epsilon"),
        "extend_domain_past_separation_boundary": (boundary, scale, "maximum_x"),
    }
    require(len(certificate["hypothesis_breakers"]) == len(expected_breakers), "breaker count")
    seen = set()
    for breaker in certificate["hypothesis_breakers"]:
        name = breaker["name"]
        require(name in expected_breakers and name not in seen, "unknown or duplicate breaker")
        seen.add(name)
        x, trial_scale, changed = expected_breakers[name]
        require(breaker["x_pair"] == [x, x + 1] and breaker["relative_scale"] == trial_scale
                and breaker["changed_hypothesis"] == changed, "breaker hypotheses changed")
        direct = (trial_scale - 1) ** 2 * (x + 1) - (trial_scale + 1) ** 2 * x
        require(fraction(breaker["squared_margin"]) == Fraction(direct, trial_scale ** 2)
                and direct < 0, "breaker intervals do not overlap strictly")
        phase = fraction(breaker["common_accepted_phase_turns"])
        require(phase > 0, "breaker phase must be positive")
        for value in (x, x + 1):
            measured = phase.numerator ** 2 * value * trial_scale ** 2
            lower = (phase.denominator * (trial_scale - 1)) ** 2
            upper = (phase.denominator * (trial_scale + 1)) ** 2
            require(lower <= measured <= upper, "breaker point fails exact phase acceptance")
    exclusions = {
        "quantum_qubit_lower_bound", "Toffoli_or_gate_lower_bound", "optimal_circuit_claim",
        "host_verifier_acceptance_equivalence", "new_competition_score", "Lean_formalized_theorem",
    }
    require(set(certificate["excluded_conclusions"]) == exclusions, "scope exclusions changed")
    return {"adjacent_pairs_checked": maximum - 1 if exhaustive else 1,
            "interval_models_checked": len(expected_models), "exact_overlap_witnesses_checked": 2,
            "full_phase_distinct_inputs": maximum, "distinct_inputs_modulo_eighth_turn": count,
            "minimum_classical_statistic_bits": bits,
            "proof_status": "exact finite arithmetic certificate with written separation/injectivity proof; not Lean"}


def mutation_controls(certificate):
    def bad_source(c):
        c["source_bindings"][0]["sha256"] = "0" * 64

    def bad_root(c):
        c["proof_constants"]["ceil_sqrt_maximum"] -= 1

    def bad_gap(c):
        value = fraction(c["proof_constants"]["uniform_ideal_gap_lower_bound_turns"]) * 2
        c["proof_constants"]["uniform_ideal_gap_lower_bound_turns"] = {
            "numerator": value.numerator, "denominator": value.denominator}

    def bad_bits(c):
        c["contract"]["minimum_classical_statistic_bits"] = 21

    def bad_witness(c):
        c["hypothesis_breakers"][0]["common_accepted_phase_turns"] = {"numerator": 1, "denominator": 2}

    def bad_host_claim(c):
        c["rounding_provenance"]["host_phase_envelope_radius_turns"] = {"numerator": 0, "denominator": 1}

    result = {}
    for label, mutate in (("changed_source", bad_source), ("incorrect_sqrt_enclosure", bad_root),
                          ("inflated_gap", bad_gap), ("false_21_bit_claim", bad_bits),
                          ("invalid_overlap_witness", bad_witness), ("rounding_allowance_erased", bad_host_claim)):
        candidate = copy.deepcopy(certificate)
        mutate(candidate)
        try:
            check(candidate, exhaustive=False)
        except Rejected as error:
            result[label] = {"status": "REJECTED", "reason": str(error)}
        else:
            raise AssertionError(f"Mutation escaped: {label}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=HERE / "separation_certificate.json")
    parser.add_argument("--output", type=Path, default=HERE / "separation_audit.json")
    args = parser.parse_args()
    raw = args.certificate.read_bytes()
    certificate = json.loads(raw)
    result = check(certificate)
    controls = mutation_controls(certificate)
    result = {"status": "PASS_EXACT_SEPARATION_CERTIFICATE",
              "certificate_sha256": hashlib.sha256(raw).hexdigest(),
              "independent_checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "generator_sha256": hashlib.sha256((HERE / "derive_separation.py").read_bytes()).hexdigest(),
              "generator_imported_by_checker": False, "floating_point_used_for_acceptance": False,
              "direct_host_acceptance_equivalence_checked": False,
              "direct_host_necessary_rounding_bridge_bound": True,
              **result, "rejected_mutations": controls}
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
