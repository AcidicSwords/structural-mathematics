"""Check and join fresh local scores, common-seed gate counts and source-bound interval prices."""

import argparse
from hashlib import file_digest
import json
from math import isclose, isfinite, prod
from pathlib import Path


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def sha(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "receipts",
        type=Path,
        help="Directory from replay_portfolio with candidate first and v6 second",
    )
    p.add_argument("candidate_zip", type=Path)
    p.add_argument("previous_zip", type=Path)
    p.add_argument("candidate_pair", type=Path)
    p.add_argument("previous_pair", type=Path)
    p.add_argument("intervals", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--leader", type=float, required=True)
    p.add_argument("--observed-utc", required=True)
    p.add_argument(
        "--native-sample",
        type=Path,
        help="Fresh sample scored with native reaction depth",
    )
    a = p.parse_args()
    if not isfinite(a.leader) or a.leader <= 0:
        p.error("Expected a positive finite leaderboard target")
    sample = read(a.receipts / "reference.json")
    references = {k: v["cost"] for k, v in sample["rows"].items()}
    runs = [read(a.receipts / f"candidate-{i}.json") for i in range(2)]
    if runs[0]["submission_zip_sha256"] == runs[1]["submission_zip_sha256"]:
        raise ValueError("Expected two distinct submitted archives")
    pairs = [read(a.candidate_pair), read(a.previous_pair)]
    for run, pair, archive in zip(
        runs, pairs, [a.candidate_zip, a.previous_zip], strict=True
    ):
        h = sha(archive)
        if (
            run["status"] != "PASS_LOCAL_ORGANIZER_METRIC"
            or h != run["submission_zip_sha256"]
            or h != pair["archive_sha256"]
        ):
            raise ValueError("Missing pass or wrong archive digest")
        if (
            run["verification_shot_divisor"] != 1
            or run["reference_costs"] != references
        ):
            raise ValueError("Reference costs or shot budget differ")
        raw = pair["organizer"]
        if (
            raw["status"] != "PASS"
            or raw["verified_shots"] != 102400
            or raw["value_errors"]
            or raw["phase_errors"]
        ):
            raise ValueError("Expected a full zero-error native comparison")
        if (
            raw["num_qubits"] != 900
            or raw["circuit_sha256"] != run["streamed_depth"]["kmb_sha256"]
            or run["streamed_depth"] != pair["streamed_depth"]
        ):
            raise ValueError("Mismatched physical circuit or diagnostic")
        calculated = prod(
            references[k] / run["measured_rows"][k]["cost"] for k in references
        ) ** (1 / 3)
        if not isclose(calculated, run["geometric_mean"], rel_tol=1e-13):
            raise ValueError("Recomputed geometric mean disagrees with organizer")
    for key in (
        "salt",
        "metric_notebook_sha256",
        "kickmix_sha256",
        "host_verifier_sha256",
    ):
        if runs[0][key] != runs[1][key]:
            raise ValueError(f"Ordinary replay binding differs at {key}")
    for key in (
        "seed",
        "dqi_verifier_sha256",
        "kickmix_sha256",
        "python",
        "numpy",
        "scipy",
    ):
        if pairs[0][key] != pairs[1][key]:
            raise ValueError(f"Paired replay binding differs at {key}")
    new, old = [r["organizer"] for r in pairs]
    if new["repetition_factor"] != old["repetition_factor"]:
        raise ValueError("Different repetition factors")
    delta = {
        k: old["shot_operation_counts"][k] - new["shot_operation_counts"][k]
        for k in ("CCX", "CCZ")
    }
    total = sum(delta.values())
    if delta["CCX"] != 10 * delta["CCZ"] or not isclose(
        total,
        (old["toffoli_count"] - new["toffoli_count"]) * new["verified_shots"],
        abs_tol=1e-4,
    ):
        raise ValueError(
            "Paired saving is not an integral number of eleven-gate scan sites"
        )
    ratio = (runs[0]["geometric_mean"] / a.leader) ** 3
    caps = {k: v["cost"] * ratio for k, v in runs[0]["measured_rows"].items()}
    tcap = caps["dqi"] / new["num_qubits"] ** 2 / new["repetition_factor"]
    intervals = read(a.intervals)
    if intervals["candidate_kmx_sha256"] != pairs[0]["streamed_depth"]["kmx_sha256"]:
        raise ValueError("Cost interval evidence belongs to a different circuit")
    forward = sum(
        intervals["identical_intervals"]["forward_conversion"]["paid_gates"].values()
    )
    result = {
        "status": "VERIFIED_LOCAL_REPLAYS",
        "public_leader": a.leader,
        "public_leader_observed_utc": a.observed_utc,
        "organizer_sample": sample,
        "ordinary_candidate": runs[0],
        "ordinary_previous": runs[1],
        "paired_candidate": pairs[0],
        "paired_previous": pairs[1],
        "same_salt_score_increase": runs[0]["geometric_mean"]
        - runs[1]["geometric_mean"],
        "common_seed_gate_saving": delta,
        "additional_skipped_sites": delta["CCZ"],
        "mean_gate_saving": total / new["verified_shots"],
        "product_ratio_to_tie": ratio,
        "single_component_cost_caps": caps,
        "dqi_mean_gate_cap_at_900_qubits_zero_errors": tcap,
        "extra_mean_saving_needed_from_paired_candidate": new["toffoli_count"] - tcap,
        "additional_saving_required_outside_free_forward_conversion": new[
            "toffoli_count"
        ]
        - tcap
        - forward,
        "native_intervals": intervals,
    }
    if a.native_sample:
        control = read(a.native_sample)
        if {k: v["cost"] for k, v in control["rows"].items()} != references:
            raise ValueError("Native and streaming organizer sample prices differ")
        result["sample_with_native_depth"] = control
    with a.output.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(result, out, indent=2)
        out.write("\n")
    print(result["status"], runs[0]["geometric_mean"], delta)


if __name__ == "__main__":
    main()
