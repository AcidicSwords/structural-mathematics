"""Verify the recorded comparison, not a new native organizer run."""
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def load(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def positive(x):
    if not math.isfinite(x) or x <= 0:
        raise ValueError("invalid measured cost")
    return x


def close(a, b):
    if not math.isclose(a, b, rel_tol=2e-12, abs_tol=1e-12):
        raise ValueError(f"inconsistent receipt: {a} != {b}")


def main():
    receipt = load("leaderboard_run/evidence/full_merit_replay.json")
    current = receipt["ordinary_candidate"]
    previous = receipt["ordinary_previous"]
    for key in ("salt", "reference_costs", "metric_notebook_sha256",
                "host_verifier_sha256", "kickmix_sha256"):
        if current[key] != previous[key]:
            raise ValueError(f"unmatched comparison: {key}")
    for run in (current, previous):
        if run["verification_shot_divisor"] != 1 or run["status"] != "PASS_LOCAL_ORGANIZER_METRIC":
            raise ValueError("not a full local metric receipt")
        ratios = [positive(v) / positive(run["measured_rows"][k]["cost"])
                  for k, v in run["reference_costs"].items()]
        close(math.prod(ratios)**(1/3), run["geometric_mean"])
    ratio = (current["geometric_mean"]/receipt["public_leader"])**3
    for k, row in current["measured_rows"].items():
        close(row["cost"] * ratio, receipt["single_component_cost_caps"][k])
    chem = load("chemistry_research/total_xor_replay.json")
    if chem["source_zip_sha256"] != current["submission_zip_sha256"]:
        raise ValueError("chemistry audit belongs to another portfolio")
    native = chem["runs"]["source_native"]
    close(native["organizer_component"]["score"], current["measured_rows"]["dfthcsos"]["cost"])
    sparse = load("leaderboard_run/evidence/projective_dqi_sparse.json")
    circuit = next(c for c in sparse["circuits"]
                   if c["circuit_sha256"] == current["streamed_depth"]["kmb_sha256"])
    print("Dated full local portfolio:", current["geometric_mean"])
    print("Dated public leader:", receipt["public_leader"], receipt["public_leader_observed_utc"])
    print("Tie caps:", receipt["single_component_cost_caps"])
    print("Bound sparse DQI value failures:", circuit["value_errors_by_weight"])
    print("Bound sparse DQI phase failures:", circuit["phase_errors_among_restored_by_weight"])
    print("Bound native chemistry full XOR windows:",
          sum(native["symbolic_and_native"]["all_target_value_workspace_phase_pass"]), "/ 15")
    print("PASS: retained receipt arithmetic and source binding; no new native score")


if __name__ == "__main__":
    main()
