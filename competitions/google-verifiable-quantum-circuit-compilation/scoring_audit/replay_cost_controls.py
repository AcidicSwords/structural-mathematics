"""Exercise the real inverse verifier with equivalent, differently priced circuits.

This is a scorer sensitivity diagnostic, not an optimized submission. It uses
the complete 22-bit register interface but only x=1..4096, 64 shots per input.
The separate full-budget baseline replay covers all 3,133,452 legal inputs.
"""
from __future__ import annotations

import argparse
from dataclasses import replace
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import time


HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("--circuit", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=HERE / "cost_controls.json")
    args = parser.parse_args()
    data, circuit_path = args.data.resolve(), args.circuit.resolve()
    retained_path = COMPETITION / "leaderboard_run/evidence/priced_portfolio_v6.json"
    retained = json.loads(retained_path.read_text())
    host_path = data / "verifiers/invsqrt/verify_submission_invsqrt.py"
    runtime_path = data / "kickmix/kickmix.so"
    bindings = {
        "host_verifier": (host_path, retained["host_verifier_sha256"]["verifiers/invsqrt/verify_submission_invsqrt.py"]),
        "native_runtime": (runtime_path, retained["kickmix_sha256"]),
        "baseline_circuit": (circuit_path, retained["raw_organizer_results"]["invsqrt"]["circuit_sha256"]),
    }
    for name, (path, expected) in bindings.items():
        if digest(path) != expected:
            raise ValueError(f"Pinned artifact mismatch: {name}")
    sys.path.insert(0, str(runtime_path.parent))
    import kickmix as km

    module_spec = importlib.util.spec_from_file_location("scoring_audit_inverse_host", host_path)
    host = importlib.util.module_from_spec(module_spec)
    sys.modules[module_spec.name] = host
    module_spec.loader.exec_module(host)
    baseline = km.Circuit.from_file(str(circuit_path))
    baseline_hash = host._circuit_sha256(baseline)
    if host._circuit_sha256(km.Circuit(str(baseline))) != baseline_hash:
        raise ValueError("Text round trip changed the baseline circuit")
    candidates = {
        "baseline": baseline,
        "identity_two_ccx": km.Circuit("CCX q0 q1 q2\nCCX q0 q1 q2\n" + str(baseline)),
        "identity_two_cx": km.Circuit("CX q0 q1\nCX q0 q1\n" + str(baseline)),
    }
    for name, circuit in candidates.items():
        assert circuit.num_qubits == baseline.num_qubits == 36
        assert circuit.register_data == baseline.register_data
        if name != "baseline":
            assert len(circuit) == len(baseline) + 2
        expected_delta = 2 if name == "identity_two_ccx" else 0
        assert circuit.operation_statistics().num_toffoli_like == baseline.operation_statistics().num_toffoli_like + expected_delta

    # Common random numbers isolate gate pricing from circuit-hash RNG changes.
    seed = host._initial_seed(baseline_hash, retained["salt"])
    spec = replace(host.ProblemSpecInvSqrt.for_n_p(10), max_x=4096)
    started = datetime.now(timezone.utc).isoformat()
    results = {}
    for name, circuit in candidates.items():
        start = time.monotonic()
        result = host.verify(circuit, spec, seed=seed, salt=retained["salt"],
                             batch_size=host.DEFAULT_BATCH_SIZE, max_workers=2)
        results[name] = {"elapsed_seconds": time.monotonic() - start,
                         "raw_organizer_result": result}
        print(json.dumps({"case": name, "cost": result["score"],
                          "mean_toffolis": result["toffoli_count"],
                          "verified_shots": result["verified_shots"]}), flush=True)
    original = results["baseline"]["raw_organizer_result"]
    charged = results["identity_two_ccx"]["raw_organizer_result"]
    uncharged = results["identity_two_cx"]["raw_organizer_result"]
    for result in (charged, uncharged):
        for key in ("status", "num_qubits", "verified_shots", "t_count", "rotation_count",
                    "rotation_eps", "worst_error_over_tolerance", "worst_x"):
            assert result[key] == original[key], key
    assert charged["toffoli_count"] - original["toffoli_count"] == 2
    assert charged["score"] - original["score"] == 72
    assert uncharged["toffoli_count"] == original["toffoli_count"]
    assert uncharged["score"] == original["score"]
    for name, (path, expected) in bindings.items():
        assert digest(path) == expected, name
    receipt = {
        "status": "PASS_NATIVE_SCORER_SENSITIVITY",
        "started_at_utc": started,
        "finished_at_utc": datetime.now(timezone.utc).isoformat(),
        "script_sha256": digest(Path(__file__)),
        "source_bindings": {name: {"path": str(path), "sha256": expected}
                            for name, (path, expected) in bindings.items()},
        "retained_receipt_sha256": digest(retained_path),
        "input_count": spec.max_x, "shots_per_x": spec.shots_per_x,
        "seed_policy": "Explicit common seed equal to the baseline hash-plus-salt seed; controls do not use their changed hashes for RNG.",
        "scope": "Reduced-input diagnostic through the unchanged native organizer verifier. Not a full competition replay, new optimization, or new portfolio score.",
        "results": results,
        "checks": {
            "phase_and_restoration_pass_all_cases": True,
            "same_qubit_count": 36,
            "two_ccx_mean_toffoli_delta": charged["toffoli_count"] - original["toffoli_count"],
            "two_ccx_component_cost_delta": charged["score"] - original["score"],
            "two_cx_component_cost_delta": uncharged["score"] - original["score"],
            "interpretation": "The cost evaluator responds to charged gates. CNOT-only changes can preserve its cost because CNOTs are outside this cost proxy.",
        },
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "checks": receipt["checks"]}), flush=True)


if __name__ == "__main__":
    main()
