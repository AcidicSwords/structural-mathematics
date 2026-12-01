"""Replay the measured workloads from source and compare their exact retained outcomes."""
import argparse
import json
from math import isclose, isfinite
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory


KERNEL_TIMINGS = {
    "compiler_with_model_and_ground_query_replay", "compiler_with_model_replay_then_all_queries",
    "compiler_model_opening", "from_checked_compiler", "fresh_edited_ground_proof", "altered_basis_kernel_refusal",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def measurement_contract(record):
    counts = record["repetitions"], record["kernel_repetitions"]
    require(all(type(n) is int and n > 0 for n in counts), "Invalid repetition counts")
    require(record["environment"]["sympy"] == "1.14.0", "Unexpected SymPy version")
    require(record["environment"]["lean_toolchain"] == "leanprover/lean4:v4.19.0",
            "Unexpected Lean toolchain")

    def visit(value, path):
        if not isinstance(value, dict):
            return value
        if "samples_ms" in value or "median_ms" in value:
            label = ".".join(path)
            require(set(value) == {"samples_ms", "median_ms"}, f"Incomplete measurement at {label}")
            times = value["samples_ms"]
            use_kernel = "opening_checked_model" in path or path[-1] in KERNEL_TIMINGS
            expected_count = record["kernel_repetitions"] if use_kernel else record["repetitions"]
            require(isinstance(times, list) and len(times) == expected_count,
                    f"Wrong sample count at {label}")
            require(all(type(t) in (int, float) and isfinite(t) and t >= 0 for t in times),
                    f"Invalid sample at {label}")
            require(type(value["median_ms"]) in (int, float)
                    and isclose(value["median_ms"], median(times), rel_tol=0, abs_tol=0.000001),
                    f"Incorrect median at {label}")
            return {"elapsed_milliseconds": True}
        projected = {k: visit(v, path + (k,)) for k, v in value.items()}
        if "compiler_total_ms_per_query" in projected:
            name = path[1]
            query_count = record["observations"][name]["workload"]["queries"]
            average = value["compiler_with_model_replay_then_all_queries"]["median_ms"] / query_count
            require(isclose(value["compiler_total_ms_per_query"], average, rel_tol=0, abs_tol=0.000001),
                    f"Incorrect batch amortization for {name}")
            projected["compiler_total_ms_per_query"] = {"elapsed_milliseconds_per_query": True}
        return projected

    metadata = {"recorded_utc", "environment", "repetitions", "kernel_repetitions"}
    return {k: visit(v, (k,)) for k, v in record.items() if k not in metadata}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--evidence", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    evidence = args.evidence or repo / "evidence/compiler_benchmark.json"
    original_bytes = evidence.read_bytes()
    retained = json.loads(original_bytes)
    expected = measurement_contract(retained)
    query_counts = {v["workload"]["queries"] for v in retained["observations"].values()}
    require(len(query_counts) == 1 and all(type(n) is int and n > 0 for n in query_counts),
            "Retained cases must declare a common positive batch size")
    benchmark = Path(__file__).resolve().with_name("benchmark_verified_compiler.py")
    with TemporaryDirectory(prefix="verify-compiler-benchmark-") as tmp:
        output = Path(tmp) / "benchmark.json"
        subprocess.run([sys.executable, str(benchmark), "--repo", str(repo), "--output", str(output),
                        "--kernel-repetitions", "1", "--repetitions", "1",
                        "--queries", str(next(iter(query_counts)))], cwd=repo, check=True)
        fresh = measurement_contract(json.loads(output.read_bytes()))
    require(fresh.keys() == expected.keys(), "Retained benchmark sections differ from fresh replay")
    for name, value in expected.items():
        require(fresh[name] == value, f"Retained exact data differ from fresh replay in {name}")
    require(evidence.read_bytes() == original_bytes, "Retained evidence changed during replay")
    print("Fresh benchmark replay matches the retained exact workloads, verdicts, and certificate digests.")


if __name__ == "__main__":
    main()

