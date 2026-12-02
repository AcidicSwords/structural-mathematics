"""Bind the recorded benchmark to the packaged source and output circuits.

The host timing experiment is not rerun. Identical source bytes and identical
canonical candidate programs justify carrying its circuit identity through the
KMX-to-KMB packaging step. Timings remain observations from their original run.
"""
from __future__ import annotations

import hashlib
import io
import json
from pathlib import Path
import zipfile

import kickmix as km

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    benchmark_raw = (HERE / "chemistry_differential_benchmark.json").read_bytes()
    benchmark = json.loads(benchmark_raw)
    source_snapshot = (HERE / "provenance/benchmark_source_snapshot.py").read_bytes()
    assert digest(source_snapshot) == benchmark["script_sha256"]
    archive_raw = (ROOT / "reference_inputs/chemistry_source.zip").read_bytes()
    rows = []
    with zipfile.ZipFile(io.BytesIO(archive_raw)) as archive:
        table = archive.read("dfthcsos/submission.npz")
        assert digest(table) == benchmark["table_sha256"]
        for row in benchmark["loaders"]:
            batch = row["batch"]
            original = archive.read(f"dfthcsos/angle_k_{batch}.kmb")
            candidate_path = ROOT / f"outputs/dfthcsos/angle_k_{batch}.kmb"
            candidate = candidate_path.read_bytes()
            c = km.Circuit.from_file(io.BytesIO(candidate), "kmb")
            canonical = io.BytesIO()
            c.to_file(canonical, format="kmx")
            assert digest(original) == row["original_sha256"]
            expected = row.get("optimized_canonical_sha256", row.get("optimized_text_sha256"))
            assert digest(canonical.getvalue()) == expected, batch
            rows.append({"batch": batch, "original_sha256": digest(original),
                         "packaged_candidate_sha256": digest(candidate),
                         "canonical_candidate_sha256": expected})
    assert len(rows) == 15
    result = {"status": "PASS_BENCHMARK_PROGRAM_IDENTITY_TRANSFER",
              "benchmark_rerun": False,
              "benchmark_receipt_sha256": digest(benchmark_raw),
              "recorded_benchmark_source_sha256": digest(source_snapshot),
              "portable_benchmark_source_sha256": digest((HERE / "benchmark_loaders.py").read_bytes()),
              "transfer_checker_sha256": digest(Path(__file__).read_bytes()),
              "source_archive_sha256": digest(archive_raw),
              "table_sha256": digest(table), "loaders": rows,
              "runtime_module_matches_recorded_run": digest(Path(km.__file__).read_bytes()) == benchmark["kickmix_module_sha256"],
              "scope": "The recorded source circuits are byte-identical, and all15packaged KMB candidates canonicalize exactly to the KMX programs used in the benchmark. Original timing values are preserved as historical host observations; no new timings or official verifier results are asserted."}
    (HERE / "benchmark_receipt_transfer.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "loaders": len(rows),
                      "benchmark_rerun": False,
                      "runtime_module_matches_recorded_run": result["runtime_module_matches_recorded_run"]}, indent=2))


if __name__ == "__main__":
    main()
