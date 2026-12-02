"""Verify the pinned NetworkX application, with optional Lean kernel replay.

Install applications/networkx_laplacian/requirements.txt and the prepared
NetworkX checkout in editable mode before running this gate. No benchmarks run.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from applications.networkx_laplacian.prepare import DEFAULT_WORKSPACE

APP = ROOT / "applications/networkx_laplacian"
FORMAL = ROOT / "formal"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bound_files(contract):
    bindings = contract.get("file_bindings")
    if not isinstance(bindings, dict) or not bindings:
        raise ValueError("contract.file_bindings must be a nonempty path-to-SHA256 map")
    actual = {}
    for relative, expected in sorted(bindings.items()):
        path = (ROOT / relative).resolve()
        if Path(relative).is_absolute() or not path.is_relative_to(ROOT):
            raise ValueError(f"Binding must stay within the repository: {relative}")
        if not isinstance(expected, str) or len(expected) != 64:
            raise ValueError(f"Invalid SHA256 binding: {relative}")
        actual[relative] = sha256(path)
        if actual[relative] != expected:
            raise ValueError(f"Stale source binding: {relative}")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=DEFAULT_WORKSPACE)
    parser.add_argument("--lean", action="store_true", help="build and replay the exact identity in Lean")
    parser.add_argument(
        "--output", type=Path, default=ROOT / "verification/networkx-laplacian/result.json"
    )
    args = parser.parse_args()
    output = args.output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    source = args.workspace.resolve() / "networkx"
    env = dict(
        os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1",
        PYTEST_DISABLE_PLUGIN_AUTOLOAD="1", NETWORKX_SOURCE_DIR=str(source),
        PYTHONPATH=str(source),
    )
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTEST_ADDOPTS", None)
    for key in list(env):
        if key.startswith(("NETWORKX_BACKEND_PRIORITY", "NETWORKX_AUTOMATIC_BACKENDS", "NETWORKX_TEST_BACKEND")):
            env.pop(key)
    result = {
        "schema": 1, "status": "FAIL", "lean_requested": args.lean,
        "kernel_checked": False, "checks": [],
        "networkx_backend": "networkx", "backend_overrides_cleared": True,
    }

    def record(name):
        log = output.parent / f"{name}.log"
        step = {"name": name, "passed": False, "log": log.name}
        result["checks"].append(step)
        print(f"Checking {name} ...", flush=True)
        return step, log

    def run(name, command, *, cwd=ROOT, test_count=None, marker=None):
        step, log = record(name)
        if test_count is not None:
            report = output.parent / f"{name}.xml"
            command = [*command, "--junitxml", str(report)]
        try:
            with log.open("w", encoding="utf-8") as stream:
                proc = subprocess.run(
                    command, cwd=cwd, env=env, stdout=stream,
                    stderr=subprocess.STDOUT, timeout=1200,
                )
            step["returncode"] = proc.returncode
            if proc.returncode:
                raise RuntimeError(f"{name} exited {proc.returncode}; see {log}")
            if marker and marker not in log.read_text(encoding="utf-8", errors="replace"):
                raise RuntimeError(f"{name} did not report successful kernel replay")
            if test_count is not None:
                cases = ET.parse(report).getroot().findall(".//testcase")
                step["tests"] = len(cases)
                if len(cases) != test_count or any(
                    case.find(tag) is not None
                    for case in cases for tag in ("failure", "error", "skipped")
                ):
                    raise RuntimeError(f"{name} must pass all {test_count} pinned cases without skips")
            step["passed"] = True
        except Exception as exc:
            with log.open("a", encoding="utf-8") as stream:
                stream.write(f"\nGate failure: {exc}\n")
            raise

    try:
        if sys.flags.optimize:
            raise ValueError("Run Python with assertions enabled")
        step, log = record("file-bindings")
        try:
            contract_path = APP / "contract.json"
            contract = json.loads(contract_path.read_text(encoding="utf-8"))
            result["contract_sha256"] = sha256(contract_path)
            result["file_bindings"] = bound_files(contract)
            log.write_text(json.dumps(result["file_bindings"], indent=2, sort_keys=True) + "\n")
            step["passed"] = True
        except Exception as exc:
            log.write_text(f"Source binding failure: {exc}\n", encoding="utf-8")
            raise
        run("release", [sys.executable, str(ROOT / "tools/verify_release.py")])
        run("prepare", [sys.executable, str(APP / "prepare.py"), "--workspace", str(args.workspace.resolve())])
        provenance = json.loads((APP / "provenance.json").read_text(encoding="utf-8"))
        upstream, dataset = provenance["networkx"], provenance["netscience"]
        result["source_binding"] = {
            "networkx_commit": upstream["commit"],
            "original_source_sha256": upstream["original_sha256"],
            "patched_source_sha256": upstream["patched_sha256"],
            "patch_sha256": upstream["patch_sha256"],
            "dataset_archive_sha256": dataset["archive_sha256"],
            "dataset_matrix_sha256": dataset["matrix_sha256"],
        }
        run(
            "upstream-tests",
            [sys.executable, "-m", "pytest", "networkx/algorithms/centrality/tests/test_laplacian_centrality.py", "-q"],
            cwd=source, test_count=75,
        )
        run(
            "exact-oracle",
            [sys.executable, "-m", "pytest", str(APP / "tests/test_exact_oracle.py"), "-q"],
            test_count=101,
        )
        if args.lean:
            run("lean-build", ["lake", "build", "SpectralCertificates.Applications.LaplacianEnergy"], cwd=FORMAL)
            run(
                "kernel-replay", ["lake", "env", "lean", "AuditLaplacianEnergy.lean"],
                cwd=FORMAL, marker="Laplacian energy kernel replay passed for ",
            )
        if sha256(contract_path) != result["contract_sha256"]:
            raise ValueError("The contract changed while verification was running")
        bound_files(contract)
        for item in [upstream, *upstream["companion_files"]]:
            if sha256(source / item["path"]) != item["patched_sha256"]:
                raise ValueError(f'NetworkX source changed during verification: {item["path"]}')
        result["kernel_checked"] = args.lean
        result["status"] = "PASS"
    except Exception as exc:
        result["error"] = f"{type(exc).__name__}: {exc}"
        print(result["error"], file=sys.stderr)
    finally:
        output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    scope = "with kernel replay" if result["kernel_checked"] else "without kernel replay"
    print(f'{result["status"]} ({scope}). Results: {output}')
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
