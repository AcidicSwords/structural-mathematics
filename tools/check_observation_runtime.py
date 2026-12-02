"""Check the opt-in observation runtime without rewriting the historical proof index.

The default gate performs pinned Lean builds, fresh kernel replay, exact runtime
tests, source-bound session proofs, and certified rejection of corrupted tables.
--no-kernel is an explicitly partial development check.  A full PASS additionally
requires a current source-bound extension ledger; CI requires that ledger up front.
"""
import argparse
from datetime import datetime, timezone
import hashlib
from importlib.metadata import version
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from time import perf_counter


ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
MODULE = "SpectralCertificates.Runtime.ObservationTable"
NAMESPACE = "SpectralCertificates.ObservationTable."
SOURCE = "formal/SpectralCertificates/Runtime/ObservationTable.lean"
LEDGER = ROOT / "docs/observation_runtime_ledger.json"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
BASE_THEOREMS = {"run_image", "checked_iff", "digit_bounds", "carrier_complete",
                 "image_representative", "table_sound", "check_sound"}
REQUIRED_FILES = {
    SOURCE, "formal/AuditObservationRuntime.lean", "formal/ReplayObservationTableSuffix.lean",
    "src/observation_runtime.py", "src/verified_observation_runtime.py",
    "tools/check_observation_runtime.py", "tools/replay_observation_table.py",
    "tools/run_observation_batch.py", "tests/verify_observation_runtime.py",
    "tests/verify_observation_session.py", "tests/benchmark_observation_runtime.py",
    "examples/compiler/two_mode_batch.json", ".github/workflows/observation-runtime.yml",
    ".github/actions/install-elan/action.yml",
}
AXIOMS = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$", re.M)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_theorems():
    text = (ROOT / SOURCE).read_text(encoding="utf-8")
    names = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z_][\w']*)", text, re.M)
    if len(names) != len(set(names)) or not BASE_THEOREMS <= set(names):
        raise ValueError("Missing or duplicate public observation-table theorem")
    return {NAMESPACE + name for name in names}


def verify_bindings(files, label):
    if not isinstance(files, dict) or not files:
        raise ValueError(f"{label} must contain nonempty reviewed_files")
    for name, expected in files.items():
        path = ROOT / name
        if Path(name).is_absolute() or not path.resolve().is_relative_to(ROOT):
            raise ValueError(f"{label} contains a path outside the repository")
        if not isinstance(expected, str) or not re.fullmatch(r"[0-9a-f]{64}", expected):
            raise ValueError(f"Invalid SHA256 for {label}: {name}")
        if not path.is_file() or digest(path) != expected:
            raise ValueError(f"Stale {label} source binding: {name}")


def extension_ledger(required, names):
    if not LEDGER.is_file():
        if required:
            raise ValueError("The observation runtime extension ledger is required but missing")
        return None
    ledger = json.loads(LEDGER.read_bytes())
    files = ledger.get("reviewed_files")
    verify_bindings(files, "runtime extension ledger")
    if not REQUIRED_FILES <= files.keys():
        raise ValueError("Runtime ledger omits executable/audit inputs: " + ", ".join(sorted(REQUIRED_FILES - files.keys())))
    records = ledger.get("theorems")
    if not isinstance(records, list) or any(not isinstance(row, dict) for row in records):
        raise ValueError("Runtime ledger requires theorem contract records")
    declarations = [row.get("declaration") for row in records]
    if len(declarations) != len(set(declarations)) or set(declarations) != names:
        raise ValueError("Runtime ledger theorem set differs from the current source")
    for row in records:
        if any(key not in row for key in ("statement", "hypotheses", "scope", "dependencies")):
            raise ValueError("Runtime theorem record lacks its statement/scope review")
        if not row["statement"] or not row["scope"] or not isinstance(row["dependencies"], list):
            raise ValueError("Runtime theorem record contains an empty or malformed review")
    return ledger


def audit_report(transcript, expected):
    if ": error:" in transcript or "sorryAx" in transcript or "declaration uses 'sorry'" in transcript:
        raise ValueError("Runtime audit contains a proof error or an admitted declaration")
    count = re.search(r"^Runtime kernel replay passed for ([1-9][0-9]*) project declarations", transcript, re.M)
    if count is None:
        raise ValueError("Runtime audit did not finish fresh kernel replay")
    records = {}
    for match in AXIOMS.finditer(transcript):
        name, raw = match.groups()
        if name in records:
            raise ValueError(f"Duplicate runtime axiom report: {name}")
        axioms = sorted(word.strip() for word in raw.split(",") if word.strip()) if raw else []
        if set(axioms) - PERMITTED:
            raise ValueError(f"Unexpected runtime axioms for {name}: {axioms}")
        start = re.search(r"^" + re.escape(name) + r"(?=[\s.(])", transcript[:match.start()], re.M)
        if start is None:
            raise ValueError(f"Missing elaborated theorem type for {name}")
        records[name] = {"axioms": axioms, "elaborated_type": transcript[start.start():match.start()].strip()}
    if records.keys() != expected:
        raise ValueError("Runtime audit does not cover exactly the current public theorem set")
    dependencies = {name: [entry.strip() for entry in values.split(",") if entry.strip()]
                    for name, values in re.findall(r"^runtime-deps (\S+) \[([^\]]*)\]$", transcript, re.M)}
    if not expected <= dependencies.keys():
        raise ValueError("Runtime audit omitted public theorem dependency reports")
    for name in expected:
        records[name]["project_dependencies"] = dependencies[name]
    return {"kernel_replayed_project_declarations": int(count[1]), "theorems": records}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log-dir", type=Path, default=ROOT / "check-logs/observation-runtime")
    parser.add_argument("--no-kernel", action="store_true", help="development-only unit checks; always reports PARTIAL")
    parser.add_argument("--require-ledger", action="store_true", help="refuse a missing extension review ledger, as in CI")
    args = parser.parse_args()
    if sys.flags.optimize:
        raise SystemExit("Use Python with assertions enabled for the runtime gate")
    if version("sympy") != "1.14.0":
        raise SystemExit("Install the pinned requirements.txt before running the runtime gate")
    log_dir = args.log_dir.resolve()
    log_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("PYTHONOPTIMIZE", None)
    phases = {}

    def run(label, cmd, cwd=ROOT):
        print(f"Checking {label} ...", flush=True)
        start = perf_counter()
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", errors="replace")
        phases[label] = {"seconds": round(perf_counter() - start, 6), "exit_code": proc.returncode}
        (log_dir / (label + ".log")).write_text(proc.stdout, encoding="utf-8")
        if proc.returncode:
            sys.stderr.write(proc.stdout)
            raise RuntimeError(f"Runtime check failed: {label} (exit {proc.returncode})")
        return proc.stdout

    run("release", [sys.executable, "tools/verify_release.py"])
    # This reads the retained historical transcripts and compares the generated
    # index; it never passes --write or extends the historical theorem catalog.
    run("historical-proof-index", [sys.executable, "tools/proof_index.py"])
    historical = json.loads((ROOT / "docs/workbench_ledger.json").read_bytes())
    if digest(ROOT / "MANIFEST.sha256") != historical["original_manifest_sha256"]:
        raise ValueError("Historical release manifest differs from the reviewed source")
    verify_bindings(historical["reviewed_files"], "historical proof ledger")
    names = source_theorems()
    ledger = extension_ledger(args.require_ledger, names)
    snapshots = {name: digest(ROOT / name) for name in REQUIRED_FILES}
    if ledger:
        snapshots.update(ledger["reviewed_files"])
        snapshots[LEDGER.relative_to(ROOT).as_posix()] = digest(LEDGER)
    snapshots["docs/workbench_ledger.json"] = digest(ROOT / "docs/workbench_ledger.json")
    snapshots["MANIFEST.sha256"] = digest(ROOT / "MANIFEST.sha256")
    kernel = None
    if not args.no_kernel:
        lean_version = run("lean-version", ["lean", "--version"], FORMAL).strip()
        print(lean_version)
        pinned_version = (FORMAL / "lean-toolchain").read_text().strip().rsplit(":v", 1)[-1]
        if not re.search(r"\bversion\s+" + re.escape(pinned_version) + r"(?=[,\s)])", lean_version):
            raise ValueError("Lean executable differs from the pinned toolchain version")
        print(run("lake-version", ["lake", "--version"], FORMAL).strip())
        if not (FORMAL / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
            run("cache-get", ["lake", "exe", "cache", "get"], FORMAL)
        lock = json.loads((FORMAL / "lake-manifest.json").read_bytes())
        for package in lock["packages"]:
            dep = FORMAL / lock["packagesDir"] / package["name"]
            revision = run("revision-" + package["name"], ["git", "rev-parse", "HEAD"], dep).strip()
            dirty = run("tracked-edits-" + package["name"], ["git", "status", "--porcelain", "-uno"], dep)
            if revision != package["rev"] or dirty.strip():
                raise ValueError("Dependency differs from the pinned checkout: " + package["name"])
        run("observation-table-build", ["lake", "build", MODULE], FORMAL)
        transcript = run("observation-table-audit", ["lake", "env", "lean", "AuditObservationRuntime.lean"], FORMAL)
        kernel = audit_report(transcript, names)
    run("runtime-tests", [sys.executable, "tests/verify_observation_runtime.py"])
    command = [sys.executable, "tests/verify_observation_session.py", "--output", str(log_dir / "sessions.json")]
    if not args.no_kernel:
        command.append("--kernel")
    run("session-tests" if args.no_kernel else "session-kernel-tests", command)
    session = json.loads((log_dir / "sessions.json").read_bytes())
    if not args.no_kernel:
        refusals = set(session.get("kernel", {}).get("corruptions_refused", []))
        if not {"transition", "output", "duplicate_code", "out_of_range"} <= refusals:
            raise ValueError("Actual kernel session test omitted a required corrupted-table refusal")
    verify_bindings(snapshots, "runtime gate input snapshot")
    verify_bindings(historical["reviewed_files"], "historical proof ledger")
    result = {"status": "PASS" if kernel and ledger else "PARTIAL",
              "recorded_utc": datetime.now(timezone.utc).isoformat(),
              "kernel_requested": not args.no_kernel, "extension_ledger_checked": ledger is not None,
              "historical_index": "checked and unchanged", "runtime_sources_sha256": snapshots,
              "kernel": kernel, "session_results": session, "phases": phases,
              "scope": "Observation runtime implementation and source-bound finite table soundness; no renderer or universal speedup claim"}
    (log_dir / "summary.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], "kernel_requested": result["kernel_requested"],
                      "extension_ledger_checked": result["extension_ledger_checked"],
                      "summary": str(log_dir / "summary.json")}, indent=2))


if __name__ == "__main__":
    main()
