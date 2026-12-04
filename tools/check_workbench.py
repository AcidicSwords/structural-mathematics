"""Check the preserved release, the successor Lean proofs, and the retained finite fixture."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from importlib.metadata import version

from proof_index import apply_outputs, assemble


ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"


def regressions(run, ledger):
    # Only copy released inputs. The installed toolchains never enter this copy.
    with tempfile.TemporaryDirectory(prefix="structural-math-") as temp:
        checkout = Path(temp)
        for line in (ROOT / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines():
            _, name = line.split("  ", 1)
            dest = checkout / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, dest)
        shutil.copyfile(ROOT / "MANIFEST.sha256", checkout / "MANIFEST.sha256")
        run("regression-inputs", [sys.executable, "tools/verify_release.py"], checkout)
        for suite in ("verify", "verify_geometry", "verify_interfaces", "verify_compression",
                      "benchmark", "benchmark_interfaces", "benchmark_compression"):
            run(suite, [sys.executable, f"tests/{suite}.py"], checkout)
        for suite in ("replay", "replay_interfaces", "replay_compression"):
            run("fresh-" + suite, [sys.executable, f"tools/{suite}.py"], checkout)

        replay_file = checkout / "formal" / "ReplayCompression.lean"
        shutil.copyfile(FORMAL / replay_file.name, replay_file)
        relative_data = Path("evidence/compression_certificates.json")
        original = (ROOT / relative_data).read_text(encoding="utf-8")
        theorem_ranges = {
            r["declaration"].split(".")[-1]: r["lines"]
            for r in ledger["declarations"] if r["file"] == "formal/ReplayCompression.lean"
        }
        # Each changed input must specifically break its corresponding mathematical proof.
        for field, theorem in (("directions", "fixture_directions"), ("inside", "fixture_minimum"),
                               ("hull", "fixture_bases")):
            data = json.loads(original)
            data[8][field].pop()
            (checkout / relative_data).write_text(json.dumps(data), encoding="utf-8")
            run("reject-" + field, ["lake", "env", "lean", str(replay_file)], FORMAL,
                reject_lines=theorem_ranges[theorem])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regressions", action="store_true",
                        help="run the four verification suites, three benchmarks, fresh replays and Lean rejection tests")
    parser.add_argument("--log-dir", type=Path, help="save the complete output for each check")
    args = parser.parse_args()
    if sys.flags.optimize:
        raise SystemExit("Use Python with assertions enabled for the release checks.")
    if version("sympy") != "1.14.0":
        raise SystemExit("Install the project's requirements.txt in this Python environment.")
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("PYTHONOPTIMIZE", None)
    if args.log_dir:
        args.log_dir.mkdir(parents=True, exist_ok=True)

    def run(label, cmd, cwd=ROOT, *, reject_lines=None):
        print(f"Checking {label} ...", flush=True)
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", errors="replace")
        if args.log_dir:
            (args.log_dir / (label + ".log")).write_text(proc.stdout, encoding="utf-8")
        if reject_lines is None:
            passed = proc.returncode == 0
        else:
            locations = re.findall(r"ReplayCompression\.lean:(\d+):\d+: error:", proc.stdout)
            lo, hi = reject_lines
            passed = proc.returncode != 0 and any(lo <= int(line) <= hi for line in locations)
        if not passed:
            sys.stderr.write(proc.stdout)
            raise SystemExit(f"Check failed: {label} (exit {proc.returncode})")
        return proc.stdout

    run("release", [sys.executable, "tools/verify_release.py"])
    ledger = json.loads((ROOT / "docs/workbench_ledger.json").read_text(encoding="utf-8"))
    if hashlib.sha256((ROOT / "MANIFEST.sha256").read_bytes()).hexdigest() != ledger["original_manifest_sha256"]:
        raise ValueError("The preserved release manifest differs from the reviewed handoff.")
    for file, expected in ledger["reviewed_files"].items():
        if hashlib.sha256((ROOT / file).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Statement review is stale for {file}")
    observation = run("observation-example", [sys.executable, "tests/verify_observation.py"])
    retained_observation = json.loads((ROOT / "evidence/observation_results.json").read_text(encoding="utf-8"))
    if json.loads(observation) != retained_observation:
        raise ValueError("The retained observation example differs from independent partition refinement")
    boundary = run("conditional-boundary", [sys.executable, "tests/verify_conditional_boundary.py"])
    retained_boundary = json.loads((ROOT / "evidence/conditional_boundary.json").read_text(encoding="utf-8"))
    if json.loads(boundary) != retained_boundary:
        raise ValueError("Conditional boundary replay differs from the reviewed evidence")
    probes = run("integral-probes", [sys.executable, "tests/verify_integral_probes.py"])
    retained_probes = json.loads((ROOT / "evidence/integral_probes.json").read_text(encoding="utf-8"))
    if json.loads(probes) != retained_probes:
        raise ValueError("Prime-field measurements differ from independent elimination")
    five = run("five-row-probes", [sys.executable, "tests/verify_five_row_probes.py"])
    if json.loads(five) != json.loads((ROOT / "evidence/five_row_probes.json").read_text(encoding="utf-8")):
        raise ValueError("Five-coordinate measurements differ from the retained symbolic and finite checks")
    run("finite-li-examples", [sys.executable, "tests/verify_finite_li.py"])
    run("scientific-examples", [sys.executable, "tests/verify_scientific_transfers.py"])
    research = run("research-calculus", [sys.executable, "tests/verify_research_calculus.py"])
    # The successful unittest runner prints progress before its final JSON summary.
    research_summary = json.loads(research[research.index('{'):])
    retained_research = json.loads((ROOT / "evidence/research_calculus_results.json").read_text(encoding="utf-8"))
    if research_summary != retained_research:
        raise ValueError("The retained research-calculus evidence differs from the exact finite tests")
    print(f"Python {sys.version.split()[0]}, SymPy {version('sympy')}")
    print(run("lean-version", ["lean", "--version"], FORMAL).strip())
    print(run("lake-version", ["lake", "--version"], FORMAL).strip())
    if not (FORMAL / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        run("cache-get", ["lake", "exe", "cache", "get"], FORMAL)
    lock = json.loads((FORMAL / "lake-manifest.json").read_text(encoding="utf-8"))
    for pkg in lock["packages"]:
        dep = FORMAL / lock["packagesDir"] / pkg["name"]
        rev = run("revision-" + pkg["name"], ["git", "rev-parse", "HEAD"], dep).strip()
        dirty = run("tracked-edits-" + pkg["name"], ["git", "status", "--porcelain", "-uno"], dep)
        if rev != pkg["rev"] or dirty.strip():
            raise ValueError(f"Dependency differs from the pinned checkout: {pkg['name']}")

    run("preflight-lean", [sys.executable, "tools/preflight.py", "--lean"])
    run("workbench-build", ["lake", "build", "SpectralCertificates.Workbench"], FORMAL)
    audit = run("axioms-and-kernel", ["lake", "env", "lean", "Audit.lean"], FORMAL)
    replay = run("lean-fixture", ["lake", "env", "lean", "ReplayCompression.lean"], FORMAL)
    apply_outputs(assemble(audit, replay))
    run("corpus-admission", [sys.executable, "tests/verify_corpus_admission.py"])
    run("research-macros", [sys.executable, "tests/verify_research_macros.py"])
    run("research-plan", [sys.executable, "tests/verify_research_plan_certificate.py"])
    run("finite-field-probes", [sys.executable, "tests/verify_finite_field_probes.py"])
    run("compiler-reference", [sys.executable, "tests/verify_compiler_reference.py"])
    run("compiler-rejections", [sys.executable, "tests/verify_compiler_rejections.py"])
    run("compiler-integration", [sys.executable, "tests/verify_compiler_integration.py"])
    count = len(ledger["declarations"])
    if args.regressions:
        run("compiler-benchmark", [sys.executable, "tests/verify_compiler_benchmark.py"])
        regressions(run, ledger)
    print(f"PASS. Audited {count} named theorems, including the source-bound finite fixture.")


if __name__ == "__main__":
    main()
