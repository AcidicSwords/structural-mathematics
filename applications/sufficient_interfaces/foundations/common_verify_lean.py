#!/usr/bin/env python3
"""Rebuild the small logical kernel and record its exact proof audit."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
default_lean = ROOT / "research_push/runtime/lean-4.19.0-linux/bin/lean"
lean_location = os.environ.get("RWLC_LEAN") or shutil.which("lean")
LEAN = Path(lean_location) if lean_location else default_lean
if not LEAN.is_file():
    raise SystemExit("Set RWLC_LEAN to the Lean 4.19.0 executable, or put that version on PATH.")
SOURCE = HERE / "common_Closure.lean"
AUDIT = HERE / "common_check_axioms.lean"

text = SOURCE.read_text()
assert not re.search(r"\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s", text, re.M)
names = re.findall(r"^theorem\s+(\w+)", text, re.M)
version = subprocess.run([str(LEAN), "--version"], check=True, capture_output=True, text=True).stdout.strip()
build = subprocess.run([str(LEAN), "-o", str(SOURCE.with_suffix(".olean")), str(SOURCE)],
                       check=True, capture_output=True, text=True)
env = dict(os.environ, LEAN_PATH=str(HERE) +
           (os.pathsep + os.environ["LEAN_PATH"] if os.environ.get("LEAN_PATH") else ""))
audit = subprocess.run([str(LEAN), str(AUDIT)], check=True, capture_output=True,
                       text=True, env=env)
for name in names:
    assert f"'CommonClosure.{name}' does not depend on any axioms" in audit.stdout

receipt = {
    "lean_version": version,
    "lean_binary_sha256": hashlib.sha256(LEAN.read_bytes()).hexdigest(),
    "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "audit_source_sha256": hashlib.sha256(AUDIT.read_bytes()).hexdigest(),
    "theorem_count": len(names),
    "theorems": names,
    "all_axiom_dependency_lists_empty": True,
    "build_stdout": build.stdout,
    "build_stderr": build.stderr,
    "audit_stdout": audit.stdout,
    "scope": "Logical operator-word transport and exact mod-five counterexamples only; not a formalization of spectral or factoring theorems."
}
(HERE / "common_lean_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"theorems": len(names), "build": "passed", "axioms": "none"}))
