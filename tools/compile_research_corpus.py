"""Construct and replay a source-bound CO.03 capability using the pinned Lean kernel."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
FIXTURE = ROOT / "evidence/corpus"
HORIZON = "SpectralCertificates.ObservableSpan.uniform_future_horizon"
REPLAY_MODULE = "SpectralCertificates.CorpusReplay"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique_fields(pairs):
    fields = {}
    for key, value in pairs:
        if key in fields:
            raise ValueError(f"Repeated capability field: {key}")
        fields[key] = value
    return fields


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_fields)


def wire(value):
    """The numeric wire grammar uses printable ASCII. Lean checks its structure."""
    if not isinstance(value, str) or not value or any(not 32 <= ord(c) <= 126 for c in value):
        raise ValueError("Expected one nonempty line of printable ASCII, without a terminator")
    return value


def read_wire(path):
    return wire(path.read_bytes().decode("ascii"))


def current_interface():
    """Tie provenance to the reviewed, independently stored text and declaration type."""
    ledger = read_json(ROOT / "docs/workbench_ledger.json")
    contract = ledger["written_contracts"]["CO.03"]
    theorem = next(row for row in ledger["declarations"] if row["declaration"] == HORIZON)
    sources = {contract["file"]: contract["sha256"],
               theorem["file"]: ledger["reviewed_files"][theorem["file"]]}
    for name, expected in sources.items():
        if sha((ROOT / name).read_bytes()) != expected:
            raise ValueError(f"Reviewed CO.03 source changed: {name}")
    for module in ("CorpusAdmission", "CorpusReplay"):
        name = f"formal/SpectralCertificates/{module}.lean"
        sources[name] = sha((ROOT / name).read_bytes())
    return {"contract": "CO.03", "declaration": HORIZON,
            "type_sha256": sha(theorem["elaborated_type"].encode("utf-8")),
            "sources": sources}


def envelope(request, rule):
    return {"format": "structural-mathematics.corpus/v1",
            "request_sha256": sha(wire(request).encode("ascii")),
            "rule": wire(rule), "rule_sha256": sha(rule.encode("ascii")),
            "interface": current_interface()}


def check_envelope(request, package):
    if not isinstance(package, dict) or "rule" not in package:
        raise ValueError("Missing serialized corpus rule")
    if package != envelope(request, package["rule"]):
        raise ValueError("Capability differs from its current request or reviewed interface")
    return package["rule"]


def build_replay():
    proc = subprocess.run(["lake", "build", REPLAY_MODULE], cwd=FORMAL, capture_output=True,
                          text=True, encoding="utf-8", errors="replace")
    if proc.returncode:
        raise RuntimeError("Cannot build the Lean replay module:\n" + proc.stdout + proc.stderr)


def lean_literal(text):
    # For printable ASCII, the only escapes needed by these Lean string literals
    # are the double quote and the backslash. Never interpret data as Lean syntax.
    return '"' + wire(text).replace("\\", "\\\\").replace('"', '\\"') + '"'


def run_lean(script):
    return subprocess.run(["lake", "env", "lean", "--stdin"], input=script, cwd=FORMAL,
                          capture_output=True, text=True, encoding="utf-8", errors="strict")


def replay_script(request, rule):
    return f'''import {REPLAY_MODULE}
open {REPLAY_MODULE}
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace CorpusSubmission
def request : String := {lean_literal(request)}
def rule : String := {lean_literal(rule)}
theorem accepted : Accepted request rule := by decide
theorem observation : Conclusion request := replay_sound request rule accepted
theorem characterization : Characterization request rule :=
  replay_characterization request rule accepted
#print axioms observation
#print axioms characterization
end CorpusSubmission
'''


def kernel_replay(request, rule):
    proc = run_lean(replay_script(request, rule))
    transcript = proc.stdout + proc.stderr
    if proc.returncode:
        raise ValueError("Lean rejected the corpus replay:\n" + transcript)
    names = ("observation", "characterization")
    reports = {}
    for name in names:
        declaration = "CorpusSubmission." + name
        match = re.search(r"'" + re.escape(declaration) +
                          r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                          transcript)
        if not match:
            raise RuntimeError(f"Missing axiom report for {declaration}:\n{transcript}")
        axioms = sorted(a.strip() for a in (match[1] or "").split(",") if a.strip())
        if set(axioms) - PERMITTED_AXIOMS:
            raise RuntimeError(f"Unexpected axioms for {declaration}: {axioms}")
        reports[name] = axioms
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    make = sub.add_parser("compile", help="check a rule and export its replayable capability")
    make.add_argument("--source", type=Path, required=True)
    make.add_argument("--rule", type=Path, required=True)
    make.add_argument("--output", type=Path, required=True)
    replay = sub.add_parser("replay", help="check an exported capability against the supplied source")
    replay.add_argument("--source", type=Path, required=True)
    replay.add_argument("--capability", type=Path, required=True)
    args = parser.parse_args()
    request = read_wire(args.source)
    if args.command == "compile":
        package = envelope(request, read_wire(args.rule))
    else:
        package = read_json(args.capability)
    rule = check_envelope(request, package)
    build_replay()
    axioms = kernel_replay(request, rule)
    if args.command == "compile":
        args.output.write_text(json.dumps(package, indent=2, ensure_ascii=True) + "\n",
                               encoding="utf-8", newline="\n")
    print(json.dumps({"checked": ["all-word observation for the requested pair",
                                  "all-pairs equivalence for the parsed detector chart"],
                      "request_sha256": package["request_sha256"], "axioms": axioms}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError) as exc:
        sys.exit(str(exc))
