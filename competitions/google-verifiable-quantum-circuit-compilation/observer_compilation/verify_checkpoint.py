"""Check this checkpoint's retained file bindings, not its mathematical truth.

Native reruns and independent algebra checkers have their own commands in the
subdirectory READMEs. This lightweight gate detects later edits to those
programs or receipts before their saved evidence is reused.
"""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    manifest = json.loads((HERE / "checkpoint.json").read_text())
    failures = []
    for name, expected in manifest["file_sha256"].items():
        path = HERE / name
        if not path.is_file():
            failures.append({"path": name, "error": "missing"})
            continue
        with path.open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != expected:
            failures.append({"path": name, "expected": expected, "actual": actual})
    print(json.dumps({"status": "FAIL" if failures else "PASS",
                      "bound_files": len(manifest["file_sha256"]),
                      "failures": failures,
                      "scope": "File preservation only; not proof checking or native replay"}, indent=2))
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
