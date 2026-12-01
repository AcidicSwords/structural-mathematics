"""Replay the five historical source editions in temporary copies on Windows or Linux."""
import argparse
from importlib.metadata import distribution, version
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log-dir", type=Path)
    args = parser.parse_args()
    if sys.flags.optimize:
        raise SystemExit("The supplied reference suites require Python assertions.")
    if args.log_dir:
        args.log_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1", OPENBLAS_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)

    def run(label, path, *arguments, cwd):
        print(f"Checking {label} ...", flush=True)
        proc = subprocess.run([sys.executable, str(path), *map(str, arguments)], cwd=cwd, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", errors="replace")
        if args.log_dir:
            (args.log_dir / f"{label}.log").write_text(proc.stdout, encoding="utf-8")
        if proc.returncode:
            sys.stderr.write(proc.stdout)
            raise SystemExit(f"Historical check failed: {label} (exit {proc.returncode})")
        return proc.stdout

    run("release", ROOT / "tools/verify_release.py", cwd=ROOT)
    packages = {name: version(name) for name in ("numpy", "scipy", "sympy", "mpmath", "z3-solver")}
    print(json.dumps({"python": sys.version.split()[0], "packages": packages}), flush=True)
    with tempfile.TemporaryDirectory(prefix="structural-history-") as temp:
        checkout = Path(temp)
        solver = distribution("z3-solver").locate_file("z3/lib")
        # The archived ctypes loader uses OS library names. Give the wheel's
        # binary those names inside the temporary directory only.
        if sys.platform == "win32":
            dll = solver / "libz3.dll"
            shutil.copyfile(dll, checkout / "z3.dll")
            env["PATH"] = os.pathsep.join([str(checkout), str(solver), env["PATH"]])
        elif sys.platform.startswith("linux"):
            for name in ("libz3.so", "libz3.so.4", "libz3.so.4.13"):
                (checkout / name).symlink_to(solver / "libz3.so")
            env["LD_LIBRARY_PATH"] = os.pathsep.join([str(checkout), env.get("LD_LIBRARY_PATH", "")])
        else:
            raise SystemExit("This historical runner supports Windows and Linux.")

        editions = ["implicit_asymptotic_geometry", "relational_reconstruction", "spectral_certificates",
                    "singular_structure_final_v3", "singular_structure_audit"]
        for edition in editions:
            shutil.copytree(ROOT / "research" / edition, checkout / edition,
                            ignore=shutil.ignore_patterns("__pycache__", ".lake", ".venv"))
        ig, rr, sc, gs, audit = (checkout / name for name in editions)
        run("ig-source-certificates", "src/replay.py", cwd=ig)
        run("ig-stored-smt", "formal/replay_smt.py", cwd=ig)
        run("ig-verification", "tests/verify.py", cwd=ig)
        run("rr-verification", "tests/verify.py", cwd=rr)
        run("sc-verification", "tests/verify.py", cwd=sc)
        run("gs-verification", "python/verify_all.py", cwd=gs)
        findings = json.loads(run("au-findings", "verify_findings.py",
                                 ROOT / "archive/singular_structure_final_v3.zip", cwd=audit))
        print("Historical path-surgery result:", findings["path_surgery"], flush=True)
        print("Historical signed-cost result:", findings["negative_exponent_dual"], flush=True)
    print("PASS. Replayed five historical editions, including the documented counterexamples.")


if __name__ == "__main__":
    main()
