"""Construct or replay a checked model, execute its reduced action word, and prove the output."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.observation_compiler import Budget, Refused, Unresolved, coefficient, compile_source, natural
from tools.compile_observation import load_bytes, save_json


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def residue(v, prime, modulus):
    x = coefficient(v, prime)
    return int(x.p) * pow(int(x.q), -1, modulus) % modulus


def row_times(row, matrix, width, modulus):
    return tuple(sum(x * matrix[i][j] for i, x in enumerate(row)) % modulus for j in range(width))


class ReducedArithmetic:
    """Arithmetic on an already validated matrix certificate, used for retained queries."""

    def __init__(self, certificate):
        source = certificate["source"]
        self.prime, self.precision = source["prime"], source["precision"]
        self.modulus = self.prime ** self.precision
        self.dimension, self.outputs, self.rank = source["dimension"], source["outputs"], certificate["rank"]
        def convert(matrix):
            return tuple(tuple(residue(x, self.prime, self.modulus) for x in row) for row in matrix)
        self.basis = convert(certificate["basis"])
        self.steps = tuple(convert(A) for A in certificate["reduced_actions"])
        self.output = convert(certificate["reduced_output"])
        chart = certificate["smith"]
        self.right = convert(chart["right"])
        self.left = convert(chart["left"])
        self.scales = tuple(self.prime ** min(self.precision, e) for e in chart["exponents"])
        self.sizes = tuple(self.modulus // d for d in self.scales)

    def state_from_code(self, code):
        if (not isinstance(code, list) or len(code) != self.rank or any(
            type(t) is not int or not 0 <= t < size for t, size in zip(code, self.sizes)
        )):
            raise Refused("Smith coordinates are outside the attained precision carrier")
        full = tuple(code) + (0,) * (self.dimension - self.rank)
        return list(row_times(full, self.left, self.dimension, self.modulus))

    def code(self, vector):
        diagonal = row_times(vector, self.right, self.rank, self.modulus)
        if any(x % scale for x, scale in zip(diagonal, self.scales)):
            raise ArithmeticError("A reduced step left the certified image lattice")
        return [x // scale for x, scale in zip(diagonal, self.scales)]

    def execute(self, state, word):
        if not isinstance(state, list) or len(state) != self.dimension:
            raise Refused("State has the wrong number of coordinates")
        if not isinstance(word, list) or any(type(a) is not int or not 0 <= a < len(self.steps)
                                           for a in word):
            raise Refused("Word contains an action outside the declared alphabet")
        x = tuple(residue(v, self.prime, self.modulus) for v in state)
        z = row_times(x, self.basis, self.rank, self.modulus)
        first = self.code(z)
        for a in word:
            z = row_times(z, self.steps[a], self.rank, self.modulus)
        return {"initial_code": first, "final_code": self.code(z),
                "output": list(row_times(z, self.output, self.outputs, self.modulus))}


def verify(source_path, certificate_path, query_path=None):
    args = [sys.executable, str(ROOT / "tools/replay_compiler.py"), "--source", str(source_path),
            "--certificate", str(certificate_path)]
    paths = {"source_sha256": source_path, "certificate_sha256": certificate_path}
    if query_path is not None:
        args.extend(("--query", str(query_path)))
        paths["query_sha256"] = query_path
    proc = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    if proc.returncode == 3:
        raise Unresolved("Compiler replay reached a resource limit: " + proc.stdout + proc.stderr)
    if proc.returncode == 2:
        raise Refused("Compiler replay did not certify the supplied data: " + proc.stdout + proc.stderr)
    if proc.returncode:
        raise RuntimeError("Compiler replay failed to run: " + proc.stdout + proc.stderr)
    report = json.loads(proc.stdout)
    if report.get("status") != "verified" or any(report.get(name) != sha(path.read_bytes())
                                                 for name, path in paths.items()):
        raise ValueError("Replay report does not bind the actual input snapshots")
    return report


def run(source_bytes, certificate_bytes=None, *, state=None, code=None, word=None, budget=None):
    source = load_bytes(source_bytes)
    if word is None:
        word = []
    if certificate_bytes is None:
        certificate = compile_source(source, budget)
        certificate_bytes = (json.dumps(certificate, indent=2, allow_nan=False) + "\n").encode("utf-8")
    else:
        certificate = load_bytes(certificate_bytes)
        if not isinstance(certificate, dict) or certificate.get("source") != source:
            raise Refused("The independent source differs from the certificate")
    # Certificate data must be checked before they control reduced arithmetic.
    with tempfile.TemporaryDirectory(prefix="structural-compiler-") as tmp:
        directory = Path(tmp)
        sp, cp, qp = (directory / name for name in ("source.json", "certificate.json", "query.json"))
        sp.write_bytes(source_bytes)
        cp.write_bytes(certificate_bytes)
        verified = verify(sp, cp)
        model = ReducedArithmetic(certificate)
        if code is not None:
            if state is not None:
                raise Refused("Supply one initial state or one attained code")
            state = model.state_from_code(code)
        if state is None:
            state = [0] * model.dimension
        selected = model.execute(state, word)
        if code is not None:
            # The kernel must verify the caller's original compact coordinates as submitted.
            selected["initial_code"] = code
        save_json(qp, {"state": state, "word": word, "output": selected["output"],
                       "initial_code": selected["initial_code"], "final_code": selected["final_code"]})
        query_report = verify(sp, cp, qp)
    return {"status": "verified", "source_sha256": verified["source_sha256"],
            "certificate_sha256": verified["certificate_sha256"], "query_sha256": query_report["query_sha256"],
            "prime": model.prime, "precision": model.precision, "rank": model.rank,
            "smith_exponents": certificate["smith"]["exponents"], "mode_sizes": list(model.sizes),
            "attained_states": model.prime**sum(max(model.precision-e, 0) for e in certificate["smith"]["exponents"]),
            "observation": "all chronological action words, all initial states, at the declared precision",
            "uncertainty": source["uncertainty"],
            "uncertainty_generators": len(certificate["alphabet"]["generators"]) if certificate["alphabet"] else 0,
            "word": word, **selected}, certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--certificate", type=Path, help="replay a previously constructed certificate")
    parser.add_argument("--export", type=Path, help="save the successfully checked certificate")
    initial = parser.add_mutually_exclusive_group()
    initial.add_argument("--state", help="JSON array of prime-integral coefficients")
    initial.add_argument("--code", help="JSON array of compact Smith coordinates")
    parser.add_argument("--word", default="[]", help="JSON array of chronological action indices")
    parser.add_argument("--budget", type=int, default=2_000_000)
    args = parser.parse_args()
    if args.export and args.export.resolve() in {p.resolve() for p in (args.source, args.certificate) if p}:
        parser.error("Choose an export path separate from the input files")
    try:
        word = load_bytes(args.word)
        if not isinstance(word, list):
            raise Refused("Word must be a JSON array of action indices")
        budget = Budget(natural(args.budget, "budget"))
        state = load_bytes(args.state) if args.state is not None else None
        code = load_bytes(args.code) if args.code is not None else None
        if ((args.state is not None and not isinstance(state, list))
                or (args.code is not None and not isinstance(code, list))):
            raise Refused("The supplied initial state or compact coordinates must be a JSON array")
        report, cert = run(args.source.read_bytes(), args.certificate.read_bytes() if args.certificate else None,
                           state=state, code=code, word=word, budget=budget)
        if args.export:
            save_json(args.export, cert)
        print(json.dumps(report, indent=2, ensure_ascii=True))
    except Unresolved as err:
        print(json.dumps({"status": "unresolved", "reason": str(err)}))
        return 3
    except (ValueError, OSError) as err:
        print(json.dumps({"status": "refused", "reason": str(err)}))
        return 2
    except RuntimeError as err:
        print(json.dumps({"status": "error", "reason": str(err)}))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
