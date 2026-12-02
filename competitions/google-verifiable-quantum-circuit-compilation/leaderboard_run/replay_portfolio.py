"""Replay a competition ZIP and the organizer sample with the official Kaggle metric.

Requires Linux, the downloaded competition data and official metric notebook,
and pandas, NumPy and SciPy. The notebook is executed as Python code.
"""
import argparse
from contextlib import chdir
import hashlib
import json
from pathlib import Path, PurePosixPath
import sys
from tempfile import TemporaryDirectory
from types import ModuleType
from zipfile import ZipFile

import pandas as pd


BENCHMARKS = ("invsqrt", "dqi", "dfthcsos")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unpack(submission, dest):
    with ZipFile(submission) as archive:
        seen = set()
        for item in archive.infolist():
            name = PurePosixPath(item.filename)
            if name.is_absolute() or ".." in name.parts or "\\" in item.filename or name in seen:
                raise ValueError(f"Invalid or repeated ZIP member {item.filename!r}")
            seen.add(name)
        archive.extractall(dest)


def replay(data, notebook, submission, salt):
    # Resolve paths before entering the isolated working directories used by Kaggle's scorer.
    data, notebook, submission = (path.resolve(strict=True) for path in (data, notebook, submission))
    sys.path[:0] = [str(data / "kickmix"), str(data / "verifiers")]
    import kickmix

    if Path(kickmix.__file__).resolve() != data / "kickmix" / "kickmix.so":
        raise RuntimeError("Replay requires the organizer's downloaded Kickmix binary")
    metric = ModuleType("kaggle_quantum_metric")
    cells = json.loads(notebook.read_text(encoding="utf-8"))["cells"]
    for cell in cells:
        if cell["cell_type"] == "code":
            exec(compile("".join(cell["source"]), str(notebook), "exec"), metric.__dict__)

    with TemporaryDirectory(prefix="quantum-portfolio-") as tmp:
        work = Path(tmp)
        candidate = work / "candidate"
        unpack(submission, candidate)
        metric.EVAL_INPUTS_DIR = work
        solution = pd.DataFrame({"row_id": BENCHMARKS, "benchmark": BENCHMARKS,
                                 "seed_salt": salt, "Usage": "Public", "baseline_cost": 1.0})
        solution_path = work / "solution.csv"
        solution.to_csv(solution_path, index=False)
        (work / "metadata.json").write_text('{"Hyperparameters":{"verification_shot_divisor":1}}')

        def evaluate(name, circuits):
            directory = work / name
            directory.mkdir()
            with chdir(directory):
                metric.generate_standard_submission(str(circuits))
                measured = pd.read_csv("submission.csv").set_index("row_id")
                if not measured.index.is_unique or set(measured.index) != set(BENCHMARKS):
                    raise ValueError("The organizer metric did not return one row per benchmark")
                return measured.loc[list(BENCHMARKS)]

        reference = evaluate("reference-run", data / "sample_submission")
        solution["baseline_cost"] = solution["row_id"].map(reference["cost"])
        solution.to_csv(solution_path, index=False)
        measured = evaluate("candidate-run", candidate)
        score, details = metric.score(solution, measured.reset_index(), "row_id")

    return {
        "status": "PASS_LOCAL_ORGANIZER_METRIC",
        "salt": salt,
        "verification_shot_divisor": 1,
        "submission_zip_sha256": digest(submission),
        "metric_notebook_sha256": digest(notebook),
        "kickmix_sha256": digest(Path(kickmix.__file__)),
        "host_verifier_sha256": {p.relative_to(data).as_posix(): digest(p)
                                for p in sorted((data / "verifiers").rglob("*.py"))},
        "reference_costs": reference["cost"].to_dict(),
        "benchmarks": details,
        "geometric_mean": score,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path, help="Competition-format ZIP")
    parser.add_argument("--data", type=Path, required=True, help="Unpacked organizer data")
    parser.add_argument("--metric", type=Path, required=True, help="Official metric .ipynb downloaded from Kaggle")
    parser.add_argument("--salt", default="structural-mathematics-local-replay-2026-12-02")
    args = parser.parse_args()
    if len(args.salt) < 32:
        parser.error("The organizer metric requires at least 32 characters in the local salt")
    print(json.dumps(replay(args.data, args.metric, args.submission, args.salt), indent=2))


if __name__ == "__main__":
    main()
