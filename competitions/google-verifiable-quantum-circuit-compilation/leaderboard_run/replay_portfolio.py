"""Replay a competition ZIP and the organizer sample with the official Kaggle metric.

Requires Linux, the downloaded competition data and official metric notebook,
and pandas, NumPy and SciPy. The notebook is executed as Python code.
"""

import argparse
from collections import Counter
from contextlib import chdir, contextmanager, nullcontext
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import ModuleType
from zipfile import ZipFile

import pandas as pd


BENCHMARKS = ("invsqrt", "dqi", "dfthcsos")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


@contextmanager
def disk_dqi_digest(source, work, streamer=None):
    """Bind low-memory canonical hashing and optional final depth to the live native circuit."""
    from dqi import verify_submission_dqi as host
    import kickmix

    if not source.is_file():
        raise ValueError("The disk digest check requires a canonical dqi.kmb input")
    input_digest = digest(source)
    original = host._circuit_sha256
    native_depth = kickmix.Circuit.reaction_depth
    seen = []
    observed = {}

    def canonical(circuit):
        with TemporaryDirectory(dir=work) as tmp:
            path = Path(tmp) / "canonical.kmb"
            circuit.to_file(str(path), format="kmb")
            return digest(path)

    # Both organizer hash paths execute on the same small native circuit every time.
    small = kickmix.Circuit.from_file(source.parent / "invsqrt.kmb")
    if canonical(small) != original(small):
        raise ValueError("In-memory and on-disk native serialization disagree")
    del small

    def bound(circuit):
        value = canonical(circuit)
        if value != input_digest:
            raise ValueError(
                "The DQI canonical serialization differs from the submitted bytes"
            )
        seen.append(value)
        observed["circuit"] = circuit
        return value

    def scan(circuit, text):
        counts = json.loads(
            subprocess.check_output(
                [
                    str(streamer),
                    "--canonical-kmx",
                    str(text),
                    str(circuit.num_qubits),
                    str(circuit.num_bits),
                ],
                text=True,
            )
        )
        grouped = Counter()
        for name, count in counts["operation_counts"].items():
            grouped[name.removesuffix("_IF")] += count
        if counts["num_operations"] != len(circuit) or dict(grouped) != dict(
            circuit.operation_statistics()
        ):
            raise ValueError("Stream scan differs from native operation counts")
        return counts

    def depth(circuit):
        if circuit is not observed.get("circuit"):
            return native_depth(circuit)
        if sys._getframe(1).f_code is not host.verify.__code__:
            raise ValueError("Unexpected DQI depth consumer")
        with TemporaryDirectory(dir=work) as tmp:
            text = Path(tmp) / "native.kmx"
            circuit.to_file(str(text), format="kmx")
            # Test the exact streamer against native depth on slices of this same submission.
            size = text.stat().st_size
            with text.open("rb") as src:
                for i in range(6):
                    src.seek(size * i // 6)
                    if i:
                        src.readline()
                    fragment = kickmix.Circuit(
                        b"".join(src.readline() for _ in range(8192)).decode("ascii")
                    )
                    probe = Path(tmp) / "probe.kmx"
                    fragment.to_file(str(probe), format="kmx")
                    if scan(fragment, probe)["reaction_depth"] != native_depth(
                        fragment
                    ):
                        raise ValueError(
                            "Native versus streamed reaction depth differs"
                        )
            complete = scan(circuit, text)
            observed["depth"] = {
                "kmb_sha256": input_digest,
                "kmx_sha256": digest(text),
                "streamer_sha256": digest(Path(streamer)),
                "native_slice_checks": 6,
                "reaction_depth": complete["reaction_depth"],
                "operations_scanned": complete["num_operations"],
            }
        return complete["reaction_depth"]

    host._circuit_sha256 = bound
    if streamer is not None:
        # This reviewed host version consumes this diagnostic only in the final result dictionary.
        if (
            digest(Path(host.__file__))
            != "f14274bc0943fb9769ddb01131be6063191a15009fe1caf1d4bdd9fd25194e65"
        ):
            host._circuit_sha256 = original
            raise ValueError("Unreviewed DQI host source")
        kickmix.Circuit.reaction_depth = depth
    try:
        yield observed
        if seen != [input_digest]:
            raise RuntimeError("Expected one DQI canonical hash from the organizer")
        if streamer is not None and "depth" not in observed:
            raise RuntimeError(
                "Missing fresh reaction-depth scan for the submitted DQI"
            )
    finally:
        host._circuit_sha256 = original
        kickmix.Circuit.reaction_depth = native_depth
        observed.pop("circuit", None)


def unpack(submission, dest):
    with ZipFile(submission) as archive:
        seen = set()
        for item in archive.infolist():
            name = PurePosixPath(item.filename)
            if (
                name.is_absolute()
                or ".." in name.parts
                or "\\" in item.filename
                or name in seen
            ):
                raise ValueError(f"Invalid or repeated ZIP member {item.filename!r}")
            seen.add(name)
        archive.extractall(dest)


def replay_many(
    data, notebook, submissions, salt, receipts=None, disk_hash=False, streamer=None
):
    # Resolve paths before entering the isolated working directories used by Kaggle's scorer.
    data, notebook = (path.resolve(strict=True) for path in (data, notebook))
    submissions = [path.resolve(strict=True) for path in submissions]
    if receipts is not None:
        receipts = receipts.resolve()
        receipts.mkdir(exist_ok=False)

    def now():
        return datetime.now(timezone.utc).isoformat()

    def save(name, result):
        if receipts is not None:
            with (receipts / name).open("x", encoding="utf-8") as stream:
                json.dump(result, stream, indent=2)
                stream.write("\n")

    started = now()
    sys.path[:0] = [str(data / "kickmix"), str(data / "verifiers")]
    import kickmix

    if Path(kickmix.__file__).resolve() != data / "kickmix" / "kickmix.so":
        raise RuntimeError("Replay requires the organizer's downloaded Kickmix binary")
    metric = ModuleType("kaggle_quantum_metric")
    cells = json.loads(notebook.read_text(encoding="utf-8"))["cells"]
    for cell in cells:
        if cell["cell_type"] == "code":
            exec(
                compile("".join(cell["source"]), str(notebook), "exec"), metric.__dict__
            )

    with TemporaryDirectory(prefix="quantum-portfolio-") as tmp:
        work = Path(tmp)
        metric.EVAL_INPUTS_DIR = work
        solution = pd.DataFrame(
            {
                "row_id": BENCHMARKS,
                "benchmark": BENCHMARKS,
                "seed_salt": salt,
                "Usage": "Public",
                "baseline_cost": 1.0,
            }
        )
        solution_path = work / "solution.csv"
        solution.to_csv(solution_path, index=False)
        (work / "metadata.json").write_text(
            '{"Hyperparameters":{"verification_shot_divisor":1}}'
        )

        def evaluate(name, circuits):
            directory = work / name
            directory.mkdir()
            hash_context = (
                disk_dqi_digest(circuits / "dqi.kmb", work, streamer)
                if disk_hash
                else nullcontext()
            )
            with chdir(directory), hash_context as metadata:
                metric.generate_standard_submission(str(circuits))
                measured = pd.read_csv("submission.csv").set_index("row_id")
                if not measured.index.is_unique or set(measured.index) != set(
                    BENCHMARKS
                ):
                    raise ValueError(
                        "The organizer metric did not return one row per benchmark"
                    )
                return measured.loc[list(BENCHMARKS)], (metadata or {}).get("depth")

        reference, reference_depth = evaluate(
            "reference-run", data / "sample_submission"
        )
        save(
            "reference.json",
            {
                "started_utc": started,
                "finished_utc": now(),
                "rows": reference.to_dict(orient="index"),
                "streamed_depth": reference_depth,
            },
        )
        solution["baseline_cost"] = solution["row_id"].map(reference["cost"])
        solution.to_csv(solution_path, index=False)
        results = []
        for i, submission in enumerate(submissions):
            begin = now()
            with TemporaryDirectory(dir=work) as extraction:
                candidate = Path(extraction)
                unpack(submission, candidate)
                measured, depth_receipt = evaluate(f"candidate-run-{i}", candidate)
                score, details = metric.score(
                    solution, measured.reset_index(), "row_id"
                )
            result = {
                "status": "PASS_LOCAL_ORGANIZER_METRIC",
                "started_utc": begin,
                "finished_utc": now(),
                "python": platform.python_version(),
                "pandas": pd.__version__,
                "salt": salt,
                "verification_shot_divisor": 1,
                "filename": submission.name,
                "canonical_dqi_digest_method": "SDK serialization to disk, matched to submitted KMB"
                if disk_hash
                else "organizer in-memory serialization",
                "submission_zip_sha256": digest(submission),
                "metric_notebook_sha256": digest(notebook),
                "kickmix_sha256": digest(Path(kickmix.__file__)),
                "host_verifier_sha256": {
                    p.relative_to(data).as_posix(): digest(p)
                    for p in sorted((data / "verifiers").rglob("*.py"))
                },
                "reference_costs": reference["cost"].to_dict(),
                "measured_rows": measured.to_dict(orient="index"),
                "streamed_depth": depth_receipt,
                "benchmarks": details,
                "geometric_mean": score,
            }
            save(f"candidate-{i}.json", result)
            results.append(result)
    return results


def replay(data, notebook, submission, salt):
    return replay_many(data, notebook, [submission], salt)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path, help="Competition-format ZIP")
    parser.add_argument(
        "--data", type=Path, required=True, help="Unpacked organizer data"
    )
    parser.add_argument(
        "--metric",
        type=Path,
        required=True,
        help="Official metric .ipynb downloaded from Kaggle",
    )
    parser.add_argument(
        "--salt", default="structural-mathematics-local-replay-2026-12-02"
    )
    parser.add_argument(
        "--also",
        type=Path,
        action="append",
        default=[],
        help="Freshly evaluate another candidate against this same fresh sample",
    )
    parser.add_argument(
        "--receipts",
        type=Path,
        help="A new directory for raw rows and per-file results",
    )
    parser.add_argument(
        "--disk-dqi-hash",
        action="store_true",
        help="Hash the SDK's canonical KMB on disk and require the submitted file digest",
    )
    parser.add_argument(
        "--stream-depth",
        type=Path,
        help="Use the audited streaming recurrence for the final diagnostic",
    )
    args = parser.parse_args()
    if args.stream_depth:
        args.stream_depth = args.stream_depth.resolve(strict=True)
    if len(args.salt) < 32:
        parser.error(
            "The organizer metric requires at least 32 characters in the local salt"
        )
    results = replay_many(
        args.data,
        args.metric,
        [args.submission, *args.also],
        args.salt,
        args.receipts,
        args.disk_dqi_hash or bool(args.stream_depth),
        args.stream_depth,
    )
    print(json.dumps(results if args.also else results[0], indent=2))


if __name__ == "__main__":
    main()
