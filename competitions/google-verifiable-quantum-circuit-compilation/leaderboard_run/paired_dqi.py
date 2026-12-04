"""Run one competition ZIP through the native DQI verifier with a common comparison seed."""

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import platform
import shutil
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from replay_portfolio import digest, disk_dqi_digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("--stream-depth", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=137362)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    if args.receipt.exists():
        parser.error("Use a new receipt path")
    data = args.data.resolve(strict=True)
    streamer = args.stream_depth.resolve(strict=True)
    sys.path[:0] = [str(data / "kickmix"), str(data / "verifiers")]
    import kickmix
    import numpy
    import scipy
    from dqi import verify_submission_dqi as host

    if Path(kickmix.__file__).resolve() != data / "kickmix" / "kickmix.so":
        raise ValueError("Expected organizer Kickmix from --data")
    started = datetime.now(timezone.utc).isoformat()
    with TemporaryDirectory(dir=args.receipt.parent) as tmp:
        work = Path(tmp)
        with ZipFile(args.archive) as archive:
            for name in ("dqi.kmb", "invsqrt.kmb"):
                if archive.namelist().count(name) != 1:
                    raise ValueError(f"Expected exactly one {name}")
                with archive.open(name) as source, (work / name).open("xb") as dest:
                    shutil.copyfileobj(source, dest, 2**20)
        circuit_path = work / "dqi.kmb"
        with disk_dqi_digest(circuit_path, work, streamer) as metadata:
            result = host.verify(
                kickmix.Circuit.from_file(circuit_path),
                host.ProblemSpecDQI.benchmark_instance(),
                seed=args.seed,
                max_workers=args.workers,
            )
        if (
            result["circuit_sha256"] != digest(circuit_path)
            or result["verified_shots"] != 102400
        ):
            raise ValueError("Wrong circuit or incomplete organizer shot budget")
    receipt = {
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "seed": args.seed,
        "workers": args.workers,
        "archive_sha256": digest(args.archive),
        "kickmix_sha256": digest(Path(kickmix.__file__)),
        "dqi_verifier_sha256": digest(Path(host.__file__)),
        "python": platform.python_version(),
        "numpy": numpy.__version__,
        "scipy": scipy.__version__,
        "streamed_depth": metadata["depth"],
        "organizer": result,
    }
    with args.receipt.open("x", encoding="utf-8") as output:
        json.dump(receipt, output, indent=2)
        output.write("\n")
    print(result["status"], result["toffoli_count"], result["score"])


if __name__ == "__main__":
    main()
