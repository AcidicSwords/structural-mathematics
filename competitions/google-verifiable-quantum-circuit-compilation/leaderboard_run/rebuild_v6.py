"""Rebuild or verify the December 2 competition portfolio using its recorded hashes."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from assemble_portfolio import assemble


HERE = Path(__file__).resolve().parent
EVENT = HERE.parent
RECEIPT = HERE / "evidence" / "priced_portfolio_v6.json"


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def verify(archive, receipt):
    manifest = receipt["member_sha256"]
    with ZipFile(archive) as package:
        if sorted(package.namelist()) != sorted(manifest):
            raise ValueError("Missing, repeated or unexpected member in the portfolio ZIP")
        for name, expected in manifest.items():
            with package.open(name) as stream:
                actual = hashlib.file_digest(stream, "sha256").hexdigest()
            if actual != expected:
                raise ValueError(f"{name} has SHA-256 {actual}, expected {expected}")
    actual = digest(archive)
    return {"verified_members": len(manifest), "submission_zip_sha256": actual,
            "matches_recorded_zip": actual == receipt["submission_zip_sha256"]}


def rebuild(release, dqi, data, output, receipt):
    if output.exists() or output.is_symlink():
        raise FileExistsError(output)
    parent = release / "submission_zip.bin"
    public_hash = receipt["public_parent"]["submission_zip_sha256"]
    if digest(parent) != public_hash or digest(dqi) != receipt["member_sha256"]["dqi.kmb"]:
        raise ValueError("The public source or the seven-anchor decoder has the wrong SHA-256")
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=output.parent) as tmp:
        scratch = Path(tmp)
        source = scratch / "source"
        chemistry = scratch / "chemistry"
        names = ["invsqrt.kmb", "dfthcsos/submission.npz"] + [f"dfthcsos/angle_k_{i}.kmb" for i in range(15)]
        with ZipFile(parent) as package:
            if sorted(package.namelist()) != sorted([*names, "dqi.kmb"]):
                raise ValueError("The public archive differs from its 18-member layout")
            for name in names:
                package.extract(name, source)
        subprocess.run([sys.executable, str(EVENT / "chemistry_research" / "aaron_refit.py"),
                        "--data", str(data.resolve()), str(source / "dfthcsos"), str(chemistry)], check=True)
        upstream = EVENT / "structure_transport"
        shutil.copyfile(upstream / "phase" / "UPSTREAM_NOTICE.txt", scratch / "NOTICE")
        notices = [scratch / "NOTICE", upstream / "LICENSE", upstream / "NOTICE.md",
                   release / "NOTICE.txt", HERE / "CHANGES.md"]
        pending = scratch / "candidate.zip"
        assemble(source / "invsqrt.kmb", dqi, chemistry, notices, pending)
        result = verify(pending, receipt)
        output.hardlink_to(pending)
        return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    check = commands.add_parser("verify", help="Check all component and attribution hashes using standard Python")
    check.add_argument("archive", type=Path)
    check.add_argument("--exact-zip", action="store_true", help="Also require the recorded compressed ZIP hash")
    build = commands.add_parser("build", help="Assemble and verify a new ZIP using the official Linux Kickmix")
    for key in ("release", "dqi", "data", "output"):
        build.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    receipt = json.loads(RECEIPT.read_text(encoding="utf-8"))
    if args.command == "verify":
        result = verify(args.archive, receipt)
        if args.exact_zip and not result["matches_recorded_zip"]:
            raise ValueError(f"All members match but ZIP SHA-256 is {result['submission_zip_sha256']}")
    else:
        result = rebuild(args.release, args.dqi, args.data, args.output, receipt)
    print(json.dumps(result, indent=2))
