"""Assemble the full-map chemistry portfolio with source-bound circuit hashes."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from assemble_full_merit import member

NOTICE = (
    "The fifteen angle loaders in this archive implement the published XOR map for every incoming target word. "
    "The inverse, DQI and chemistry parameters retain the contributions and licenses documented in the source archive. "
    "Compilation and verification are in AcidicSwords/structural-mathematics, research/conditional-boundary, chemistry_research.\n"
)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "component", "output"):
        p.add_argument(name, type=Path)
    p.add_argument(
        "--run", default="encoded_lift", help="Verified variant in the replay receipt"
    )
    a = p.parse_args()
    receipt = (
        Path(__file__).resolve().parents[1]
        / "chemistry_research"
        / "total_xor_replay.json"
    )
    proof = json.loads(receipt.read_text(encoding="utf-8"))
    if digest(a.source) != proof["source_zip_sha256"] or a.output.exists():
        p.error("Supply the digest-pinned parent and a fresh destination")
    tested = proof["runs"][a.run]["symbolic_and_native"]
    expected = tested["kmb_sha256"]
    if (
        tested["all_target_value_workspace_phase_pass"] != [True] * 15
        or len(expected) != 15
    ):
        raise ValueError("Missing full-map proof for the selected variant")
    replacements = {
        f"dfthcsos/angle_k_{j}.kmb": a.component / f"angle_k_{j}.kmb" for j in range(15)
    }
    for path, wanted in zip(replacements.values(), expected, strict=True):
        if digest(path) != wanted:
            raise ValueError(f"Unverified loader: {path.name}")
    with TemporaryDirectory(dir=a.output.resolve().parent) as tmp:
        target = Path(tmp) / "submission.zip"
        with ZipFile(a.source) as old, ZipFile(target, "x") as new:
            names = old.namelist()
            if len(names) != len(set(names)) or not replacements.keys() <= set(names):
                raise ValueError("Invalid source manifest")
            chem = "dfthcsos/submission.npz"
            if not (
                digest(a.component / "submission.npz")
                == tested["parameter_sha256"]
                == hashlib.sha256(old.read(chem)).hexdigest()
            ):
                raise ValueError("Unverified chemistry parameters")
            for name in sorted(names):
                src = (
                    replacements[name].open("rb")
                    if name in replacements
                    else old.open(name)
                )
                with src, new.open(member(name), "w") as dst:
                    shutil.copyfileobj(src, dst, 1 << 20)
            new.writestr(member("NOTICE_TOTAL_XOR.txt"), NOTICE)
        os.link(target, a.output)
    print(digest(a.output), a.output.stat().st_size)


if __name__ == "__main__":
    main()
