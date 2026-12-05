"""Assemble the full-map chemistry portfolio with source-bound circuit hashes."""

import argparse
import hashlib
import io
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


def projective_manifest(receipt, parent_hash):
    data = json.loads(receipt.read_text(encoding="utf-8"))
    names = {f"angle_k_{j}.kmb" for j in range(15)} | {"submission.npz"}
    if (
        data["source_zip_sha256"] != parent_hash
        or data["verified_members"].keys() != names
        or data["construction"]["all_target_certificates"] != 15
        or data["project_salt_organizer"]["status"] != "PASS"
    ):
        raise ValueError("Incomplete projective chemistry certificate")
    return data["verified_members"]


def check_projective_parameters(old, updated):
    with ZipFile(io.BytesIO(old)) as before, ZipFile(updated) as after:
        names = before.namelist()
        if (
            len(names) != len(set(names))
            or sorted(names) != sorted(after.namelist())
            or "angle_words.npy" not in names
        ):
            raise ValueError("Unexpected projective parameter manifest")
        if {name for name in names if before.read(name) != after.read(name)} != {
            "angle_words.npy"
        }:
            raise ValueError("Only the verified projective angle words may differ")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "component", "output"):
        p.add_argument(name, type=Path)
    p.add_argument(
        "--run", default="encoded_lift", help="Verified replay variant or projective"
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
    projective = a.run == "projective"
    if projective:
        hashes = projective_manifest(
            receipt.with_name("projective_loader.json"), proof["source_zip_sha256"]
        )
    else:
        tested = proof["runs"][a.run]["symbolic_and_native"]
        expected = tested["kmb_sha256"]
        if (
            tested["all_target_value_workspace_phase_pass"] != [True] * 15
            or len(expected) != 15
        ):
            raise ValueError("Missing full-map proof for the selected variant")
        hashes = {f"angle_k_{j}.kmb": value for j, value in enumerate(expected)}
        hashes["submission.npz"] = tested["parameter_sha256"]
    replacements = {}
    for name, wanted in hashes.items():
        path = a.component / name
        if digest(path) != wanted:
            raise ValueError(f"Unverified component file: {name}")
        replacements[f"dfthcsos/{name}"] = path
    with TemporaryDirectory(dir=a.output.resolve().parent) as tmp:
        target = Path(tmp) / "submission.zip"
        with ZipFile(a.source) as old, ZipFile(target, "x") as new:
            names = old.namelist()
            if len(names) != len(set(names)) or not replacements.keys() <= set(names):
                raise ValueError("Invalid source manifest")
            chem = "dfthcsos/submission.npz"
            if projective:
                check_projective_parameters(old.read(chem), replacements[chem])
            elif hashlib.sha256(old.read(chem)).hexdigest() != hashes["submission.npz"]:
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
