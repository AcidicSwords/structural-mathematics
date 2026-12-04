"""Assemble the dated full-merit portfolio from three source-identified contributions."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dqi_research"))
from build_selector import FULL_CANDIDATE, require_digest

V6 = "7a49accf40c8a8ffda4c5f36ae6a987edda360b4f06589e5d68d1757ea12c69d"
KINK = "27ee56ef73830f650df811f3a1883270337d6b8cb9c0c2c0617dbb3b7bf2fb40"
CHEM = "dfthcsos/submission.npz"
NOTICE = """Full-merit portfolio changes, December 2026
The DQI selector adds anchors 149 and 697 to the seventh-anchor comparison, counts
the native incumbent's full merit and keeps the highest-scoring gauge. It uses
Tony Li's residual maps and the public light-mu selector credited in this archive.
The chemistry parameter file comes unchanged from Goodpjw2008's Apache-2.0
QCC: Past the One-Norm Kink notebook, based on Aaron Flouro's chemistry design.
https://www.kaggle.com/code/goodpjw2008/qcc-past-the-one-norm-kink-lb-33-62343
The fifteen loader files and the inverse-square-root circuit come from portfolio v6.
"""


def member(name):
    info = ZipInfo(name, (1980, 1, 1, 0, 0, 0))
    info.compress_type = ZIP_DEFLATED
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    return info


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("parent", type=Path)
    p.add_argument("dqi", type=Path)
    p.add_argument(
        "parameters", type=Path, help="The original notebook's submission.npz"
    )
    p.add_argument("output", type=Path)
    a = p.parse_args()
    for path, expected in (
        (a.parent, V6),
        (a.dqi, FULL_CANDIDATE),
        (a.parameters, KINK),
    ):
        require_digest(path, expected)
    if a.output.exists():
        p.error("Output already exists")
    with TemporaryDirectory(dir=a.output.resolve().parent) as tmp:
        dest = Path(tmp) / "portfolio.zip"
        replacements = {"dqi.kmb": a.dqi, CHEM: a.parameters}
        with ZipFile(a.parent) as parent, ZipFile(dest, "x") as z:
            for name in parent.namelist():
                src = (
                    replacements[name].open("rb")
                    if name in replacements
                    else parent.open(name)
                )
                with src, z.open(member(name), "w") as out:
                    shutil.copyfileobj(src, out, length=1024 * 1024)
            z.writestr(member("credits/FULL_MERIT.txt"), NOTICE)
        os.link(dest, a.output)
    with a.output.open("rb") as stream:
        print(hashlib.file_digest(stream, "sha256").hexdigest(), a.output)


if __name__ == "__main__":
    main()
