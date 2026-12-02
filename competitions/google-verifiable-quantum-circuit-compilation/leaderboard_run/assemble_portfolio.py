"""Assemble an inverse circuit, DQI circuit, chemistry family and upstream notices."""

import argparse
from contextlib import ExitStack
from pathlib import Path, PurePosixPath
import re
import shutil
from tempfile import NamedTemporaryFile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


def members(names):
    angles = {}
    for name in names:
        match = re.fullmatch(r"dfthcsos/angle_k_(0|[1-9][0-9]*)\.(kmb|kmx)", name)
        if match:
            index = int(match[1])
            if index in angles:
                raise ValueError(f"Duplicate chemistry index {index}")
            angles[index] = name
    if not angles or set(angles) != set(range(len(angles))):
        raise ValueError("Chemistry circuit indices must run from zero without gaps")
    if names.count("dfthcsos/submission.npz") != 1:
        raise ValueError("Expected exactly one chemistry factorization")
    return [angles[i] for i in range(len(angles))] + ["dfthcsos/submission.npz"]


def assemble(inverse, dqi, chemistry, notices, output):
    for path in (inverse, dqi):
        if path.suffix not in (".kmb", ".kmx"):
            raise ValueError(f"Unrecognized circuit extension on {path}")
    if len({p.name for p in notices}) != len(notices):
        raise ValueError("Use distinct filenames for the contributor notices")
    if output.exists():
        raise FileExistsError(output)
    with ExitStack() as stack:
        if chemistry.is_dir():
            names = ["dfthcsos/" + p.name for p in chemistry.iterdir() if p.is_file()]

            def open_chem(name):
                return (chemistry / PurePosixPath(name).name).open("rb")
        else:
            archive = stack.enter_context(ZipFile(chemistry))
            names = archive.namelist()
            open_chem = archive.open
        ordered = members(names)

        def copy(stream, name, dest):
            info = ZipInfo(name, (2026, 1, 1, 0, 0, 0))
            # The recorded portfolios use ZIP host ID zero on all members.
            info.create_system = 0
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            with stream as src, dest.open(info, "w", force_zip64=True) as member:
                shutil.copyfileobj(src, member, 1024 * 1024)

        # Linking the finished archive makes it visible atomically and preserves prior runs.
        with NamedTemporaryFile(dir=output.parent, suffix=".zip", delete=False) as tmp:
            pending = Path(tmp.name)
        try:
            with ZipFile(pending, "w") as dest:
                copy(inverse.open("rb"), "invsqrt" + inverse.suffix, dest)
                copy(dqi.open("rb"), "dqi" + dqi.suffix, dest)
                for name in ordered:
                    copy(open_chem(name), name, dest)
                for notice in sorted(notices, key=lambda p: p.name):
                    copy(notice.open("rb"), "credits/" + notice.name, dest)
            output.hardlink_to(pending)
        finally:
            pending.unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for leg in ("inverse", "dqi", "chemistry", "output"):
        parser.add_argument("--" + leg, type=Path, required=True)
    parser.add_argument("--notice", action="append", type=Path, required=True)
    args = parser.parse_args()
    assemble(args.inverse, args.dqi, args.chemistry, args.notice, args.output)
