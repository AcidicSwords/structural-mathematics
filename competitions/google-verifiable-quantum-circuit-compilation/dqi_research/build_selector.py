"""Build a digest-bound single-anchor or full-merit DQI selector with the native SDK."""

import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOTS = 4024
WIDTH = 12
ANCHOR = 11
PARENT = "3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f"
PARENT_TEXT = "5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2"
RESIDUAL_MAPS = "5206f9d23477f5764df929308fc8d579919b266fb4b91c40e48aade77b4e9020"
ANCHOR_MAPS = "9f8ecb6793111d416bc995e1a1213791954b61b5cbc07d9cf319e994fede4736"
CANDIDATE_TEXT = "4f5499a873ca89704f6c37b2016ef8786f739e3d9bc04a13f61a27b56c0e0e85"
CANDIDATE = "aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d"
FULL_TEXT = "2e44e02e91c3f7520280cf3da0ae89895c37ffa3cc4809f48e8814f60ab31788"
FULL_CANDIDATE = "d008dd7de66837a26ce38b17cc7cd0580b8724d70b0da83cced0eb6b908984cd"
FULL_ANCHORS = (11, 149, 697)
HERE = Path(__file__).resolve().parent


def require_digest(path, expected):
    with path.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"{path} has SHA-256 {actual}, expected {expected}")


def inverse(rows):
    """Invert 12-by-12 binary row masks by Gauss-Jordan elimination."""
    augmented = [left | (1 << (WIDTH + i)) for i, left in enumerate(rows)]
    for j in range(WIDTH):
        pivot = next((i for i in range(j, WIDTH) if augmented[i] >> j & 1), None)
        if pivot is None:
            raise ValueError(f"Singular field map at column {j}")
        augmented[j], augmented[pivot] = augmented[pivot], augmented[j]
        for i in range(WIDTH):
            if i != j and augmented[i] >> j & 1:
                augmented[i] ^= augmented[j]
    return [row >> WIDTH for row in augmented]


def read_gauge_matrices(source):
    matrices = {}
    identity = [1 << j for j in range(WIDTH)]
    identity_indices = set()
    with source.open(encoding="ascii") as stream:
        for line in stream:
            if line.startswith("#"):
                continue
            index, word, *values = line.split()
            if word == "0":
                matrices[int(index)] = [int(value, 16) for value in values]
            elif word == "1330":
                if [int(value, 16) for value in values] != identity:
                    raise ValueError(f"Unexpected lambda matrix at residual {index}")
                identity_indices.add(int(index))
    if set(matrices) != set(range(ROOTS)) or identity_indices != set(matrices):
        raise ValueError("Missing gauge inputs")
    return matrices


def write_anchor_maps(source, output, anchor_index=ANCHOR, *, matrices=None):
    if matrices is None:
        matrices = read_gauge_matrices(source)
    anchor = matrices[anchor_index]
    with output.open("wb") as stream:
        for i in range(ROOTS):
            if i != anchor_index:
                difference = [a ^ b for a, b in zip(matrices[i], anchor, strict=True)]
                stream.write(struct.pack("<12H", *inverse(difference)))
        stream.write(struct.pack("<12H", *anchor))
        stream.write(struct.pack("<12H", *inverse(anchor)))
    if anchor_index == ANCHOR:
        require_digest(output, ANCHOR_MAPS)


def compile_program(name, work):
    binary = work / name
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-O3",
            "-std=c++17",
            str(HERE / f"{name}.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
    )
    return binary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent", type=Path, help="Public 900Q 3fb3bafb dqi.kmb")
    parser.add_argument("maps", type=Path, help="Tony Li's original residual_maps.tsv")
    parser.add_argument("output", type=Path, help="Destination for the verified .kmb")
    parser.add_argument(
        "--work-dir", type=Path, help="Directory for temporary native text"
    )
    parser.add_argument(
        "--full-profile",
        action="store_true",
        help="Compare three anchored optima with the full native merit",
    )
    args = parser.parse_args()
    if args.output.exists() or args.output.is_symlink():
        parser.error("The output path already exists")
    if sys.byteorder != "little":
        parser.error("The native emitter expects a little-endian system")
    import kickmix

    require_digest(args.parent, PARENT)
    require_digest(args.maps, RESIDUAL_MAPS)
    with tempfile.TemporaryDirectory(dir=args.work_dir) as temporary:
        work = Path(temporary)
        parent_text = work / "parent.kmx"
        candidate_text = work / "candidate.kmx"
        anchors = FULL_ANCHORS if args.full_profile else (ANCHOR,)
        matrices = read_gauge_matrices(args.maps)
        for anchor in anchors:
            write_anchor_maps(
                args.maps, work / f"anchor-{anchor}.bin", anchor, matrices=matrices
            )
        if args.full_profile:
            with (work / "gauge-matrices.bin").open("wb") as stream:
                for i in range(ROOTS):
                    stream.write(struct.pack("<12H", *matrices[i]))
        proof = compile_program("verify_prefix", work)
        emitter = compile_program("extend_selector", work)
        kickmix.Circuit.from_file(args.parent).to_file(parent_text)
        require_digest(parent_text, PARENT_TEXT)
        subprocess.run([proof, parent_text, args.maps], check=True)
        mode = ["--full"] if args.full_profile else []
        subprocess.run(
            [emitter, parent_text, candidate_text, work, *mode, *map(str, anchors)],
            check=True,
        )
        require_digest(
            candidate_text, FULL_TEXT if args.full_profile else CANDIDATE_TEXT
        )
        # Keep an incomplete candidate private to the build, on the destination filesystem.
        with tempfile.TemporaryDirectory(
            dir=args.output.resolve().parent
        ) as output_work:
            result = Path(output_work) / "candidate.kmb"
            kickmix.Circuit.from_file(candidate_text).to_file(result, format="kmb")
            expected = FULL_CANDIDATE if args.full_profile else CANDIDATE
            require_digest(result, expected)
            os.link(result, args.output)
    print(f"{expected}  {args.output}")


if __name__ == "__main__":
    main()
