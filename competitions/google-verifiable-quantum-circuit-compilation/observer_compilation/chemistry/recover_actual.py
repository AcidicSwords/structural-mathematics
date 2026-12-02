"""Recover authoritative source words with the pinned organizer circuit verifier.

The Flouro NPZ's angle_words field differs at 1246 words from its supplied
circuits. The receiver consumes the latter. Preserve both bindings explicitly.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path

import numpy as np

from gray_gauge import sha256


def recover(source: Path, output: Path, shots: int = 64) -> dict:
    import kickmix
    from dfthcsos.scoreinfra import circuits
    family = circuits.read_circuit_family(source)
    words, layout, total = circuits.recover_words_from_circuits(
        family, num_vectors=1219, num_angles=75, shots_per_address=shots, seed=202612021)
    with np.load(source / "submission.npz", allow_pickle=False) as archive:
        params = dict(archive)
    changed = int(np.count_nonzero(words != params["angle_words"]))
    params["angle_words"] = words
    output.parent.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(output, **params)
    # Exact host rejection of the proposed equal-top-bit physical alias. This
    # mutates only a temporary in-memory register declaration, not source files.
    stream = io.BytesIO()
    family[0].to_file(stream, format="kmx")
    text = stream.getvalue().decode()
    top = layout.words[0][-1].id
    second = layout.words[0][-2].id
    lines = text.splitlines()
    found = [i for i, line in enumerate(lines) if line.startswith(f"APPEND_TO_REGISTER q{top} ")]
    if len(found) != 1:
        raise ValueError("Unexpected source register declaration")
    lines[found[0]] = lines[found[0]].replace(f"q{top} ", f"q{second} ", 1)
    try:
        alias = kickmix.Circuit("\n".join(lines) + "\n")
        circuits.register_layout([alias])
    except (circuits.InvalidCircuits, ValueError) as error:
        alias_rejection = str(error)
    else:
        raise ArithmeticError("The host unexpectedly accepted overlapping word-register bits")
    return {
        "status": "ACTUAL_SOURCE_WORDS_RECOVERED_AND_REGISTER_ALIAS_REJECTED",
        "source_npz_sha256": sha256(source / "submission.npz"),
        "actual_npz_sha256": sha256(output),
        "actual_words_sha256": hashlib.sha256(words.astype("<i8").tobytes()).hexdigest(),
        "source_npz_word_disagreements": changed,
        "source_circuit_sha256": {f"angle_k_{k}.kmb": sha256(source / f"angle_k_{k}.kmb") for k in range(15)},
        "host_circuits_sha256": sha256(Path(circuits.__file__)),
        "runtime_binary_sha256": sha256(Path(kickmix.__file__)),
        "runtime_reported_version": kickmix.__version__,
        "python_version": __import__("sys").version,
        "shots_per_address": shots, "verified_shots": shots * 1219,
        "seed": 202612021, "two_pass_angle_toffoli": total,
        "brot": layout.brot, "J": layout.batch_size,
        "alias_rejection": alias_rejection,
        "scope": "Organizer circuit recovery, phase/selection/scratch checks and reverse traversal on recorded measurement samples. Full FeMoCo score is not rerun by this script.",
        "source_files": {name: sha256(Path(__file__).with_name(name)) for name in ("recover_actual.py", "gray_gauge.py")},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("actual_npz", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = recover(args.source, args.actual_npz)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
