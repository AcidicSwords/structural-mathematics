"""Execute the Santa organizer notebook against named CSVs, with a failing control."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import platform
from types import ModuleType

import pandas as pd

PUZZLES = "b0c70d849eca078a0e1cf9a4f7b47fd40b7435663f6f84de6725f84724500428"
CODE = "05ada72c559386bdd4bf71cbc13c15a5546d53d12863294bd63276ec104eea97"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("notebook", type=Path)
    p.add_argument("puzzles", type=Path)
    p.add_argument("receipt", type=Path)
    p.add_argument("submissions", type=Path, nargs="+")
    a = p.parse_args()
    if a.receipt.exists():
        p.error("Choose a fresh receipt path")
    start = datetime.now(timezone.utc).isoformat()
    notebook = json.loads(a.notebook.read_text(encoding="utf-8"))
    code = "\n\n".join(
        "".join(c["source"]) for c in notebook["cells"] if c["cell_type"] == "code"
    )
    code_hash = hashlib.sha256(code.replace("\r\n", "\n").encode()).hexdigest()
    if digest(a.puzzles) != PUZZLES or code_hash != CODE:
        raise ValueError(
            "Organizer inputs differ from the version bound in the event guide"
        )
    host = ModuleType("santa_organizer")
    exec(compile(code, str(a.notebook), "exec"), host.__dict__)
    solution = pd.read_csv(a.puzzles, dtype={"id": str})
    rows = []
    for path in a.submissions:
        candidate = pd.read_csv(path, dtype={"id": str})
        total = int(host.score(solution.copy(), candidate.copy(), "id"))
        lengths = [len(json.loads(program)) for program in candidate["program"]]
        if len(lengths) != len(solution) or sum(lengths) != total:
            raise ValueError(
                "Independent instruction count disagrees with the organizer"
            )
        rows.append(
            {
                "filename": path.name,
                "sha256": digest(path),
                "puzzles": len(solution),
                "organizer_instructions": total,
                "sum_of_row_lengths": sum(lengths),
            }
        )
    broken = candidate.copy()
    broken.loc[broken["id"] == "scored_0892", "program"] = "[]"
    try:
        host.score(solution.copy(), broken, "id")
    except host.ParticipantVisibleError as error:
        control = str(error)
    else:
        raise AssertionError("Organizer accepted the missing-target control")
    receipt = {
        "started_utc": start,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "python": platform.python_version(),
        "pandas": pd.__version__,
        "notebook_sha256": digest(a.notebook),
        "executed_code_sha256": code_hash,
        "puzzles_sha256": PUZZLES,
        "runs": rows,
        "empty_row_rejection": control,
    }
    with a.receipt.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(receipt, stream, indent=2)
        stream.write("\n")
    print([(r["filename"], r["organizer_instructions"]) for r in rows])


if __name__ == "__main__":
    main()
