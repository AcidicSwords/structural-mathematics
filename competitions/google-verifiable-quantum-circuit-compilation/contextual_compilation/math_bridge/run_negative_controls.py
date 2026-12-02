"""Reject actual-artifact corruptions and record the strict fragment boundary.

This does not alter any circuit. Mutations are made only to canonical text in
memory, and each source and changed text is content-bound in the receipt.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path

import kickmix as km
import check_all_branches as affine
import check_record_polynomials as polynomial


HERE = Path(__file__).resolve().parent
DEFAULT_BASELINE = HERE.parent / "invsqrt/reference_sources/previous/candidate_precision28.kmb"
DEFAULT_FRONTIER = HERE.parent / "invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run(baseline: Path = DEFAULT_BASELINE, frontier: Path = DEFAULT_FRONTIER) -> dict:
    inputs = {
        "precision28": baseline,
        "frontier": frontier,
    }
    sources = {Path(__file__): Path(__file__).read_bytes(),
               Path(affine.__file__): Path(affine.__file__).read_bytes(),
               Path(polynomial.__file__): Path(polynomial.__file__).read_bytes()}
    raw = {name: path.read_bytes() for name, path in inputs.items()}
    circuits = {name: km.Circuit.from_file(io.BytesIO(data)) for name, data in raw.items()}
    texts = {name: str(circuit) for name, circuit in circuits.items()}
    checks = []

    def expect_refusal(name, label, text, engine, status):
        circuit = circuits[name]
        try:
            engine.analyze(text, qubit_count=circuit.num_qubits,
                           bit_count=circuit.num_bits,
                           input_qubits=[int(str(q)[1:]) for q in circuit.register_data["x"]],
                           minimum=1, maximum=3133452)
        except affine.Refused as error:
            checks.append({"case": label, "engine": engine.__name__,
                           "status": status, "reason": str(error),
                           "source_circuit_sha256": digest(raw[name]),
                           "canonical_text_sha256": digest(text.encode())})
        else:
            raise AssertionError(f"unexpected acceptance: {label} by {engine.__name__}")

    expect_refusal("frontier", "public_44_qubit_frontier", texts["frontier"],
                   affine, "REFUSED_OUTSIDE_FRAGMENT")

    for name in inputs:
        lines = texts[name].splitlines()
        index = next(i for i, line in enumerate(lines)
                     if line.startswith("CZ ") and " if " in line)
        corrupted = "\n".join(lines[:index] + lines[index + 1:]) + "\n"
        engines = (affine, polynomial) if name == "precision28" else (polynomial,)
        for engine in engines:
            expect_refusal(name, "missing_first_conditional_CZ", corrupted, engine,
                           "REJECTED_CORRUPTION")
            checks[-1]["deleted_line"] = index + 1
            checks[-1]["deleted_instruction"] = lines[index]

    lines = texts["precision28"].splitlines()
    index = next(i for i, line in enumerate(lines) if line.startswith("R "))
    target = lines[index].split()[1]
    control = str(circuits["precision28"].register_data["x"][0])
    assert control != target
    inserted = f"CX {control} {target}"
    corrupted = "\n".join(lines[:index] + [inserted] + lines[index:]) + "\n"
    for engine in (affine, polynomial):
        expect_refusal("precision28", "dirty_first_reset", corrupted, engine,
                       "REJECTED_CORRUPTION")
        checks[-1]["inserted_before_line"] = index + 1
        checks[-1]["inserted_instruction"] = inserted

    if any(path.read_bytes() != raw[name] for name, path in inputs.items()):
        raise RuntimeError("circuit source changed during tests")
    if any(path.read_bytes() != data for path, data in sources.items()):
        raise RuntimeError("checker or test source changed during tests")
    return {"status": "PASS_ACTUAL_ARTIFACT_NEGATIVE_CONTROLS",
            "affine_checker_sha256": digest(sources[Path(affine.__file__)]),
            "polynomial_checker_sha256": digest(sources[Path(polynomial.__file__)]),
            "negative_control_source_sha256": digest(sources[Path(__file__)]),
            "minimum_x": 1, "maximum_x": 3133452,
            "checks": checks}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, default=DEFAULT_BASELINE)
    parser.add_argument("--frontier", type=Path, default=DEFAULT_FRONTIER)
    parser.add_argument("--output", type=Path, default=HERE / "negative_controls.json")
    args = parser.parse_args()
    for protected in (args.baseline, args.frontier, Path(__file__),
                      Path(affine.__file__), Path(polynomial.__file__)):
        if args.output.resolve() == protected.resolve() or args.output.exists() and args.output.samefile(protected):
            parser.error("output aliases an input")
    report = run(args.baseline, args.frontier)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
