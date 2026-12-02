"""Reproduce the two source-bound all-44-wire boundary truth-table exports.

Every earlier conditional macro is checked from the actual instruction text.
All generated masks must match the retained manifest before any are written.
The original manifest is preserved byte for byte; reproduction provenance is a
separate receipt. This is a prefix-state export, not whole-circuit acceptance.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import time

import kickmix as km
import check_all_branches as base
import check_contextual_prefix as contextual


HERE = Path(__file__).resolve().parent
DEFAULT_CIRCUIT = HERE.parent / "invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb"
DIRECTORIES = {7942: "macro_domains_extended", 8374: "macro_domains_extended_08375"}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class ReachedCut(Exception):
    def __init__(self, qubits: list[int], domain: int):
        self.qubits = list(qubits)
        self.domain = domain


def export(circuit_path: Path, cut_index: int, output_directory: Path,
           expected_manifest: Path) -> dict:
    if cut_index not in DIRECTORIES:
        raise base.Refused("only the two retained actual source cuts are supported")
    started = time.perf_counter()
    source_paths = (Path(__file__).resolve(), Path(base.__file__).resolve(),
                    Path(contextual.__file__).resolve(), contextual.MACRO_SOURCE)
    source_bytes = {path: path.read_bytes() for path in source_paths}
    raw = circuit_path.read_bytes()
    manifest_bytes = expected_manifest.read_bytes()
    expected = json.loads(manifest_bytes)
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    canonical = str(circuit)
    lines = canonical.splitlines()
    if (sha(raw) != expected["source_circuit_sha256"] or
            cut_index != expected["start_index"] or
            circuit.num_qubits != 44 or set(circuit.register_data) != {"x"} or
            [str(q) for q in circuit.register_data["x"]] != [f"q{i}" for i in range(22)]):
        raise base.Refused("source circuit, input register, or retained cut does not match manifest")
    if sha("\n".join(lines[:cut_index]).encode()) != expected["source_prefix_sha256"]:
        raise base.Refused("source prefix does not match manifest")
    if sha(source_bytes[Path(base.__file__).resolve()]) != expected["checker_sha256"]:
        raise base.Refused("retained manifest belongs to a different base checker")
    if "macro_checker_sha256" in expected and sha(source_bytes[contextual.MACRO_SOURCE]) != expected["macro_checker_sha256"]:
        raise base.Refused("retained manifest belongs to a different macro checker")
    boundaries = {start: (end, guard)
                  for start, end, guard in contextual.macros.blocks(lines)}
    certificates = []

    def handler(source_lines, start, qubits, domain):
        if start == cut_index:
            raise ReachedCut(qubits, domain)
        if start > cut_index:
            raise base.Refused("target cut lies inside a skipped or conditional block")
        if start not in boundaries:
            return None
        end, _ = boundaries[start]
        if end >= cut_index:
            raise base.Refused("earlier macro crosses target cut")
        local = sorted({int(token[1:])
                        for line in source_lines[start + 1:end]
                        for token in line.split()
                        if token.startswith("q") and token[1:].isdigit()})
        patterns, _ = contextual.reachable_codes(qubits, local, domain)
        zero = [q for q in local if qubits[q] == 0]
        one = [q for q in local if qubits[q] == domain]
        try:
            cert = contextual.macros.certify_macro(source_lines, start, end, zero, one,
                                                   allowed_input_patterns=patterns)
        except contextual.macros.Refused as error:
            raise base.Refused(f"prefix macro at line {start + 1}: {error}") from error
        sign = 0
        for term in cert["phase_ANF"]:
            value = domain
            for bit, q in enumerate(local):
                if term >> bit & 1:
                    value &= qubits[q]
            sign ^= value
        certificates.append({"start_index": start, "end_index": end,
                             "certificate_sha256": sha(json.dumps(cert, sort_keys=True).encode()),
                             "reachable_patterns": len(patterns)})
        return cert, sign

    try:
        base.analyze(canonical, qubit_count=circuit.num_qubits,
                     bit_count=circuit.num_bits, input_qubits=list(range(22)),
                     minimum=1, maximum=3133452, checked_macro_handler=handler)
    except ReachedCut as reached:
        columns = reached.qubits
        domain = reached.domain
    else:
        raise base.Refused("source execution completed without reaching the retained cut")

    length = (domain.bit_length() + 7) // 8
    blobs = {f"q{q:02d}.bin": value.to_bytes(length, "little")
             for q, value in enumerate(columns)}
    hashes = {name: sha(data) for name, data in blobs.items()}
    if (length != expected["bytes_per_mask"] or
            list(hashes) != list(expected["files_sha256"]) or
            hashes != expected["files_sha256"]):
        raise base.Refused("regenerated boundary columns differ from the retained manifest")
    if (circuit_path.read_bytes() != raw or expected_manifest.read_bytes() != manifest_bytes or
            any(path.read_bytes() != data for path, data in source_bytes.items())):
        raise base.Refused("source or manifest changed during prefix replay")

    output_directory.mkdir(parents=True, exist_ok=True)
    protected = (*source_paths, circuit_path, expected_manifest)
    destinations = [output_directory / name for name in blobs]
    destinations.append(output_directory / "reproduction.json")
    for destination in destinations:
        for source in protected:
            if destination.resolve() == source.resolve() or destination.exists() and destination.samefile(source):
                raise base.Refused("output aliases protected source")
    output_manifest = output_directory / "manifest.json"
    if output_manifest.resolve() != expected_manifest.resolve():
        for source in protected:
            if output_manifest.resolve() == source.resolve() or output_manifest.exists() and output_manifest.samefile(source):
                raise base.Refused("output manifest aliases protected source")
    for name, data in blobs.items():
        (output_directory / name).write_bytes(data)
    if output_manifest.resolve() != expected_manifest.resolve():
        output_manifest.write_bytes(manifest_bytes)
    receipt = {"status": "PASS_EXACT_PREFIX_EXPORT_REPRODUCTION",
               "cut_index": cut_index, "circuit_sha256": sha(raw),
               "canonical_text_sha256": sha(canonical.encode()),
               "retained_manifest_sha256": sha(manifest_bytes),
               "all_44_data_hashes_match": True, "manifest_preserved_byte_for_byte": True,
               "minimum_x": 1, "maximum_x": 3133452,
               "preceding_macro_certificates": certificates,
               "source_bindings": {path.name: sha(data) for path, data in source_bytes.items()},
               "seconds": time.perf_counter() - started,
               "whole_circuit_verified": False}
    (output_directory / "reproduction.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path, default=DEFAULT_CIRCUIT)
    parser.add_argument("--cut-index", type=int, required=True, choices=sorted(DIRECTORIES))
    parser.add_argument("--output-dir", type=Path)
    parser.add_argument("--expected-manifest", type=Path)
    args = parser.parse_args()
    original = HERE / DIRECTORIES[args.cut_index]
    result = export(args.circuit, args.cut_index, args.output_dir or original,
                    args.expected_manifest or original / "manifest.json")
    print(json.dumps(result, indent=2))
