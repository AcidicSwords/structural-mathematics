"""Exact reachable-state linearization of actual VQCC chemistry loaders.

This is a finite-domain circuit rewrite, not a universal XOR-oracle rewrite.
Both promised input words (the previous and current batch) are included jointly.
Only data-independent HMR feed-forward phase gates are allowed. A proposed CCX
replacement must use other live wires and agree on every included trajectory.
The rewrite preserves the entire state before and after that gate, so every
later measurement distribution and branch phase is preserved as well.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import time
from collections import Counter
from pathlib import Path

import numpy as np


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical(path: Path) -> str:
    import kickmix
    c = kickmix.Circuit.from_file(path, path.suffix[1:])
    out = io.BytesIO()
    c.to_file(out, format="kmx")
    return out.getvalue().decode("utf-8")


def packed(values) -> int:
    return int.from_bytes(np.packbits(values, bitorder="little").tobytes(), "little")


def parse(text: str):
    names, registers, ops = {}, {}, []
    for line_number, line in enumerate(text.splitlines()):
        p = line.split()
        if not p:
            continue
        if p[0] == "REGISTER":
            names[p[1]] = p[2].strip('"')
        elif p[0] == "APPEND_TO_REGISTER":
            registers.setdefault(p[2], []).append(int(p[1][1:]))
        else:
            if p[0] not in {"X", "CX", "CCX", "SWAP", "HMR", "Z", "CZ", "CCZ"}:
                raise ValueError(f"Unsupported instruction: {line}")
            if "if" in p and p[0] not in {"Z", "CZ", "CCZ"}:
                raise ValueError("Conditional data mutation requires a record-polynomial model")
            qubits = tuple(int(q[1:]) for q in p[1:] if q.startswith("q"))
            ops.append((line_number, p[0], qubits))
    return {names[r]: q for r, q in registers.items()}, ops


def span_expression(values: list[int], target: int, excluded: int, domain: int):
    basis = {}
    # Prefer small support, with the constant last so negative controls are free.
    for wire, value in enumerate(values + [domain]):
        if wire == excluded:
            continue
        expr = 1 << wire
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value, expr
                break
            row, label = basis[pivot]
            value ^= row
            expr ^= label
    expr = 0
    while target:
        pivot = target.bit_length() - 1
        if pivot not in basis:
            return None, len(basis)
        row, label = basis[pivot]
        target ^= row
        expr ^= label
    return expr, len(basis)


def scan_loader(path: Path, words: np.ndarray, batch: int, *, output: Path | None = None):
    started = time.perf_counter()
    text = canonical(path)
    registers, ops = parse(text)
    nq = 1 + max(q for _, _, qs in ops for q in qs)
    word_registers = [registers[f"word_{j}"] for j in range(5)]
    if any(len(q) != 7 for q in word_registers):
        raise ValueError("This acquisition binds exactly five seven-bit words")
    n = len(words)
    if words.shape != (1219, 75):
        raise ValueError(f"Unexpected source word table shape {words.shape}")
    address = np.tile(np.arange(n, dtype=np.int64), 2)
    domain = (1 << (2 * n)) - 1
    previous = np.zeros((n, 5), dtype=np.int64) if batch == 0 else words[:, 5 * (batch - 1):5 * batch]
    current = words[:, 5 * batch:5 * (batch + 1)]
    initial_words = np.concatenate((previous, current), axis=0)
    values = [0] * nq
    for bit, q in enumerate(registers["selection"]):
        values[q] = packed((address >> bit) & 1)
    for j, qs in enumerate(word_registers):
        for bit, q in enumerate(qs):
            values[q] = packed((initial_words[:, j] >> bit) & 1)
    initial = values.copy()
    replacements, ranks = [], Counter()
    lines = text.splitlines()
    for line_number, gate, qs in ops:
        if gate == "X":
            values[qs[0]] ^= domain
        elif gate == "CX":
            values[qs[1]] ^= values[qs[0]]
        elif gate == "CCX":
            a, b, t = qs
            product = values[a] & values[b]
            expr, rank = span_expression(values, product, t, domain)
            ranks[rank] += 1
            if expr is not None:
                wires = [q for q in range(nq) if expr >> q & 1]
                constant = bool(expr >> nq & 1)
                reconstructed = domain if constant else 0
                for q in wires:
                    reconstructed ^= values[q]
                assert reconstructed == product and t not in wires
                replacements.append({"line": line_number, "original": lines[line_number],
                                     "target": t, "wires": wires, "constant": constant,
                                     "joint_truth_sha256": hashlib.sha256(product.to_bytes((2*n+7)//8, "little")).hexdigest()})
                lines[line_number] = "\n".join([f"CX q{q} q{t}" for q in wires] + ([f"X q{t}"] if constant else []))
            values[t] ^= product
        elif gate == "SWAP":
            a, b = qs
            values[a], values[b] = values[b], values[a]
        elif gate == "HMR":
            values[qs[0]] = 0
        elif gate not in {"Z", "CZ", "CCZ"}:
            raise AssertionError(gate)
    expected = np.concatenate((current, previous), axis=0)
    output_match = all(values[q] == packed((expected[:, j] >> bit) & 1)
                       for j, qs in enumerate(word_registers) for bit, q in enumerate(qs))
    selection_match = all(values[q] == initial[q] for q in registers["selection"])
    protected = {q for qs in word_registers for q in qs} | set(registers["selection"])
    scratch_clean = all(not v for q, v in enumerate(values) if q not in protected)
    if not output_match or not selection_match or not scratch_clean:
        raise ValueError(f"Loader {batch} does not implement the supplied two-way table")
    rewritten = "\n".join(lines) + "\n"
    if output is not None and replacements:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(rewritten)
    return {"batch": batch, "circuit_sha256": sha(path), "canonical_sha256": hashlib.sha256(text.encode()).hexdigest(),
            "domain_count": 2 * n, "domain": "1219 valid addresses, each with previous and current batch words",
            "original_toffoli_like": sum(g in {"CCX", "CCZ"} for _, g, _ in ops),
            "replaced_ccx": len(replacements), "replacements": replacements,
            "linear_span_rank_histogram": dict(ranks),
            "data_records_independent": True, "output_match": output_match,
            "selection_match": selection_match, "scratch_clean": scratch_clean,
            "candidate_canonical_sha256": hashlib.sha256(rewritten.encode()).hexdigest(),
            "seconds": time.perf_counter() - started}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source", type=Path)
    ap.add_argument("--batches", default=",".join(map(str, range(15))))
    ap.add_argument("--output", type=Path, required=True)
    ap.add_argument("--candidates", type=Path)
    args = ap.parse_args()
    npz = args.source / "submission.npz"
    with np.load(npz, allow_pickle=False) as data:
        words = data["angle_words"].copy()
    reports = []
    for batch in map(int, args.batches.split(",")):
        candidate = args.candidates / f"angle_k_{batch}.kmx" if args.candidates else None
        report = scan_loader(args.source / f"angle_k_{batch}.kmb", words, batch, output=candidate)
        reports.append(report)
        print(json.dumps({k: report[k] for k in ("batch", "original_toffoli_like", "replaced_ccx", "seconds")}), flush=True)
    result = {"status": "FINITE_DOMAIN_REWRITE_SCAN_COMPLETE", "official_verifier": False,
              "word_table_sha256": sha(npz), "scanner_sha256": sha(Path(__file__)),
              "scope": "Exact individual gate equivalence on both actual reachable batch inputs; no assertion for arbitrary word-register inputs",
              "replaced_ccx_total": sum(r["replaced_ccx"] for r in reports), "loaders": reports}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
