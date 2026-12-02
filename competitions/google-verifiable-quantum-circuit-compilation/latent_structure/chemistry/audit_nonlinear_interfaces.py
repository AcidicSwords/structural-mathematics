"""Exact finite-interface audit of the actual 15 seven-bit chemistry loaders.

This is an obstruction/search-boundary report, not a new submitted circuit.
It preserves both promised old/new word contexts and every HMR branch.  The
rank lower bounds apply to XOR/AND programs with the stated interface or
historical-function observations, not to arbitrary quantum implementations.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import importlib.metadata
import io
import json
import platform
import time
from pathlib import Path

import numpy as np


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def packed(a: np.ndarray) -> int:
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")


class Basis:
    def __init__(self):
        self.rows: dict[int, int] = {}

    def add(self, value: int) -> int | None:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in self.rows:
                self.rows[pivot] = value
                return pivot
            value ^= self.rows[pivot]
        return None

    def rank(self) -> int:
        return len(self.rows)


def rank(values) -> int:
    b = Basis()
    for value in values:
        b.add(value)
    return b.rank()


def parse(path: Path):
    import kickmix

    circuit = kickmix.Circuit.from_file(path, "kmb")
    stream = io.BytesIO()
    circuit.to_file(stream, format="kmx")
    raw = stream.getvalue()
    names, contents, ops = {}, {}, []
    allowed = {"X", "CX", "CCX", "SWAP", "HMR", "Z", "CZ", "CCZ"}
    for line, value in enumerate(raw.decode().splitlines()):
        fields = value.split()
        if not fields:
            continue
        gate = fields[0]
        if gate == "REGISTER":
            names[fields[1]] = fields[2].strip('"')
            continue
        if gate == "APPEND_TO_REGISTER":
            contents.setdefault(fields[2], []).append(int(fields[1][1:]))
            continue
        if gate not in allowed:
            raise ValueError(f"Unsupported instruction at {path}:{line}: {value}")
        condition = None
        if "if" in fields:
            at = fields.index("if")
            if gate not in {"Z", "CZ", "CCZ"} or len(fields) != at + 2:
                raise ValueError("Only one-record conditional diagonal gates are admitted")
            condition = fields[at + 1]
        qubits = tuple(int(f[1:]) for f in fields[1:] if f.startswith("q"))
        record = fields[2] if gate == "HMR" else None
        ops.append((line, gate, qubits, condition, record))
    registers = {names[key]: value for key, value in contents.items()}
    return raw, registers, ops


def quadratic_screen(ops, nq: int, word_wires: set[int]):
    """Extract a fixed-cache quadratic block, with all entry wires independent.

    This stronger formal polynomial contract is only a search screen.  It is
    not substituted for the actual two-context truth table in the rank audit.
    Affine constants and Boolean squares are removed from polarization tests.
    """
    start = next(i for i, (_, g, qs, _, _) in enumerate(ops)
                 if g == "CCX" and qs[-1] in word_wires)
    end = next(i for i, (_, g, _, _, _) in enumerate(ops) if g == "HMR")
    if end < start:
        return {"status": "NONSTATIONARY_CACHE"}
    block = ops[start:end]
    if any(g == "CCX" and qs[-1] not in word_wires for _, g, qs, _, _ in block):
        return {"status": "NONSTATIONARY_CACHE"}
    values = [1 << q for q in range(nq)]
    constant, mask = 1 << nq, (1 << nq) - 1
    forms = []
    for line, gate, qs, condition, _ in block:
        if condition:
            raise ValueError("Conditional instruction within an affine/quadratic block")
        if gate == "X":
            values[qs[0]] ^= constant
        elif gate == "CX":
            values[qs[1]] ^= values[qs[0]]
        elif gate == "SWAP":
            a, b = qs
            values[a], values[b] = values[b], values[a]
        elif gate == "CCX":
            a, b, target = qs
            if (values[a] | values[b]) >> (nq + 1):
                return {"status": "NESTED_NONLINEAR_BLOCK"}
            forms.append((values[a] & mask, values[b] & mask))
            values[target] ^= 1 << (nq + len(forms))
        else:
            return {"status": "PHASE_BARRIER_INSIDE_BLOCK", "line": line}
    output_masks = [sum(((v >> (nq + j + 1)) & 1) << q
                        for q, v in enumerate(values)) for j in range(len(forms))]
    factors = collections.Counter(x for u, v in forms for x in (u, v, u ^ v))
    collisions = sum(count - 1 for count in factors.values() if count > 1)
    pairs = []
    for i in range(len(forms)):
        for j in range(i):
            if output_masks[i] != output_masks[j]:
                continue
            rows = [0] * nq
            for u, v in (forms[i], forms[j]):
                for q in range(nq):
                    rows[q] ^= (v if (u >> q) & 1 else 0) ^ (u if (v >> q) & 1 else 0)
            polarization_rank = rank(rows)
            pairs.append({"first": j, "second": i,
                          "polarization_rank": polarization_rank,
                          "formal_minimum_products_for_pair": polarization_rank // 2})
    return {"status": "EXACT_FIXED_CACHE_QUADRATIC_EXTRACTION",
            "start_line": ops[start][0], "end_exclusive_line": ops[end][0],
            "products": len(forms), "shared_factor_collisions_mod_affine": collisions,
            "zero_output_masks": output_masks.count(0), "same_output_pairs": pairs,
            "two_to_one_formal_candidates": sum(p["polarization_rank"] <= 2 for p in pairs),
            "forms_sha256": hashlib.sha256(json.dumps(forms).encode()).hexdigest(),
            "output_masks_sha256": hashlib.sha256(json.dumps(output_masks).encode()).hexdigest()}


def audit_loader(path: Path, words: np.ndarray, batch: int):
    started = time.perf_counter()
    raw, registers, ops = parse(path)
    if words.shape != (1219, 75) or words.dtype.kind not in "ui":
        raise ValueError("Expected the actual 1219 by 75 integer word table")
    if np.any(words < 0) or np.any(words > 127):
        raise ValueError("Words must have seven physical bits")
    word_registers = [registers[f"word_{j}"] for j in range(5)]
    if any(len(qs) != 7 for qs in word_registers) or len(registers["selection"]) != 11:
        raise ValueError("Unexpected physical register schema")
    n = len(words)
    nq = 1 + max(q for _, _, qs, _, _ in ops for q in qs)
    domain = (1 << (2 * n)) - 1
    addresses = np.tile(np.arange(n, dtype=np.int64), 2)
    old = np.zeros((n, 5), dtype=np.int64) if batch == 0 else words[:, 5 * (batch - 1):5 * batch]
    new = words[:, 5 * batch:5 * (batch + 1)]
    incoming = np.concatenate((old, new), axis=0)
    expected = np.concatenate((new, old), axis=0)
    values = [0] * nq
    for bit, q in enumerate(registers["selection"]):
        values[q] = packed((addresses >> bit) & 1)
    for j, qs in enumerate(word_registers):
        for bit, q in enumerate(qs):
            values[q] = packed((incoming[:, j] >> bit) & 1)
    initial = values.copy()
    historical = Basis()
    for value in [domain] + values:
        historical.add(value)
    initial_rank = historical.rank()
    word_wires = {q for qs in word_registers for q in qs}
    ccx_count, phase_constant, prefix = 0, 0, None
    phase_coefficients, record_version = [], {}
    product_pivots, dependent_products = [], []
    trace_hash = hashlib.sha256()
    truth_bytes = (2 * n + 7) // 8
    for op_index, (line, gate, qs, condition, record) in enumerate(ops):
        if gate == "X":
            values[qs[0]] ^= domain
        elif gate == "CX":
            values[qs[1]] ^= values[qs[0]]
        elif gate == "SWAP":
            a, b = qs
            values[a], values[b] = values[b], values[a]
        elif gate == "CCX":
            a, b, target = qs
            if prefix is None and target in word_wires:
                cut_rank = rank([domain] + values)
                union_rank = rank([domain] + initial + values)
                prefix = {"end_exclusive_line": line, "operation_count": op_index,
                          "source_ccx": ccx_count, "entry_rank": initial_rank,
                          "exit_rank": cut_rank, "entry_exit_union_rank": union_rank,
                          "minimum_and_for_same_full_interface": union_rank - initial_rank,
                          "attains_rank_lower_bound": union_rank - initial_rank == ccx_count}
            product = values[a] & values[b]
            ccx_count += 1
            pivot = historical.add(product)
            if pivot is None:
                dependent_products.append({"ordinal": ccx_count, "line": line})
            else:
                product_pivots.append(pivot)
            trace_hash.update(product.to_bytes(truth_bytes, "little"))
            values[target] ^= product
        elif gate == "HMR":
            if record is None or not record.startswith("b"):
                raise ValueError("Missing HMR record")
            record_version[record] = len(phase_coefficients)
            phase_coefficients.append(values[qs[0]])
            values[qs[0]] = 0
        elif gate in {"Z", "CZ", "CCZ"}:
            value = domain
            for q in qs:
                value &= values[q]
            if condition is None:
                phase_constant ^= value
            else:
                if condition not in record_version:
                    raise ValueError("Phase condition refers to an undefined record")
                phase_coefficients[record_version[condition]] ^= value
        else:
            raise AssertionError(gate)
    output_match = all(values[q] == packed((expected[:, j] >> bit) & 1)
                       for j, qs in enumerate(word_registers) for bit, q in enumerate(qs))
    selection_match = all(values[q] == initial[q] for q in registers["selection"])
    protected = word_wires | set(registers["selection"])
    scratch_clean = all(value == 0 for q, value in enumerate(values) if q not in protected)
    phases_zero = phase_constant == 0 and all(value == 0 for value in phase_coefficients)
    if not (output_match and selection_match and scratch_clean and phases_zero):
        raise ValueError(f"Actual two-context all-branch contract failed for batch {batch}")
    counts = collections.Counter(g for _, g, _, _, _ in ops)
    return {"batch": batch, "source_sha256": sha(path),
            "canonical_sha256": hashlib.sha256(raw).hexdigest(),
            "qubits": nq, "domain_states": 2 * n, "gate_counts": dict(counts),
            "initial_affine_function_rank": initial_rank,
            "historical_function_rank": historical.rank(),
            "final_interface_rank_lower_bound": rank([domain] + initial + values) - initial_rank,
            "ccx_products": ccx_count, "historically_affine_products": dependent_products,
            "product_pivots": product_pivots,
            "product_truth_tables_sha256": trace_hash.hexdigest(),
            "fixed_prefix_interface": prefix,
            "quadratic_block": quadratic_screen(ops, nq, word_wires),
            "measurement_record_versions": len(phase_coefficients),
            "all_branch_phase_coefficients_zero": phases_zero,
            "physical_output_match": output_match, "selection_match": selection_match,
            "scratch_clean": scratch_clean, "seconds": time.perf_counter() - started}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    paths = [args.source / "submission.npz"] + [args.source / f"angle_k_{k}.kmb" for k in range(15)]
    bindings = {str(path): sha(path) for path in paths}
    with np.load(paths[0], allow_pickle=False) as data:
        words = data["angle_words"].copy()
    reports = []
    for k in range(15):
        report = audit_loader(paths[k + 1], words, k)
        reports.append(report)
        print(json.dumps({"batch": k, "ccx": report["ccx_products"],
                          "dependent": len(report["historically_affine_products"]),
                          "prefix": report["fixed_prefix_interface"],
                          "branch_phase_pass": report["all_branch_phase_coefficients_zero"]}), flush=True)
    if any(sha(Path(path)) != digest for path, digest in bindings.items()):
        raise ValueError("Source changed during audit")
    result = {"status": "PASS_EXACT_SOURCE_BOUND_INTERFACE_AUDIT_NO_NEW_CIRCUIT",
              "official_verifier": False, "kernel_checked_this_run": False,
              "script_sha256": sha(Path(__file__)), "python": platform.python_version(),
              "numpy": np.__version__, "kickmix": importlib.metadata.version("kickmix"),
              "source_bindings": bindings,
              "domain": "Both actual old-to-new and new-to-old inputs, all 1219 addresses per loader",
              "scope": "XOR/AND rank bounds with fixed interface or historical-function observations; no global quantum optimum claim",
              "ccx_total": sum(r["ccx_products"] for r in reports),
              "historically_affine_products_total": sum(len(r["historically_affine_products"]) for r in reports),
              "measurement_record_versions_total": sum(r["measurement_record_versions"] for r in reports),
              "priced_gate_improvement": 0, "loaders": reports}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
