"""Resynthesize actual X/CX intervals using their exact affine maps.

The observed small set of modified rows is a changeable linear coordinate
system. Greedy row changes and shared spectator parities reduce gate count.
Every selected implementation is independently checked as a full affine map,
including all scratch/word inputs, before use. No reachable-state assumption.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import time
from collections import Counter
from pathlib import Path

from cancel_commuting_xor import canonical_bytes, optimize, verify_witness


def affine(ops, n):
    rows = [1 << i for i in range(n)]
    shift = 0
    for op in ops:
        if op[0] == "X":
            shift ^= 1 << op[1]
        elif op[0] == "CX":
            _, a, b = op
            rows[b] ^= rows[a]
            shift ^= ((shift >> a) & 1) << b
        else:
            raise ValueError(op)
    return rows, shift


def xor_synthesis(rows):
    """Return an in-place XOR sequence for a small invertible GF(2) matrix."""
    work, elimination = list(rows), []
    n = len(work)
    for col in range(n):
        if not (work[col] >> col) & 1:
            pivot = next((j for j in range(col + 1, n) if (work[j] >> col) & 1), None)
            if pivot is None:
                raise ValueError("noninvertible active row map")
            # Add pivot to the deficient row; no need to exchange both rows.
            work[col] ^= work[pivot]
            elimination.append((pivot, col))
        for row in range(n):
            if row != col and (work[row] >> col) & 1:
                work[row] ^= work[col]
                elimination.append((col, row))
    assert work == [1 << i for i in range(n)]
    return list(reversed(elimination))


def inject(B, shift, active, n):
    groups = {}
    active_set = set(active)
    for q in range(n):
        if q in active_set:
            continue
        mask = sum(((row >> q) & 1) << i for i, row in enumerate(B))
        if mask:
            groups.setdefault(mask, []).append(q)
    out = []
    for mask, controls in sorted(groups.items()):
        targets = [active[i] for i in range(len(active)) if mask >> i & 1]
        if 2 * (len(controls) - 1) + len(targets) < len(controls) * len(targets):
            pivot = controls[0]
            pre = [("CX", q, pivot) for q in controls[1:]]
            out += pre + [("CX", pivot, q) for q in targets] + list(reversed(pre))
        else:
            out += [("CX", a, b) for a in controls for b in targets]
    out += [("X", active[i]) for i in range(len(active)) if shift >> i & 1]
    return out


def synthesize_block(ops, n, max_active=8):
    rows, full_shift = affine(ops, n)
    active = [q for q in range(n) if rows[q] != 1 << q or (full_shift >> q) & 1]
    if not active:
        return [], {"active": 0, "before": len(ops), "after": 0}
    if len(active) > max_active:
        return ops, {"active": len(active), "before": len(ops), "after": len(ops), "skipped": True}
    act_mask = sum(1 << q for q in active)
    A = [sum(((rows[q] >> a) & 1) << i for i, a in enumerate(active)) for q in active]
    B = [rows[q] & ~act_mask for q in active]
    shift = sum(((full_shift >> q) & 1) << i for i, q in enumerate(active))

    def make(a, b, s, gauges):
        return ([("CX", active[i], active[j]) for i, j in xor_synthesis(a)]
                + inject(b, s, active, n)
                + [("CX", active[i], active[j]) for i, j in reversed(gauges)])

    gauges = []
    best = make(A, B, shift, gauges)
    # Search coordinates using paid CNOTs in both the active map and final frame.
    # A bounded heuristic affects quality only; exact checking decides validity.
    for _ in range(2 * len(active) + 4):
        step = None
        for i in range(len(active)):
            for j in range(len(active)):
                if i == j:
                    continue
                a, b = A.copy(), B.copy()
                a[j] ^= a[i]
                b[j] ^= b[i]
                s = shift ^ (((shift >> i) & 1) << j)
                g = gauges + [(i, j)]
                candidate = make(a, b, s, g)
                if len(candidate) < len(best):
                    best = candidate
                    step = a, b, s, g
        if step is None:
            break
        A, B, shift, gauges = step
    if len(best) >= len(ops):
        best = ops
    if affine(best, n) != (rows, full_shift):
        raise AssertionError("Candidate does not implement the exact full affine map")
    return best, {"active": len(active), "before": len(ops), "after": len(best),
                  "matrix_rank": n, "all_input_states_checked_symbolically": True}


def resynthesize(text, max_active=8):
    lines = text.splitlines()
    n = 1 + max(int(x[1:]) for line in lines for x in line.split()
                if x.startswith("q") and x[1:].isdigit())
    block, out, reports = [], [], []

    def flush():
        if not block:
            return
        candidate, report = synthesize_block(block, n, max_active)
        reports.append(report)
        out.extend(" ".join((op[0],) + tuple(f"q{x}" for x in op[1:])) for op in candidate)
        block.clear()

    for line in lines:
        p = line.split()
        if p and p[0] in {"X", "CX"} and "if" not in p:
            block.append((p[0],) + tuple(int(x[1:]) for x in p[1:]))
        else:
            flush()
            out.append(line)
    flush()
    return "\n".join(out) + "\n", reports


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--batches", default=",".join(map(str, range(15))))
    ap.add_argument("--max-active", type=int, default=6)
    args = ap.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    reports = []
    for batch in map(int, args.batches.split(",")):
        start = time.perf_counter()
        path = args.source / f"angle_k_{batch}.kmb"
        source_raw = path.read_bytes()
        original = canonical_bytes(source_raw)
        reduced, witness1 = optimize(original)
        verify_witness(original, reduced, witness1)
        resynth, blocks = resynthesize(reduced, args.max_active)
        final, witness2 = optimize(resynth)
        verify_witness(resynth, final, witness2)
        before = Counter(p[0] for line in original.splitlines() if (p := line.split()))
        after = Counter(p[0] for line in final.splitlines() if (p := line.split()))
        if any(before[g] != after[g] for g in {"CCX", "CCZ", "HMR", "CZ"}):
            raise AssertionError("A nonlinear/measurement instruction changed")
        output = args.output / f"angle_k_{batch}.kmx"
        output.write_text(final)
        report = {"batch": batch, "source_sha256": hashlib.sha256(source_raw).hexdigest(),
                  "source_canonical_sha256": hashlib.sha256(original.encode()).hexdigest(),
                  "candidate_canonical_sha256": hashlib.sha256(final.encode()).hexdigest(),
                  "before": dict(before), "after": dict(after), "blocks": len(blocks),
                  "blocks_improved": sum(r["before"] > r["after"] for r in blocks),
                  "affine_gates_before_resynthesis": sum(r["before"] for r in blocks),
                  "affine_gates_after_resynthesis": sum(r["after"] for r in blocks),
                  "seconds": time.perf_counter() - start}
        reports.append(report)
        print(json.dumps({"batch": batch, "cx_before": before["CX"], "cx_after": after["CX"],
                          "blocks_improved": report["blocks_improved"], "seconds": report["seconds"]}), flush=True)
    result = {"status": "PASS_EXACT_AFFINE_BLOCK_REWRITES", "official_verifier": False,
              "toffoli_score_changed": False, "max_active": args.max_active,
              "optimizer_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "cancellation_sha256": hashlib.sha256(Path(__file__).with_name("cancel_commuting_xor.py").read_bytes()).hexdigest(),
              "loaders": reports}
    (args.output / "report.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
