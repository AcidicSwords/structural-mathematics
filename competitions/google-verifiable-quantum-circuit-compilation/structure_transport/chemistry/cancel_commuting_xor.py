"""Cancel identical X/CX gates through universally commuting instructions.

Unlike a reachable-table rewrite, every rule here is an operator/instrument
identity. Conditions are allowed only on diagonal phase gates. Search is
bounded for predictable optimizer runtime; the proof obligation is independent
of that bound. This pass does not claim a Toffoli-score reduction.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import re
import time
from collections import Counter
from pathlib import Path


def canonical_bytes(raw, fmt="kmb"):
    import kickmix
    c = kickmix.Circuit.from_file(io.BytesIO(raw), fmt)
    b = io.BytesIO()
    c.to_file(b, format="kmx")
    return b.getvalue().decode()


def canonical(path):
    return canonical_bytes(path.read_bytes(), path.suffix[1:])


def describe(line):
    p = line.split()
    if not p:
        return None
    op = p[0]
    qs = tuple(int(s[1:]) for s in p[1:] if re.fullmatch(r"q[0-9]+", s))
    if op in {"REGISTER", "APPEND_TO_REGISTER", "INFO_TAG"}:
        return op, qs, False
    return op, qs, "if" in p


def commutes_xor(gate, other):
    op, qs, cond = gate
    pop, pqs, pcond = other
    assert op in {"X", "CX"} and not cond
    target, controls = qs[-1], set(qs[:-1])
    if pop in {"REGISTER", "APPEND_TO_REGISTER", "INFO_TAG"}:
        return True
    if pop in {"X", "CX", "CCX"} and not pcond:
        other_target, other_controls = pqs[-1], set(pqs[:-1])
        return target not in other_controls and other_target not in controls
    if pop in {"Z", "CZ", "CCZ", "Z_POW"}:
        return target not in pqs
    if pop == "NEG":
        return True
    if pop in {"HMR", "R", "SWAP", "CSWAP"} and not pcond:
        return not (set(qs) & set(pqs))
    # Unknown data/control semantics cause a barrier, never a guessed rewrite.
    return False


def optimize(text, window=512):
    lines = text.splitlines()
    parsed = [describe(s) for s in lines]
    live = []
    cancelled, witnesses = set(), []
    for current, gate in enumerate(parsed):
        if gate is None:
            live.append(current)
            continue
        if gate[0] not in {"X", "CX"} or gate[2]:
            live.append(current)
            continue
        match = None
        crossed = []
        for earlier in reversed(live[-window:]):
            if earlier in cancelled:
                continue
            other = parsed[earlier]
            if other is None:
                continue
            if gate == other:
                match = earlier
                break
            if not commutes_xor(gate, other):
                break
            crossed.append(earlier)
        if match is None:
            live.append(current)
        else:
            cancelled.update((match, current))
            witnesses.append({"left": match, "right": current, "gate": lines[current],
                              "crossed": crossed})
    result = "\n".join(line for i, line in enumerate(lines) if i not in cancelled) + "\n"
    return result, witnesses


def verify_witness(text, optimized, witnesses):
    """Independent replay of the proposed cancellation transcript.

    Every gate between a pair must commute, unless an earlier certified
    cancellation has already removed it. No optimizer search state is trusted.
    """
    lines = text.splitlines()
    parsed = [describe(line) for line in lines]
    removed = set()
    for w in witnesses:
        left, right = w["left"], w["right"]
        if not 0 <= left < right < len(lines) or left in removed or right in removed:
            raise ValueError("Invalid or overlapping cancellation pair")
        g = parsed[left]
        if g != parsed[right] or g[0] not in {"X", "CX"} or g[2]:
            raise ValueError("Pair is not an unconditional identical involution")
        # Explicit conditions, separate from the search predicate.
        t, controls = g[1][-1], set(g[1][:-1])
        for i in range(left + 1, right):
            if i in removed or parsed[i] is None:
                continue
            op, qs, conditional = parsed[i]
            if op in {"REGISTER", "APPEND_TO_REGISTER", "INFO_TAG", "NEG"}:
                continue
            if op in {"X", "CX", "CCX"} and not conditional:
                valid = t not in qs[:-1] and qs[-1] not in controls
            elif op in {"Z", "CZ", "CCZ", "Z_POW"}:
                valid = t not in qs
            elif op in {"HMR", "R", "SWAP", "CSWAP"} and not conditional:
                valid = not (set(g[1]) & set(qs))
            else:
                valid = False
            if not valid:
                raise ValueError(f"Noncommuting instruction {i} crossed")
        removed.update((left, right))
    expected = "\n".join(line for i, line in enumerate(lines) if i not in removed) + "\n"
    if expected != optimized:
        raise ValueError("Transcript does not reproduce candidate bytes")
    return {"status": "PASS_UNIVERSAL_CANCELLATION_TRANSCRIPT", "cancelled_gates": len(removed),
            "pairs": len(witnesses), "scope": "Operator/instrument equality for all inputs, including entangled inputs; supported gate semantics"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--batches", default=",".join(map(str, range(15))))
    ap.add_argument("--window", type=int, default=512)
    args = ap.parse_args()
    if args.window < 1:
        raise ValueError("window must be positive")
    args.output.mkdir(parents=True, exist_ok=True)
    reports = []
    for batch in map(int, args.batches.split(",")):
        start = time.perf_counter()
        path = args.source / f"angle_k_{batch}.kmb"
        source_raw = path.read_bytes()
        source = canonical_bytes(source_raw)
        candidate, witnesses = optimize(source, args.window)
        proof = verify_witness(source, candidate, witnesses)
        out = args.output / f"angle_k_{batch}.kmx"
        out.write_text(candidate)
        before = Counter(p[0] for line in source.splitlines() if (p := line.split()))
        after = Counter(p[0] for line in candidate.splitlines() if (p := line.split()))
        report = {"batch": batch, "source_sha256": hashlib.sha256(source_raw).hexdigest(),
                  "source_canonical_sha256": hashlib.sha256(source.encode()).hexdigest(),
                  "candidate_canonical_sha256": hashlib.sha256(candidate.encode()).hexdigest(),
                  "before": dict(before), "after": dict(after), "proof": proof,
                  "seconds": time.perf_counter() - start}
        reports.append(report)
        (args.output / f"angle_k_{batch}_witness.json").write_text(json.dumps(witnesses, separators=(",", ":")) + "\n")
        print(json.dumps({"batch": batch, "cx_before": before["CX"], "cx_after": after["CX"],
                          "x_removed": before["X"] - after["X"], "seconds": report["seconds"]}), flush=True)
    result = {"status": "PASS_UNIVERSAL_CLIFFORD_CANCELLATIONS", "window": args.window,
              "official_verifier": False, "toffoli_score_changed": False,
              "optimizer_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), "loaders": reports}
    (args.output / "report.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
