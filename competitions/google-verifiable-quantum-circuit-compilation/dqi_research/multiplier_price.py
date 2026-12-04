"""Price isolated bilinear multiplier changes on the public paired DQI trajectories."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "leaderboard_run"))
from price_intervals import boundaries


def native_counts(path, cuts):
    shifts = (cuts[1], cuts[2])
    _, offsets = boundaries(path, shifts)
    digest = sha256()
    static_ccz = 0
    tail = b""
    with path.open("rb") as source:
        while chunk := source.read(4 << 20):
            digest.update(chunk)
            lines, sep, tail = (tail + chunk).rpartition(b"\n")
            if sep:
                static_ccz += (b"\n" + lines).count(b"\nCCZ ")
        static_ccz += tail.startswith(b"CCZ ")
        source.seek(offsets[0])
        scan = source.read(offsets[1] - offsets[0])
    groups = defaultdict(Counter)
    stack = []
    for i, line in enumerate(scan.splitlines()):
        if line.startswith(b"PUSH_CONDITION "):
            stack.append(i)
        elif line == b"POP_CONDITION":
            stack.pop()
        elif line.startswith((b"CCX ", b"CCZ ")):
            assert len(stack) == 1 and len(line.split()) == 4
            groups[stack[0]][line.split(maxsplit=1)[0]] += 1
    assert not stack and all(g == {b"CCX": 10, b"CCZ": 1} for g in groups.values())
    return digest.hexdigest(), sha256(scan).hexdigest(), static_ccz, len(groups)


def calculate(kmx, paired_file, portfolio_file, leader):
    paired = json.loads(paired_file.read_text())
    host = paired["paired_candidate"]["organizer"]
    portfolio = json.loads(portfolio_file.read_text())
    meta = paired["native_intervals"]
    digest, scan_digest, total_ccz, scan_cells = native_counts(
        kmx, meta["candidate_line_cuts"]
    )
    assert digest == meta["candidate_kmx_sha256"]
    assert scan_digest == meta["identical_intervals"]["root_scan"]["sha256"]
    assert host["circuit_sha256"] == portfolio["streamed_depth"]["kmb_sha256"]
    shots = host["verified_shots"]
    counts = host["shot_operation_counts"]
    assert counts.get("CSWAP", 0) == 0
    charged = Fraction(counts["CCX"] + counts["CCZ"], shots)
    assert float(charged) == host["toffoli_count"]
    active = Fraction(counts["CCZ"], shots) - (total_ccz - scan_cells)
    protected = 11 * active
    assert 0 <= protected <= charged
    lower = protected + (charged - protected) * Fraction(34, 42)
    paired_price = host["score"] * float(lower / charged)
    base = portfolio["reference_costs"]
    rows = portfolio["measured_rows"]
    upper = (
        (base["dqi"] / paired_price)
        * (base["invsqrt"] / rows["invsqrt"]["cost"])
        * (base["dfthcsos"] / rows["dfthcsos"]["cost"])
    ) ** (1 / 3)
    assert upper < leader
    return dict(
        candidate_kmx_sha256=digest,
        root_scan_sha256=scan_digest,
        paired_receipt_sha256=sha256(paired_file.read_bytes()).hexdigest(),
        portfolio_receipt_sha256=sha256(portfolio_file.read_bytes()).hexdigest(),
        paired_shots=shots,
        static_ccz=total_ccz,
        root_cells=scan_cells,
        executed_ccz=counts["CCZ"],
        executed_ccx=counts["CCX"],
        unchanged_root_gates_per_shot_lower=str(protected),
        paid_per_shot_before=str(charged),
        paid_per_shot_lower=str(lower),
        field_rank_lower_from_binary_code_table=34,
        donor_field_rank=42,
        num_qubits=host["num_qubits"],
        error_penalty=host["repetition_factor"],
        dqi_price_lower_on_paired_draw=paired_price,
        hybrid_portfolio_score_upper_on_paired_draw=upper,
        public_target=leader,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("kmx", "paired", "portfolio", "output"):
        p.add_argument(name, type=Path)
    p.add_argument("--target", type=float, default=35.26648)
    args = p.parse_args()
    result = calculate(args.kmx, args.paired, args.portfolio, args.target)
    with args.output.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(result, out, indent=2)
        out.write("\n")
    print(result)
