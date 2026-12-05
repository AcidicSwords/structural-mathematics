"""Audit the value action and the required evaluator summary of the native root scan."""

import argparse
from collections import Counter
from functools import reduce
from hashlib import file_digest, sha256
import json
from operator import xor
from pathlib import Path
import numpy as np

from build_selector import PARENT_TEXT
from check_native_width import declared_registers, fixed_mask_bits, echelon
from native_evaluator import OrganizerField, effective_mask

START, LAST = 99790899, 104769441


def scan_value_action(path):
    _, masks = declared_registers(path)
    classical = fixed_mask_bits(masks)
    stack, enabled = [], True
    initial = [1 << i for i in range(900)]
    wires = initial.copy()
    one = 1 << 900
    bit = 901
    counts = Counter()
    interval = sha256()
    with path.open("rb") as src:
        if file_digest(src, "sha256").hexdigest() != PARENT_TEXT:
            raise ValueError("Incorrect native parent")
        src.seek(0)
        for line_no, raw in enumerate(src, 1):
            if line_no > LAST:
                break
            inside = line_no > START
            if inside:
                interval.update(raw)
            if raw.startswith(b"PUSH_CONDITION "):
                stack.append(enabled)
                enabled = enabled and bool(classical[int(raw.partition(b"if b")[2])])
                continue
            if raw.startswith(b"POP_CONDITION"):
                enabled = stack.pop()
                continue
            if not enabled:
                continue
            if not inside and not raw.startswith((b"BIT_", b"HMR ")):
                continue
            op, cond, target = raw.partition(b" if b")
            if cond and not classical[int(target)]:
                continue
            cmd, *args = op.split()
            if inside:
                counts[cmd.decode()] += 1
            if cmd.startswith(b"BIT_"):
                j = int(args[0][1:])
                if cmd == b"BIT_INVERT":
                    classical[j] ^= 1
                elif cmd in (b"BIT_STORE0", b"BIT_STORE1"):
                    classical[j] = int(cmd == b"BIT_STORE1")
                else:
                    raise ValueError(cmd)
            elif cmd == b"HMR":
                classical[int(args[1][1:])] = 0
                if inside:
                    wires[int(args[0][1:])] = 0
            elif inside:
                ids = [int(x[1:]) for x in args]
                if cmd == b"CX":
                    a, b = ids
                    wires[b] ^= wires[a]
                elif cmd == b"CCX":
                    a, b, c = ids
                    wires[c] ^= 1 << bit
                    bit += 1
                elif cmd == b"X":
                    wires[ids[0]] ^= one
                elif cmd == b"SWAP":
                    a, b = ids
                    wires[a], wires[b] = wires[b], wires[a]
                elif cmd == b"R":
                    wires[ids[0]] = 0
                elif cmd not in (b"Z", b"CZ", b"CCZ", b"NEG"):
                    raise ValueError(cmd)
    if line_no <= LAST:
        raise ValueError("truncated source")
    if any(x >> 901 for x in wires):
        raise ValueError("formal products survive; pure affine transfer is unproved")
    low = (1 << 900) - 1
    raw = b"".join(x.to_bytes(113, "little") for x in wires)
    return dict(
        parent_kmx=PARENT_TEXT,
        first_inclusive=START + 1,
        last_inclusive=LAST,
        native_interval_sha256=interval.hexdigest(),
        fixed_mask_seed=13377339,
        hmr_tape="zero",
        effective_opcodes=dict(counts),
        abstract_and_symbols=bit - 901,
        product_symbols_surviving=0,
        affine_row_encoding_sha256=sha256(raw).hexdigest(),
        linear_rank=len(echelon([x & low for x in wires])),
        output_constants=sum(not (x & low) for x in wires),
        original_wire_carried_at_same_id=sum(a == b for a, b in zip(wires, initial)),
    )


def evaluator_width(locator_path, evaluator_path, data):
    for path, digest in (
        (
            locator_path,
            "a0a33883e7b37fa3bf5e029f2b9a8de0e44cbac00bbadbba6f60907ea4d7af1a",
        ),
        (
            evaluator_path,
            "2822946cdb8a69fa47aea177657e0d7c7ede0f0404c23cb0d5e46b1fc1d04b3d",
        ),
    ):
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected field binding {path}")
    expected = "77f3641786caa607c001cba387e647dbdd786853007d14fe3a96a700673c642c"
    if sha256(data).hexdigest() != expected:
        raise ValueError("Expected the published physical gate-time trace")
    with np.load(locator_path) as loc:
        positions = loc["host_positions"].copy()
    with np.load(evaluator_path) as f:
        evalu = {
            k: f[k]
            for k in ("frame_offsets", "frame_wires", "inverse_frames", "trace_dual")
        }
    offset = 0
    masks = []
    for j, (lo, hi) in enumerate(
        zip(evalu["frame_offsets"][:-1], evalu["frame_offsets"][1:])
    ):
        n = int(hi - lo)
        masks.append(
            effective_mask(evalu, j, data[offset : offset + n], bool(data[offset + n]))
        )
        offset += n + 1 + 2 * 192
    if offset != len(data):
        raise ValueError("Unparsed bytes")
    field = OrganizerField()
    trace = np.zeros(4096, dtype=np.uint16)
    words = np.arange(4096, dtype=np.uint16)
    for j in range(12):
        trace ^= field.power(words, 1 << j)
    assert np.all(trace < 2)
    points = field.exponents[positions]
    mult = np.array(masks, dtype=np.uint16)
    cols = []
    for i in range(35):
        for b in range(12):
            cols.append(
                trace[field.mul(field.mul(mult, field.power(points, i)), 1 << b)]
            )
    rows = [
        int.from_bytes(r.tobytes(), "little")
        for r in np.packbits(np.array(cols).T, axis=1, bitorder="little")
    ]
    base = list(range(34))
    fixed = reduce(xor, (rows[j] for j in base), 0)
    basis = {}
    selected = []
    for k in range(34, len(points)):
        row = fixed ^ rows[k]
        while row:
            idx = row.bit_length() - 1
            if idx not in basis:
                basis[idx] = row
                selected.append(k)
                break
            row ^= basis[idx]
        if len(basis) == 420:
            break
    if len(basis) != 420:
        raise ValueError("Insufficient distinguishing roots")
    if len(set(positions.tolist())) != len(positions):
        raise ValueError("Repeated physical positions")
    independent_context_signs = 0
    rng = np.random.default_rng(147319)
    for coefficients in rng.integers(0, 4096, size=(16, 35), dtype=np.uint16):
        # Independent Horner evaluation across all 4,026 positions.
        evaluations = np.zeros(len(points), dtype=np.uint16)
        for coefficient in reversed(coefficients):
            evaluations = field.mul(evaluations, points) ^ coefficient
        signs = trace[field.mul(mult, evaluations)]
        fixed_sign = int(np.bitwise_xor.reduce(signs[base]))
        packed = sum(int(x) << (12 * i) for i, x in enumerate(coefficients))
        for j in selected:
            assert ((fixed ^ rows[j]) & packed).bit_count() % 2 == (
                fixed_sign ^ int(signs[j])
            )
            independent_context_signs += 1
    # A nonzero field polynomial may have roots. Exclude every polynomial
    # vanishing at one of the at most 454 queried positions.
    count_bound = (4096 - len(base) - len(selected)) * 4096**34
    assert count_bound > 2**419
    return dict(
        native_event_sha256=expected,
        positions=len(rows),
        nonzero_site_masks=sum(bool(v) for v in masks),
        base_site_indices=base,
        distinguishing_last_site_indices=selected,
        binary_rank=len(basis),
        independent_context_signs=independent_context_signs,
        degrees_of_freedom=35 * 12,
        sites_used=len(base) + len(selected),
        lower_fraction_numerator=4096 - len(base) - len(selected),
        lower_fraction_denominator=4096,
        guaranteed_distinguishable_polynomials=count_bound,
        min_fixed_width_summary_bits=(count_bound - 1).bit_length(),
        selected_probe_rows_sha256=sha256(
            b"".join((fixed ^ rows[k]).to_bytes(53, "little") for k in selected)
        ).hexdigest(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent_kmx", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument(
        "--events", type=Path, help="Reuse the digest-checked physical event tape"
    )
    args = parser.parse_args()
    if args.result.exists():
        raise FileExistsError(args.result)
    directory = Path(__file__).resolve().parent
    loc = directory / "native_locator_binding.npz"
    ev = directory / "native_evaluator_binding.npz"
    value = scan_value_action(args.parent_kmx)
    if args.events:
        data = args.events.read_bytes()
    else:
        from check_native_masks import measured_events

        with (
            np.load(loc, allow_pickle=False) as a,
            np.load(ev, allow_pickle=False) as b,
        ):
            data, _ = measured_events(args.parent_kmx, dict(a), dict(b))
    width = evaluator_width(loc, ev, data)
    with args.result.open("x", encoding="utf8", newline="\n") as out:
        json.dump(dict(value_action=value, evaluator_summary=width), out, indent=2)
        out.write("\n")
    print(
        "Value action rank",
        value["linear_rank"],
        "; exact reusable evaluator bits",
        width["min_fixed_width_summary_bits"],
    )


if __name__ == "__main__":
    main()
