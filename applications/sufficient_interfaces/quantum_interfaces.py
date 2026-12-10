"""Exact local paid-gate certificates from a pinned public inverse KMX.

Only Python's standard library and git are needed. This module does not
execute repository code or alter the source. The local contract is the
full affine cube of active input bits under each listed clean-entry
hypothesis, with sign and quantum output restoration on every HMR tape.
It does not claim a new competition price or a lower bound on other
interfaces, approximate circuits, or the complete candidate portfolio.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import hashlib
import json
import re
import subprocess

PIN = "25f1e77b3a1ba2b40e1db8184029dc70ef9dcba4"
QUANTUM = "competitions/google-verifiable-quantum-circuit-compilation/"
CONTEXT = QUANTUM + "contextual_compilation/"
SOURCE = CONTEXT + "invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmx"
MACROS = CONTEXT + "invsqrt/evidence/public_frontier_macro_certificates.json"
SOURCE_HASH = "6cd93f36060d67d7b333135480584a497e5386cb302b05d096537ab8febde6a4"
MACRO_HASH = "9241d74377b6dd5e17589dcbf0a785b830fa83c7da47cd3340b6c8d1146ce34e"


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def pinned(repo, path):
    """Read a literal tracked blob at PIN in either a bare or working repo."""
    return subprocess.check_output(["git", "-C", str(Path(repo).resolve()),
                                    "show", PIN + ":" + path])


def degree(anf):
    return max((term.bit_count() for term in anf), default=0)


def mobius(values, n):
    """Truth vector to squarefree ANF, or conversely."""
    values = list(values)
    if len(values) != 1 << n:
        raise ValueError("Truth vector size disagrees with active dimension")
    for i in range(n):
        s = 1 << i
        for base in range(0, len(values), s + s):
            for j in range(base, base + s):
                values[j + s] ^= values[j]
    return values


def evaluate(anf, x):
    return sum((x & t) == t for t in anf) & 1


@lru_cache(maxsize=None)
def truth_column(i, n):
    size = 1 << n
    low_run = (1 << (1 << i)) - 1
    block = low_run << (1 << i)
    width = 2 << i
    while width < size:
        block |= block << width
        width *= 2
    return block


def active_macro(lines, row):
    """Replay a block independently on the full free-bit cube and every tape.

    Packed bits enumerate data, while an outer loop enumerates HMR outcomes.
    Only operations actually encountered in the 48 pinned blocks are accepted.
    """
    start, end = row["start_index"], row["end_index"]
    block = lines[start:end + 1]
    if digest("\n".join(block).encode()) != row["block_sha256"]:
        raise ValueError("KMX interval mismatch")
    if block[0] != "PUSH_CONDITION if b" + str(row["condition_bit"]) or block[-1] != "POP_CONDITION":
        raise ValueError("Active-guard framing changed")
    qs = sorted({int(q) for line in block for q in re.findall(r"\bq([0-9]+)\b", line)})
    zeros = set(row["assumed_zero_qubits"])
    if row["assumed_one_qubits"] or qs != row["local_qubits"] or not zeros <= set(qs):
        raise ValueError("Unexpected local chart")
    free = [q for q in qs if q not in zeros]
    k = len(free)
    width = 1 << k
    full = (1 << width) - 1
    inputs = {q: 0 for q in zeros}
    inputs.update({q: truth_column(i, k) for i, q in enumerate(free)})
    count = sum(line.startswith("HMR ") for line in block)
    assert count == row["fresh_outcomes"] and k == row["variable_input_qubits"]
    phase, paid_counts = None, set()
    for tape in range(1 << count):
        q = dict(inputs)
        b, guards, sign, fresh, paid = {}, [True], 0, 0, 0
        for line in block[1:-1]:
            op, *args = line.split()
            active = guards[-1]
            if "if" in args:
                if args[-2] != "if":
                    raise ValueError("Malformed condition")
                active = active and b[args[-1]]
                args = args[:-2]
            if op == "PUSH_CONDITION":
                guards.append(active)
                continue
            if op == "POP_CONDITION":
                guards.pop()
                continue
            if op == "HMR":
                outcome = (tape >> fresh) & 1
                fresh += 1
            if not active:
                continue
            wires = [int(v[1:]) for v in args if v.startswith("q")]
            if op == "X":
                q[wires[0]] ^= full
            elif op == "CX":
                q[wires[1]] ^= q[wires[0]]
            elif op == "CCX":
                q[wires[2]] ^= q[wires[0]] & q[wires[1]]
                paid += 1
            elif op in ("NEG", "Z", "CZ", "CCZ"):
                mask = full
                for wire in wires:
                    mask &= q[wire]
                sign ^= mask
                paid += op == "CCZ"
            elif op == "HMR":
                if outcome:
                    sign ^= q[wires[0]]
                q[wires[0]] = 0
                b[args[1]] = bool(outcome)
            else:
                raise ValueError("Unsupported gate: " + op)
        if q != inputs or guards != [True] or fresh != count:
            raise ValueError("Dirty active boundary or malformed tape")
        if phase is not None and phase != sign:
            raise ValueError("Uncorrected internal measurement phase")
        phase = sign
        paid_counts.add(paid)
    if len(paid_counts) != 1:
        raise ValueError("This source expected fixed active-branch price")
    coeff = mobius([(phase >> x) & 1 for x in range(width)], k)
    anf = [i for i, v in enumerate(coeff) if v]
    embedding = lambda t: sum(1 << qs.index(q) for i, q in enumerate(free) if t >> i & 1)
    if sorted(embedding(t) for t in anf) != sorted(row["phase_ANF"]):
        raise ValueError("New ANF disagrees with archived certificate")
    return {"active_qubits": free, "anf": anf, "degree": degree(anf),
            "paid": next(iter(paid_counts)), "tape_count": 1 << count,
            "assignments": width << count, "block_sha256": row["block_sha256"],
            "start_zero_based": start, "end_zero_based": end}


def independent_basis(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return list(pivots.values())


def coordinate_anf(anf, basis):
    """Express a truth function in y_i=<basis_i,x> coordinates."""
    n = len(basis)
    if len(independent_basis(basis)) != n:
        raise ValueError("Noninvertible basis")
    truth = [None] * (1 << n)
    for x in range(1 << n):
        y = sum(((x & b).bit_count() & 1) << i for i, b in enumerate(basis))
        truth[y] = evaluate(anf, x)
    assert all(v is not None for v in truth)
    return [i for i, v in enumerate(mobius(truth, n)) if v]


def carrier(terms, k, n):
    rows = []
    for iset in combinations(range(n), k - 1):
        partial = sum(1 << j for j in iset)
        row = 0
        for t in terms:
            if t.bit_count() == k and t & partial == partial:
                row ^= t ^ partial
        rows.append(row)
    return independent_basis(rows)


def wedge4(a, b, pairs):
    """Top coefficient of a ∧ b for alternating 2-forms in four coordinates."""
    return sum((a >> i & 1) * (b >> j & 1)
               for i, u in enumerate(pairs) for j, v in enumerate(pairs)
               if not (u & v)) & 1


@lru_cache(maxsize=1)
def complementary_pairs():
    """The 280 unordered complementary simple pairs in a four-dimensional carrier."""
    pairs = [sum(1 << j for j in ij) for ij in combinations(range(4), 2)]
    simple = {}
    for a, b in combinations(range(1, 16), 2):
        v = 0
        for i, (j, k) in enumerate(combinations(range(4), 2)):
            coord = ((a >> j & 1) & (b >> k & 1)) ^ ((a >> k & 1) & (b >> j & 1))
            v |= coord << i
        simple.setdefault(v, (a, b))
    assert len(simple) == 35 and 0 not in simple
    output = [(a, b, (*simple[a], *simple[b])) for a, b in combinations(sorted(simple), 2)
              if wedge4(a, b, pairs)]
    assert len(output) == 280
    return tuple(output)


def quartic_obstruction(anf, n):
    """Decide the two-paid-gate quartic normal form, with workspace available.

    A successful witness gives coordinates and two products whose free phase
    readouts realize the source truth function including its quadratic tail.
    """
    if degree(anf) != 4:
        raise ValueError("Expected a quartic sign phase")
    H = carrier(anf, 4, n)
    if len(H) != 4:
        return {"refutes_two": True, "reason": "quartic_carrier_rank", "rank": len(H)}
    basis = list(H)
    for i in range(n):
        if len(independent_basis([*basis, 1 << i])) > len(basis):
            basis.append(1 << i)
    transformed = coordinate_anf(anf, basis)
    assert [t for t in transformed if t.bit_count() == 4] == [15]
    cubics = [t for t in transformed if t.bit_count() == 3]
    pairs = [sum(1 << j for j in ij) for ij in combinations(range(4), 2)]
    columns = []
    for j in range(4, n):
        columns.append(sum(1 << i for i, p in enumerate(pairs) if (p | 1 << j) in cubics))
    span = independent_basis(columns)
    two_out = [t for t in cubics if (t & 15).bit_count() < 2]
    wedge = wedge4(span[0], span[1], pairs) if len(span) == 2 else None
    reason = ("cubic_with_two_transverse_legs" if two_out
              else "transverse_rank_above_two" if len(span) > 2
              else "isotropic_transverse_plane" if len(span) == 2 and not wedge
              else None)
    witness = None
    if reason is None:
        for a, b, forms in complementary_pairs():
            if not set(span) <= {0, a, b, a ^ b}:
                continue
            # Recompute in the successful frame. Internal cubic coefficients
            # can all be absorbed into AB*L + CD*M.
            new_basis = []
            for u in forms:
                v = 0
                for i in range(4):
                    if u >> i & 1:
                        v ^= basis[i]
                new_basis.append(v)
            new_basis.extend(basis[4:])
            normal = coordinate_anf(anf, new_basis)
            assert [t for t in normal if t.bit_count() == 4] == [15]
            L, M = 0, 0
            for t in normal:
                if t.bit_count() == 3:
                    if t & 3 == 3:
                        L ^= t ^ 3
                    else:
                        assert t & 12 == 12
                        M ^= t ^ 12
            Q = [t for t in normal if t.bit_count() <= 2]
            for y in range(1 << n):
                ab = int(y & 3 == 3)
                cd = int(y & 12 == 12)
                ly = (y & L).bit_count() & 1
                my = (y & M).bit_count() & 1
                for tape in (0, 1):
                    phase = ((ab ^ my) & cd) ^ (ab & ly) ^ evaluate(Q, y)
                    phase ^= (tape & ab) ^ (tape & (y & 1) & (y >> 1 & 1))
                    assert phase == evaluate(normal, y)
            witness = {"basis_masks": new_basis, "L": L, "M": M, "Q": Q}
            break
        if witness is None:
            reason = "no_complementary_simple_pair"
    return {"refutes_two": reason is not None, "reason": reason, "witness": witness,
            "basis_masks": basis, "quartic_mask": 15,
            "cubic_masks": sorted(cubics), "ordered_pair_masks": pairs,
            "transverse_columns": columns, "transverse_basis": span,
            "transverse_rank": len(span), "wedge": wedge}


def translated_pair(block, direction=1):
    """Build an exact zero-paid realization of a composed translated pair."""
    n = len(block["active_qubits"])
    source = block["anf"]
    if degree(source) != 3 or not 1 <= direction < 1 << n:
        raise ValueError("Need a nontrivial translation of a cubic source")
    truth = [evaluate(source, x) ^ evaluate(source, x ^ direction)
             for x in range(1 << n)]
    anf = [i for i, a in enumerate(mobius(truth, n)) if a]
    assert degree(anf) <= 2
    gates = []
    for t in anf:
        ids = [str(q) for j, q in enumerate(block["active_qubits"]) if t >> j & 1]
        gates.append(("NEG", "Z", "CZ")[len(ids)] + "".join(" q" + i for i in ids))
    for x in range(1 << n):
        actual = 0
        for gate in gates:
            args = gate.split()[1:]
            actual ^= int(all((x >> block["active_qubits"].index(int(a[1:])) & 1) for a in args))
        assert actual == truth[x]
    return {"source_start_zero_based": block["start_zero_based"],
            "direction_mask": direction, "replacement_anf": anf,
            "replacement_gates": gates, "separate_paid": 2, "joint_paid": 0,
            "scope": "Constructed translated pair; not a detected adjacent pair in the portfolio."}


def audit(repo):
    source_blob, records_blob = pinned(repo, SOURCE), pinned(repo, MACROS)
    if digest(source_blob) != SOURCE_HASH or digest(records_blob) != MACRO_HASH:
        raise ValueError("Unexpected pinned source/certificate hash")
    lines = source_blob.decode().splitlines()
    rows = json.loads(records_blob)["macros"]
    blocks, rejected, counts = [], [], Counter()
    for row in rows:
        if row["status"] != "PASS_EXACT_LOCAL_MACRO":
            rejected.append(row["start_index"])
            continue
        block = active_macro(lines, row)
        start = block["start_zero_based"]
        lower = block["degree"] - 2
        block["degree_lower"] = lower
        if lower < block["paid"]:
            obstruction = quartic_obstruction(block["anf"], len(block["active_qubits"]))
            if obstruction["refutes_two"]:
                lower = max(lower, 3)
                block["quartic_obstruction"] = obstruction
        if lower != block["paid"]:
            raise AssertionError("Unresolved local optimum: " + str(start))
        block["certified_active_optimum"] = lower
        counts[lower] += 1
        if start <= 11301:
            path = CONTEXT + "math_bridge/macro_domains/macro_%05d.json" % (start + 1)
            raw = pinned(repo, path)
            domain = json.loads(raw)
            qs = row["local_qubits"]
            zeros = set(row["assumed_zero_qubits"])
            allow = sorted(x for x in range(1 << len(qs))
                           if not any(x >> qs.index(q) & 1 for q in zeros))
            if (domain["status"] != "PASS_PREFIX_BOUNDARY"
                    or domain["start_index"] != start
                    or domain["certificate"]["block_sha256"] != block["block_sha256"]
                    or sorted(domain["allowed_input_patterns"]) != allow
                    or domain["source_prefix_sha256"] != digest("\n".join(lines[:start]).encode())):
                raise AssertionError("Pinned prefix-domain table disagrees with local cube")
            block["archived_prefix_table_sha256"] = digest(raw)
        blocks.append(block)
    assert len(blocks) == 48 and len(rejected) == 19
    return {"status": "LOCAL_OPTIMA_ONLY", "commit": PIN,
            "kmx": SOURCE, "source_sha256": SOURCE_HASH, "macro_receipt_sha256": MACRO_HASH,
            "active_optima_histogram": dict(sorted(counts.items())),
            "entry_cube_and_tape_assignments": sum(b["assignments"] for b in blocks),
            "matched_archived_prefix_tables": sum("archived_prefix_table_sha256" in b for b in blocks),
            "degree_tight": sum(b["paid"] == b["degree_lower"] for b in blocks),
            "quartic_tight": sum("quartic_obstruction" in b for b in blocks),
            "refused_intervals_zero_based": rejected,
            "constructed_cross_block_example": translated_pair(blocks[0]), "blocks": blocks}
