"""Search complete entry-phase blocks for a decomposable alternating cubic.

This is an explicitly selected proposal engine for entry_phase.py. It retains
the same full-domain identity checks and untouched complete circuit checkers.
"""
from __future__ import annotations
from itertools import combinations
import json
from pathlib import Path
import sys

import contextual_layer as context
import contract_and_layers as local
import entry_phase
from trajectory_span import Span, COMPETITION, sha

sys.path.insert(0, str(COMPETITION / "inverse_research"))
from compile_phase_repairs import cubic_gates


def fit(target, columns, local_wires, domain, values):
    sampled = {q: context.pack_samples(v, values) for q, v in columns.items()}
    basis = Span()
    basis.add((1 << len(values))-1, ())
    for q, value in sampled.items():
        basis.add(value, (q,))
    for a, b in combinations(sampled, 2):
        basis.add(sampled[a] & sampled[b], (a, b))
    coordinates = [q for q in local_wires if q in columns]
    for a, b, c in combinations(coordinates, 3):
        basis.add(sampled[a] & sampled[b] & sampled[c], (a, b, c))
    solution = basis.solve(context.pack_samples(target, values))
    if solution is None:
        return None
    cubic_terms = {sum(1 << q for q in term) for term in solution if len(term) == 3}
    free = {sum(1 << q for q in term) for term in solution if len(term) < 3}
    if not cubic_terms:
        forms = []
    else:
        contraction = Span()
        for a, b in combinations(coordinates, 2):
            row = 0
            for c in coordinates:
                if c not in (a, b) and ((1 << a) | (1 << b) | (1 << c)) in cubic_terms:
                    row ^= 1 << c
            contraction.add(row, row)
        if len(contraction.rows) != 3:
            return None
        forms = contraction.features
        product = {0}
        for form in forms:
            product = local.pmul(product, {1 << q for q in columns if form >> q & 1})
        if {m for m in product if m.bit_count() == 3} != cubic_terms:
            return None
        free ^= {m for m in product if m.bit_count() < 3}
    actual = 0
    for monomial in free:
        term = domain
        for q in columns:
            if monomial >> q & 1:
                term &= columns[q]
        actual ^= term
    if forms:
        term = domain
        for form in forms:
            parity = 0
            for q, mask in columns.items():
                if form >> q & 1:
                    parity ^= mask
            term &= parity
        actual ^= term
    if actual != target:
        return None
    return {"free": [tuple(q for q in columns if monomial >> q & 1) for monomial in sorted(free)],
            "cubic": None, "affine_cubic_forms": forms, "paid_gates": int(bool(forms)),
            "sample_rank": len(basis.rows)}


def phase_gates(fitted, guard):
    result = [("NEG", "Z", "CZ")[len(term)] + "".join(f" q{q}" for q in term) + f" if b{guard}"
              for term in fitted["free"]]
    if fitted["affine_cubic_forms"]:
        result.append(f"PUSH_CONDITION if b{guard}")
        result.extend(cubic_gates(fitted["affine_cubic_forms"]))
        result.append("POP_CONDITION")
    return result


if __name__ == "__main__":
    # Discovery code is selectable; the independent acceptance checkers are not.
    entry_phase.fit = fit
    entry_phase.phase_gates = phase_gates
    entry_phase.main()
    work = Path(sys.argv[sys.argv.index("--work")+1])
    path = work / "entry_phase.json"
    result = json.loads(path.read_text())
    result["proposal_engine"] = "full alternating-cubic flattening"
    result["proposal_engine_sha256"] = sha(__file__)
    result["cubic_synthesizer_sha256"] = sha(COMPETITION / "inverse_research/compile_phase_repairs.py")
    path.write_text(json.dumps(result, indent=2) + "\n")
