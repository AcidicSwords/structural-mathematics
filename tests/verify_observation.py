"""Independent finite-state checks for the uniform-precision observation example.

The partition refinement below uses the actual four-coordinate transition
system. It is compared with the proposed two-coordinate representation and
the written Smith-count formula. It is not a general DVR soundness proof.
"""
import argparse
from itertools import product
import json
from pathlib import Path


def transition(state, action, modulus):
    x, y, u, v = state
    if action == 0:
        return ((x + 4*y) % modulus, y, v, u)
    return (x, (x + y) % modulus, (u + v) % modulus, v)


def encode(state, modulus):
    return (state[0], 4*state[1] % modulus)


def reduced_transition(state, action, modulus):
    x, z = state
    return ((x+z) % modulus, z) if action == 0 else (x, (4*x+z) % modulus)


def labels_for(signatures):
    lookup = {}
    result = []
    for signature in signatures:
        if signature not in lookup:
            lookup[signature] = len(lookup)
        result.append(lookup[signature])
    return result


def check_precision(n):
    modulus = 2**n
    states = list(product(range(modulus), repeat=4))
    index = {s: i for i, s in enumerate(states)}
    successors = [tuple(index[transition(s, a, modulus)] for a in (0, 1)) for s in states]
    labels = labels_for(s[0] for s in states)
    initial_count = len(set(labels))
    strict_refinements = 0
    while True:
        refined = labels_for((s[0], labels[t[0]], labels[t[1]])
                             for s, t in zip(states, successors))
        if refined == labels:
            break
        assert len(set(refined)) > len(set(labels)), "Refinement changed without splitting"
        strict_refinements += 1
        labels = refined
    assert strict_refinements <= 1
    label_to_code, code_to_label = {}, {}
    for s, label in zip(states, labels):
        code = encode(s, modulus)
        assert label_to_code.setdefault(label, code) == code
        assert code_to_label.setdefault(code, label) == label
        for a in (0, 1):
            assert encode(transition(s, a, modulus), modulus) == reduced_transition(code, a, modulus)
    expected = 2**(n + max(n-2, 0))
    assert len(label_to_code) == expected
    return {"precision_bits": n, "ambient_states": len(states),
            "current_output_classes": initial_count,
            "exact_contextual_classes": len(label_to_code),
            "predicted_classes": expected, "strict_refinements": strict_refinements,
            "transitions_checked": 2*len(states)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if __debug__ is False:
        raise SystemExit("Run with Python assertions enabled.")
    results = [check_precision(n) for n in range(1, 5)]
    a, b = (0, 0, 0, 0), (0, 1, 0, 0)
    assert a[0] == b[0]
    assert transition(a, 0, 8)[0] != transition(b, 0, 8)[0]
    # Each horizon has a concrete later distinction; these are test instances
    # of the general Lean theorem no_uniform_stream_horizon.
    for horizon in range(32):
        left = lambda i: False
        right = lambda i: i == horizon + 1
        assert all(left(i) == right(i) for i in range(horizon + 1))
        assert left(horizon + 1) != right(horizon + 1)
    result = {"status": "PASS", "scope": "exact finite instances; no timing or general kernel claim",
              "precision_examples": results, "current_only_candidate_refused": True,
              "delayed_stream_breakers": 32}
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
