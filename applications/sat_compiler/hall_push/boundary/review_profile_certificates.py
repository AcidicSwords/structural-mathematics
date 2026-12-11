"""Independent adversarial review of root's weighted and dominance readers."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from profile_dp import (
    State, Weight, acquire_profiles, verify_profiles, source_masks, acquire_symbolic,
    solve_by_profiles, verify_profile_result,
)
from profile_frontier import (
    acquire_frontier, verify_frontier, candidate_successors, can_replace,
    solve_by_frontier, verify_frontier_result,
)


def force_bad_dominator(formula, pins, index, bad_condition, good_condition):
    good = acquire_frontier(formula, pins)
    assert verify_frontier(good)
    _, _, _, covered, neighbors, exterior = source_masks(formula, pins)
    candidates, _ = candidate_successors(good.layers[index], index, len(pins),
                                         covered, neighbors, exterior)
    bad = next(state for state in candidates if bad_condition(state))
    witness = next(state for state in candidates if good_condition(state))
    assert not can_replace(witness, bad)
    changed = deepcopy(good)
    layers = list(changed.layers)
    layers[index + 1] = {bad: candidates[bad]}
    changed.layers = tuple(layers)
    maps = list(changed.dominators)
    maps[index] = {state: bad for state in candidates}
    changed.dominators = tuple(maps)
    assert not verify_frontier(changed)


def main():
    checks = []
    force_bad_dominator(((1, 2), (3,), (-2, -3)), (1, 2, 3), 1,
                        lambda s: s.future_blocked != 0, lambda s: s.future_blocked == 0)
    checks.append("future-pin blocker cannot be omitted from dominance")
    force_bad_dominator(((1, 2),), (1, 2), 0,
                        lambda s: s.covered == 0, lambda s: s.covered != 0)
    checks.append("covered-block inclusion cannot be reversed")
    force_bad_dominator(((1, 2), (3,), (-2, -3)), (1, 2), 1,
                        lambda s: s.outside_blocked != 0, lambda s: s.outside_blocked == 0)
    checks.append("additional exterior blockers invalidate replacement")

    good = acquire_frontier(((1, 2), (3,), (-2, -3)), (1, 2, 3))
    changed = deepcopy(good)
    maps = list(changed.dominators)
    maps[0] = dict(maps[0])
    maps[0].pop(next(iter(maps[0])))
    changed.dominators = tuple(maps)
    assert not verify_frontier(changed)
    checks.append("every candidate requires a dominating-survivor certificate")
    changed = deepcopy(good)
    state = next(iter(changed.layers[1]))
    changed.layers[1][state] = -1
    assert not verify_frontier(changed)
    checks.append("forged prefix representative is rejected")
    changed = deepcopy(good)
    changed.layers[-1].clear()
    assert not verify_frontier(changed)
    checks.append("terminal frontier cannot silently disappear")

    weighted = acquire_profiles(((1, 2), (-2, -3)), (1, 2))
    for position in range(3):
        changed = deepcopy(weighted)
        state, weight = next(iter(changed.layers[-1].items()))
        fields = [state.covered, state.future_blocked, state.outside_blocked]
        fields[position] |= 1 << 20
        del changed.layers[-1][state]
        changed.layers[-1][State(*fields)] = weight
        assert not verify_profiles(changed)
    checks.append("all three out-of-range state masks are rejected")
    changed = deepcopy(weighted)
    state = next(iter(changed.layers[-1]))
    old = changed.layers[-1][state]
    changed.layers[-1][state] = Weight(old.count, 1 << len(changed.pins))
    assert not verify_profiles(changed)
    checks.append("representative cannot select unprocessed or nonexistent pins")

    interface, reason = acquire_symbolic(((),))
    assert interface is not None, reason
    for solve, verify in ((solve_by_profiles, verify_profile_result),
                          (solve_by_frontier, verify_frontier_result)):
        result = solve(interface)
        assert result.status == "unsat" and verify(interface, result)
        changed = deepcopy(result)
        changed.certificate["outcomes"] = ()
        assert not verify(interface, changed)
    checks.append("both UNSAT readers require all terminal rejections")

    interface, reason = acquire_symbolic(((1, 2),))
    assert interface is not None, reason
    for solve, verify in ((solve_by_profiles, verify_profile_result),
                          (solve_by_frontier, verify_frontier_result)):
        result = solve(interface)
        assert result.status == "sat" and verify(interface, result)
        changed = deepcopy(result)
        changed.values = {1: False, 2: False}
        assert not verify(interface, changed)
    checks.append("both SAT readers bind the reported witness to the checked evaluation")

    receipt = {"status": "PASS", "checks": checks, "check_groups": len(checks),
               "source_sha256": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                                 for name in ("profile_dp.py", "profile_frontier.py")},
               "scope": "Adversarial certificate review; complements root exhaustive recurrence tests. No full Python verification is claimed."}
    (HERE / "profile_review.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
