"""Find an arithmetic plan with at most two distinct non-target intermediates.

All inputs persist, values lie in [1, limit], and target hits persist. Returned
instructions refer to integer values. Register assignment is a separate step.
"""

import argparse
import itertools
import json
from math import isqrt

from santa_optima import recipes


def partners(target, operand, limit):
    """Each (partner, operation, left, right) solves one oriented equation."""
    t, a = target, operand
    if t > a:
        yield t - a, "+", a, t - a
    if t + a <= limit:
        yield t + a, "-", t + a, a
    if a > t:
        yield a - t, "-", a, a - t
    if t % a == 0:
        yield t // a, "*", a, t // a
    if a % t == 0:
        yield a // t, "/", a, a // t
    if t * a <= limit:
        yield t * a, "/", t * a, a


def doubles(target):
    if target % 2 == 0:
        yield target // 2, "+"
    root = isqrt(target)
    if root * root == target:
        yield root, "*"


def two_helpers(inputs, targets, limit):
    """Return a witness or None. A nonempty input set makes 1 directly."""
    known = set(inputs)
    requested = set(targets)
    if (
        type(limit) is not int
        or limit < 1
        or not known
        or any(type(v) is not int or not 1 <= v <= limit for v in known | requested)
    ):
        raise ValueError(
            "Expected a nonempty input set and positive integers within the limit"
        )
    goals = tuple(sorted(requested - known))
    direct = recipes(sorted(known), limit)

    def lookup(value, extra):
        if value in direct:
            return direct[value]
        for operand in extra:
            for partner, op, left, right in partners(value, operand, limit):
                if partner in known or partner in extra:
                    return op, left, right
        return None

    def close(extra):
        extra = set(extra)
        path = []
        while True:
            before = len(path)
            for target in goals:
                if target in extra or target in known:
                    continue
                rule = lookup(target, extra)
                if rule is not None:
                    path.append((target, *rule))
                    extra.add(target)
            if len(path) == before:
                return extra, path

    free, prefix = close(())
    known.update(free)
    goals = tuple(v for v in goals if v not in known)
    if not goals:
        return prefix
    direct = recipes(sorted(known), limit)
    first = direct.keys() - known - set(goals)
    anchors = set()
    for t in goals:
        for a in itertools.chain(known, goals):
            if a != t:
                anchors.update(v for v, *_ in partners(t, a, limit))
        anchors.update(v for v, _ in doubles(t))
    anchors.difference_update(known, goals)

    # If the first helper is used only to make the second, the second by
    # itself must unlock every remaining goal.
    for y in anchors:
        unlocked, finish = close((y,))
        if not all(t in unlocked for t in goals):
            continue
        if y in first:
            return [*prefix, (y, *direct[y]), *finish]
        for operand in known:
            for x, op, left, right in partners(y, operand, limit):
                if x in first:
                    return [*prefix, (x, *direct[x]), (y, op, left, right), *finish]
        for x, op in doubles(y):
            if x in first:
                return [*prefix, (x, *direct[x]), (y, op, x, x), *finish]

    for x in first:
        available, between = close((x,)) if x in anchors else ({x}, [])
        prefix_x = [*prefix, (x, *direct[x]), *between]
        pending = [t for t in goals if t not in available]
        if not pending:
            return prefix_x
        # If x has no old or goal partner, any goal reading x must use y.
        # Otherwise the first remaining goal made after y can use any anchor.
        with_x = (v for t in goals for v, *_ in partners(t, x, limit))
        candidates = itertools.chain(anchors, with_x) if x in anchors else with_x
        for y in candidates:
            if y in known or y in available or y in requested:
                continue
            rule = lookup(y, available)
            if rule is None:
                continue
            reached, finish = close((*available, y))
            if all(t in reached for t in pending):
                return [*prefix_x, (y, *rule), *finish]
    return None


def verify(inputs, targets, limit, path):
    seen = set(inputs)
    for v, op, a, b in path:
        if a not in seen or b not in seen or v in seen:
            raise ValueError("Invalid input or repeated output in plan")
        if op == "/" and a % b:
            raise ValueError("Inexact division")
        operations = {"+": a + b, "-": a - b, "*": a * b, "/": a // b}
        if operations[op] != v or not 1 <= v <= limit:
            raise ValueError("Wrong arithmetic result")
        seen.add(v)
    if not set(targets) <= seen or len(seen - set(inputs) - set(targets)) > 2:
        raise ValueError("Target or helper budget violated")


def exhaustive_checks():
    """Compare with the complete reachability graph, independently of inverse partners."""
    checked = positives = 0
    for limit in (7, 9):
        universe = tuple(range(1, limit + 1))
        for count in (1, 2):
            for inputs in itertools.combinations(universe, count):
                initial = frozenset(inputs)
                front = [initial]
                visited = {initial}
                while front:
                    state = front.pop()
                    for a, b in itertools.product(state, repeat=2):
                        results = {a + b, a - b, a * b}
                        if a % b == 0:
                            results.add(a // b)
                        for v in results - state:
                            if 1 <= v <= limit and state | {v} not in visited:
                                extension = state | {v}
                                front.append(extension)
                                visited.add(extension)
                for size in range(4):
                    for targets in itertools.combinations(universe, size):
                        wants = set(targets)
                        feasible = any(
                            wants <= state and len(state - initial - wants) <= 2
                            for state in visited
                        )
                        path = two_helpers(inputs, targets, limit)
                        if feasible != (path is not None):
                            raise ValueError((inputs, targets, limit, feasible))
                        if path is not None:
                            verify(inputs, targets, limit, path)
                            positives += 1
                        checked += 1
    return {
        "decisions": checked,
        "witnesses": positives,
        "exclusions": checked - positives,
    }


def compare_enumeration():
    """Count forward operand pairs and inverse queries on one fixed infeasible instance."""
    from unittest.mock import patch
    import santa_optima

    inputs = [13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    targets, limit = {999979, 999983}, 1000000
    counts = {}
    for name, module in (("enumeration", santa_optima.__name__), ("join", __name__)):
        forward_pairs = inverse_queries = 0
        direct_recipes, inverse_partners = recipes, partners

        def forward(values, bound):
            nonlocal forward_pairs
            forward_pairs += len(values) * (len(values) + 1) // 2
            return direct_recipes(values, bound)

        def backward(target, operand, bound):
            nonlocal inverse_queries
            inverse_queries += 1
            yield from inverse_partners(target, operand, bound)

        with (
            patch(module + ".recipes", forward),
            patch(__name__ + ".partners", backward),
        ):
            path = (
                santa_optima.plan(inputs, targets, limit, 2)
                if name == "enumeration"
                else two_helpers(inputs, targets, limit)
            )
        if path is not None:
            raise ValueError("Unexpected benchmark decision")
        counts[name] = {
            "forward_operand_pairs": forward_pairs,
            "inverse_equation_queries": inverse_queries,
        }
    return counts


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--inputs", type=int, nargs="+")
    p.add_argument("--targets", type=int, nargs="*")
    p.add_argument("--limit", type=int)
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args()
    if args.self_test:
        print(
            json.dumps(
                {**exhaustive_checks(), "work_comparison": compare_enumeration()}
            )
        )
        return
    if args.inputs is None or args.targets is None or args.limit is None:
        p.error("Supply --inputs, --targets and --limit, or use --self-test")
    path = two_helpers(args.inputs, args.targets, args.limit)
    if path is not None:
        verify(args.inputs, args.targets, args.limit, path)
    print(json.dumps({"plan": path}))


if __name__ == "__main__":
    main()
