"""Find exact live-register costs on selected writes of a once-only arithmetic DAG.

Optional flow backend: ortools==9.15.6755. Vertex numbers 0..s-1 denote input
values; writes s..s+n-1 are supplied in one topological order.
"""

import argparse
import hashlib
import itertools
import json
import random
from pathlib import Path

import numpy as np
from ortools.graph.python.max_flow import SimpleMaxFlow

from first_write_width import first_write_order, read


class WriteDAG:
    def __init__(self, starts, parents, audit=False, precedence=None):
        self.starts = starts
        self.audit = audit
        self.audited_flows = 0
        self.parents = [tuple(sorted(set(row))) for row in parents]
        if precedence is None:
            precedence = [() for _ in parents]
        self.predecessors = [
            sorted(set(reads) | set(earlier))
            for reads, earlier in zip(self.parents, precedence, strict=True)
        ]
        self.count = starts + len(parents)
        self.writes = tuple(range(starts, self.count))
        self.children = [[] for _ in range(self.count)]
        self.successors = [[] for _ in range(self.count)]
        self.source = 2 * self.count
        self.sink = self.source + 1
        self.infinity = self.count + 1
        edges = [(self.source, self.sink, 0)]
        edges.extend((self.source, u, self.infinity) for u in range(starts))
        for v, inputs, earlier in zip(
            self.writes, self.parents, self.predecessors, strict=True
        ):
            if any(not 0 <= u < v for u in earlier):
                raise ValueError("Expected topologically numbered dependencies")
            for u in earlier:
                self.successors[u].append(v)
                edges.append((v, u, self.infinity))
            for u in inputs:
                self.children[u].append(v)
                edges.append((self.count + u, v, self.infinity))
        edges.extend(
            (u, self.count + u, 1) for u in range(self.count) if self.children[u]
        )
        self.edges = tuple(map(list, zip(*edges)))

    def check_flow(self, flow, src_pins, sink_pins, reachable):
        """Check both sides of the integer max-flow/min-cut certificate on the submitted network."""
        x, y, c = self.edges
        tails = np.array(x + [self.source] * len(src_pins) + sink_pins)
        heads = np.array(y + src_pins + [self.sink] * len(sink_pins))
        capacity = np.array(
            c + [self.infinity] * (len(src_pins) + len(sink_pins)), dtype=np.int64
        )
        if len(tails) * self.infinity > np.iinfo(np.int64).max:
            raise OverflowError(
                "The sum of all capacities may exceed the certificate arithmetic"
            )
        sent = flow.flows(np.arange(len(tails), dtype=np.int32))
        if np.any(sent < 0) or np.any(sent > capacity):
            raise ValueError("Violation of an integral flow capacity")
        balance = np.zeros(self.sink + 1, dtype=np.int64)
        np.add.at(balance, heads, sent)
        np.add.at(balance, tails, -sent)
        value = flow.optimal_flow()
        if (
            np.any(balance[: self.source])
            or balance[self.source] != -value
            or balance[self.sink] != value
        ):
            raise ValueError("Flow conservation or terminal value failed")
        side = np.zeros(self.sink + 1, dtype=bool)
        side[reachable] = True
        if (
            not side[self.source]
            or side[self.sink]
            or capacity[side[tails] & ~side[heads]].sum() != value
        ):
            raise ValueError("Flow value and separating cut capacity disagree")
        self.audited_flows += 1

    def loads(self, order):
        if len(order) != len(self.writes) or set(order) != set(self.writes):
            raise ValueError("Expected every write once")
        birth = dict.fromkeys(range(self.starts), 0)
        death = {}
        for j, v in enumerate(order, 1):
            if any(u not in birth for u in self.predecessors[v - self.starts]):
                raise ValueError("Precedence violation")
            for u in self.parents[v - self.starts]:
                death[u] = j
            birth[v] = j
        events = [0] * (len(order) + 2)
        for u, last in death.items():
            if birth[u] + 1 < last:
                events[birth[u] + 1] += 1
                events[last] -= 1
        heights = (1 + x for x in itertools.accumulate(events[1:-1]))
        return dict(zip(order, heights, strict=True))

    def cut(self, before, pivot, after):
        """Return the exact minimum cost and its inclusion-smallest ideal."""
        src_pins = [*before, pivot]
        sink_pins = [*after, *self.successors[pivot]]
        flow = SimpleMaxFlow()
        flow.add_arcs_with_capacity(*self.edges)
        for u in src_pins:
            flow.add_arc_with_capacity(self.source, u, self.infinity)
        for u in sink_pins:
            flow.add_arc_with_capacity(u, self.sink, self.infinity)
        if flow.solve(self.source, self.sink) != flow.OPTIMAL:
            raise RuntimeError("The finite cut calculation failed")
        value = flow.optimal_flow()
        reachable = flow.get_source_side_min_cut()
        if self.audit:
            self.check_flow(flow, src_pins, sink_pins, reachable)
        if value >= self.infinity:
            return None
        ideal = {u for u in reachable if u < self.count}
        return 1 + value - bool(self.children[pivot]), ideal

    def chain(self, pivots):
        """Construct one schedule attaining every protected-write minimum."""
        if len(pivots) != len(set(pivots)) or not set(pivots) <= set(self.writes):
            raise ValueError("Pivots must be distinct write numbers")
        previous = set(range(self.starts))
        order = []
        minimum = {}
        for i, v in enumerate(pivots):
            cut = self.cut(pivots[:i], v, pivots[i + 1 :])
            if cut is None:
                raise ValueError("Infeasible pivot order")
            minimum[v], current = cut
            if not previous <= current or v in previous:
                raise ValueError("Cut nesting failed")
            order.extend(sorted(current - previous - {v}))
            order.append(v)
            previous = current
        order.extend(sorted(set(self.writes) - previous))
        loads = self.loads(order)
        if any(loads[v] != val for v, val in minimum.items()):
            raise ValueError("The scheduled writes differ from their cut minima")
        return minimum, order

    def optimize(self, pivots):
        """Minimize the maximum load over the distinguished writes in any order."""
        if len(pivots) != len(set(pivots)) or not set(pivots) <= set(self.writes):
            raise ValueError("Pivots must be distinct write numbers")
        full = (1 << len(pivots)) - 1
        best, last = {0: 0}, {}
        calls = 0
        for mask in range(full):
            if mask not in best:
                continue
            before = [v for i, v in enumerate(pivots) if mask & (1 << i)]
            pending = set(pivots) - set(before)
            for j, v in enumerate(pivots):
                if v not in pending:
                    continue
                following = mask | (1 << j)
                if best.get(following, self.infinity) <= best[mask]:
                    continue
                cut = self.cut(before, v, pending - {v})
                calls += 1
                if cut is None:
                    continue
                price = max(best[mask], cut[0])
                if price < best.get(following, self.infinity):
                    best[following], last[following] = price, j
        mask = full
        ordering = []
        while mask:
            j = last[mask]
            ordering.append(pivots[j])
            mask ^= 1 << j
        minimum, order = self.chain(ordering[::-1])
        optimum = max(minimum.values(), default=0)
        if optimum != best[full]:
            raise ValueError("Realizing order differs from the dynamic program")
        return optimum, order, calls

    def admits(self, pivots, capacity):
        """Decide a protected ceiling by traversing only reachable subset states."""
        if len(pivots) != len(set(pivots)) or not set(pivots) <= set(self.writes):
            raise ValueError("Pivots must be distinct write numbers")
        index = {v: j for j, v in enumerate(pivots)}
        predecessor_pivots = {}
        for v, parents in zip(self.writes, self.predecessors, strict=True):
            mask = 0
            for u in parents:
                mask |= predecessor_pivots.get(u, 0)
                if u in index:
                    mask |= 1 << index[u]
            predecessor_pivots[v] = mask
        full = (1 << len(pivots)) - 1
        dead = set()
        calls = 0

        def visit(mask, order):
            nonlocal calls
            if mask == full:
                return order.copy()
            before = set(order)
            pending = set(pivots) - before
            for j, v in enumerate(pivots):
                if v not in pending or predecessor_pivots[v] & ~mask:
                    continue
                following = mask | (1 << j)
                if following in dead:
                    continue
                calls += 1
                cut = self.cut(before, v, pending - {v})
                if cut is not None and cut[0] <= capacity:
                    found = visit(following, [*order, v])
                    if found is not None:
                        return found
            dead.add(mask)
            return None

        found = visit(0, [])
        if found is not None:
            minima, _ = self.chain(found)
            if max(minima.values(), default=0) > capacity:
                raise ValueError("Reconstructed pivot order violates the ceiling")
        return found, len(dead), calls


def tiny_checks():
    rng = random.Random(20261204)
    ordered = unordered = 0
    fork = WriteDAG(2, [(0, 1), (0, 1)])
    if max(fork.cut([], v, [])[0] for v in fork.writes) != 1:
        raise ValueError("Each separate write can be last")
    if fork.optimize(fork.writes)[0] != 3:
        raise ValueError("The first of two writes must preserve both starting inputs")
    path = WriteDAG(1, [(0,), (1,)])
    if path.cut([2], 1, []) is not None:
        raise ValueError("A descendant cannot precede its ancestor")
    for n in range(1, 8):
        for _ in range(4):
            dag = WriteDAG(
                2, [(rng.randrange(v), rng.randrange(v)) for v in range(2, n + 2)]
            )
            protected = rng.sample(dag.writes, min(n, 4))
            opt = {}
            for sequence in itertools.permutations(dag.writes):
                position = {v: i for i, v in enumerate(sequence)}
                if any(
                    position.get(u, -1) >= position[v]
                    for v in sequence
                    for u in dag.parents[v - 2]
                ):
                    continue
                loads = dag.loads(sequence)
                key = tuple(v for v in sequence if v in protected)
                vector = [loads[v] for v in key]
                if key not in opt:
                    opt[key] = vector
                else:
                    opt[key] = list(map(min, opt[key], vector))
            for key, vector in opt.items():
                minimum, _ = dag.chain(key)
                if list(minimum.values()) != vector:
                    raise ValueError("Brute-force conditional costs disagree")
                ordered += 1
            score, _, _ = dag.optimize(protected)
            if score != min(map(max, opt.values())):
                raise ValueError("Brute-force unordered optimum disagrees")
            if (
                dag.admits(protected, score)[0] is None
                or dag.admits(protected, score - 1)[0] is not None
            ):
                raise ValueError(
                    "Threshold search disagrees with the exhaustive optimum"
                )
            unordered += 1
    return ordered, unordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("puzzles", type=Path)
    parser.add_argument("portfolio", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--id", default="scored_0470")
    parser.add_argument("--capacity", type=int, default=48)
    parser.add_argument(
        "--audit-flows",
        action="store_true",
        help="Check integer arc capacities, conservation, terminal value and matching cut on every flow",
    )
    parser.add_argument(
        "--obstruction",
        type=int,
        nargs="+",
        help="One-based write positions for an unrestricted-order capacity decision",
    )
    args = parser.parse_args()
    puzzle = read(args.puzzles)[args.id]
    starts = json.loads(puzzle["starting_values"])
    old = json.loads(read(args.portfolio)[args.id]["program"])
    rows = first_write_order(
        old, starts, set(json.loads(puzzle["targets"])), int(puzzle["value_limit"])
    )
    vertices = {v: j for j, v in enumerate(starts + [r[0] for r in rows])}
    dag = WriteDAG(
        len(starts),
        [(vertices[a], vertices[b]) for _, _, a, b in rows],
        audit=args.audit_flows,
    )
    fixed_loads = dag.loads(dag.writes)
    pivots = [v for v in dag.writes if fixed_loads[v] > args.capacity]
    if len(pivots) > 18:
        raise ValueError("The selected subset requires more than 2^18 DP states")
    local = [dag.cut([], v, [])[0] for v in dag.writes]
    fixed, ordered = dag.chain(pivots)
    optimum, unordered, calls = dag.optimize(pivots)
    result = dict(
        id=args.id,
        puzzles_sha256=hashlib.sha256(args.puzzles.read_bytes()).hexdigest(),
        portfolio_sha256=hashlib.sha256(args.portfolio.read_bytes()).hexdigest(),
        source_length=len(old),
        first_write_length=len(rows),
        initial_width=len(starts),
        full_original_width=max([len(starts), *fixed_loads.values()]),
        selected_original_positions=[v - len(starts) + 1 for v in pivots],
        maximum_individual_minimum=max(local, default=0),
        ordered_pivot_minima=list(fixed.values()),
        ordered_realizing_full_width=max([len(starts), *dag.loads(ordered).values()]),
        unordered_pivot_optimum=optimum,
        subset_cut_calls=calls,
        unordered_realizing_full_width=max(
            [len(starts), *dag.loads(unordered).values()]
        ),
        unordered_realizing_positions=[v - len(starts) + 1 for v in unordered],
        exhaustive_tiny_checks=tiny_checks(),
    )
    if args.obstruction:
        marks = [len(starts) + p - 1 for p in args.obstruction]
        answer, dead, calls_at_cap = dag.admits(marks, args.capacity)
        result["ceiling_decision"] = dict(
            original_positions=args.obstruction,
            capacity=args.capacity,
            feasible=answer is not None,
            exhausted_subsets=dead,
            cut_calls=calls_at_cap,
            realizing_pivot_positions=None
            if answer is None
            else [v - len(starts) + 1 for v in answer],
        )
    result["independently_checked_integral_flows"] = dag.audited_flows
    with args.output.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(
        result["id"],
        result["maximum_individual_minimum"],
        result["ordered_pivot_minima"],
        optimum,
        calls,
        result["unordered_realizing_full_width"],
    )


if __name__ == "__main__":
    main()
