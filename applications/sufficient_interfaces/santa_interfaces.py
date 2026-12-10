"""Exact Santa semantics, an availability simulation, and source potentials.

This is an independent small-instance reference, not the organizer metric.
Its default interface has 48 registers and the documented instruction/byte
limits. Search examples also use smaller capacities to test overwrite cases.
No scored organizer puzzle or official competition score is produced here.
"""
from dataclasses import dataclass
from functools import lru_cache
from collections import deque
from itertools import combinations, product
import hashlib
import json


@dataclass(frozen=True)
class Puzzle:
    starting_values: tuple
    targets: frozenset
    value_limit: int
    registers: int = 48

    def __post_init__(self):
        if type(self.registers) is not int or self.registers < 1:
            raise ValueError("Positive register capacity required")
        if type(self.value_limit) is not int or self.value_limit < 1:
            raise ValueError("Positive integer value limit required")
        if not self.starting_values or len(self.starting_values) > self.registers:
            raise ValueError("Bad initial register list")
        if any(type(v) is not int or not 1 <= v <= self.value_limit
               for v in (*self.starting_values, *self.targets)):
            raise ValueError("Initial values and targets must be in range")

    def binding(self):
        data = [list(self.starting_values), sorted(self.targets),
                self.value_limit, self.registers]
        return hashlib.sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest()


@dataclass(frozen=True)
class Concrete:
    values: tuple
    seen: frozenset


@dataclass(frozen=True)
class Availability:
    values: frozenset
    seen: frozenset


@dataclass(frozen=True)
class Move:
    op: str
    a: int
    b: int
    result: int
    evicted: object = None


def arithmetic(op, a, b, limit):
    if op == "+":
        z = a + b
    elif op == "-":
        if a <= b:
            return None
        z = a - b
    elif op == "*":
        z = a * b
    elif op == "/":
        if a % b:
            return None
        z = a // b
    else:
        return None
    return z if 1 <= z <= limit else None


def initial(puzzle):
    values = tuple(puzzle.starting_values) + (None,) * (
        puzzle.registers - len(puzzle.starting_values))
    return Concrete(values, puzzle.targets.intersection(puzzle.starting_values))


def step(puzzle, state, instruction):
    if not isinstance(instruction, (list, tuple)) or len(instruction) != 4:
        raise ValueError("An instruction has exactly four entries")
    op, i, j, destination = instruction
    if op not in ("+", "-", "*", "/"):
        raise ValueError("Unknown operator")
    if any(type(k) is not int or not 0 <= k < puzzle.registers
           for k in (i, j, destination)):
        raise ValueError("Bad register index")
    # Both sources are read before any destination is overwritten.
    a, b = state.values[i], state.values[j]
    if a is None or b is None:
        raise ValueError("Read from an undefined register")
    z = arithmetic(op, a, b, puzzle.value_limit)
    if z is None:
        raise ValueError("Illegal arithmetic result")
    values = list(state.values)
    values[destination] = z
    return Concrete(tuple(values), state.seen | (puzzle.targets & {z}))


def replay(puzzle, program, *, enforce_submission_limits=True):
    encoded = json.dumps(program, separators=(",", ":")).encode("utf-8")
    if enforce_submission_limits and (len(program) > 4096 or len(encoded) > 131072):
        raise ValueError("Instruction or serialized-byte limit exceeded")
    state = initial(puzzle)
    for instruction in program:
        state = step(puzzle, state, instruction)
    if not puzzle.targets <= state.seen:
        raise ValueError("Unseen target at end of program")
    return {"instructions": len(program), "utf8_bytes": len(encoded),
            "final_state": state, "source_sha256": puzzle.binding()}


def abstract_initial(puzzle):
    concrete = initial(puzzle)
    return Availability(frozenset(puzzle.starting_values), concrete.seen)


@lru_cache(maxsize=None)
def value_operations(values, limit):
    """One literal representative of every source/result operation."""
    out = []
    for a in sorted(values):
        for b in sorted(values):
            for op in ("+", "-", "*", "/"):
                if op in ("+", "*") and a > b:
                    continue
                z = arithmetic(op, a, b, limit)
                if z is not None:
                    out.append((op, a, b, z))
    return tuple(out)


def abstract_moves(puzzle, state, include_self=False):
    emitted = set()
    for op, a, b, z in value_operations(state.values, puzzle.value_limit):
        union = state.values | {z}
        if len(union) <= puzzle.registers:
            choices = [(union, None)]
        else:
            choices = [(union - {v}, v) for v in sorted(state.values)]
        for values, evicted in choices:
            nxt = Availability(frozenset(values), state.seen | (puzzle.targets & {z}))
            if not include_self and nxt == state:
                continue
            if nxt in emitted:
                continue
            emitted.add(nxt)
            yield Move(op, a, b, z, evicted), nxt


def lift_plan(puzzle, moves):
    """Lift an abstract path while maintaining retained-value inclusion.

    Extra actual values are allowed. At every step a register outside one
    representative of each protected retained value is available.
    """
    abstract = abstract_initial(puzzle)
    concrete = initial(puzzle)
    program = []
    for move in moves:
        a, b, z = move.a, move.b, move.result
        if a not in abstract.values or b not in abstract.values:
            raise ValueError("Abstract operands unavailable")
        if arithmetic(move.op, a, b, puzzle.value_limit) != z:
            raise ValueError("Unbound arithmetic move")
        union = abstract.values | {z}
        if len(union) <= puzzle.registers:
            if move.evicted is not None:
                raise ValueError("Eviction is unnecessary in the maximal-retention grammar")
            retained = union
        else:
            if move.evicted not in abstract.values:
                raise ValueError("Bad eviction")
            retained = union - {move.evicted}
        protected = {next(i for i, v in enumerate(concrete.values) if v == a)
                     for a in retained - {z}}
        destination = next(i for i in range(puzzle.registers) if i not in protected)
        i = next(i for i, v in enumerate(concrete.values) if v == a)
        j = next(i for i, v in enumerate(concrete.values) if v == b)
        instruction = [move.op, i, j, destination]
        concrete = step(puzzle, concrete, instruction)
        abstract = Availability(frozenset(retained),
                                abstract.seen | (puzzle.targets & {z}))
        assert abstract.values <= set(concrete.values)
        assert abstract.seen == concrete.seen
        program.append(instruction)
    return program


def abstract_bfs(puzzle):
    root = abstract_initial(puzzle)
    queue = deque([root])
    previous = {root: None}
    while queue:
        state = queue.popleft()
        if puzzle.targets <= state.seen:
            moves = []
            cursor = state
            while previous[cursor] is not None:
                cursor, move = previous[cursor]
                moves.append(move)
            return list(reversed(moves)), len(previous)
        for move, nxt in abstract_moves(puzzle, state):
            if nxt not in previous:
                previous[nxt] = (state, move)
                queue.append(nxt)
    return None, len(previous)


def concrete_bfs(puzzle):
    """Independent full register-state search, only for tiny capacities."""
    root = initial(puzzle)
    queue = deque([root])
    previous = {root: None}
    while queue:
        state = queue.popleft()
        if puzzle.targets <= state.seen:
            program = []
            cursor = state
            while previous[cursor] is not None:
                cursor, instruction = previous[cursor]
                program.append(instruction)
            return list(reversed(program)), len(previous)
        defined = [i for i, v in enumerate(state.values) if v is not None]
        for i, j, destination, op in product(
                defined, defined, range(puzzle.registers), ("+", "-", "*", "/")):
            instruction = [op, i, j, destination]
            try:
                nxt = step(puzzle, state, instruction)
            except ValueError:
                continue
            if nxt not in previous:
                previous[nxt] = (state, instruction)
                queue.append(nxt)
    return None, len(previous)


@lru_cache(maxsize=None)
def closure_depths(values, limit):
    """Parallel arithmetic depths; all intermediate values respect the limit.

    This finite exact construction is intended for small value ranges. It is
    not claimed efficient when the actual limit is as large as 10**18.
    """
    present = set(values)
    depth = {v: 0 for v in values}
    k = 0
    while True:
        generated = {z for _, _, _, z in value_operations(frozenset(present), limit)}
        added = generated - present
        if not added:
            break
        k += 1
        for v in added:
            depth[v] = k
        present.update(added)
    return depth


def release_potential(puzzle, state):
    missing = puzzle.targets - state.seen
    if not missing:
        return 0
    depths = closure_depths(state.values, puzzle.value_limit)
    if not missing <= depths.keys():
        return None
    releases = sorted(depths[t] for t in missing)
    m = len(releases)
    assert releases[0] >= 1, "Coverage and availability are inconsistent"
    return max(d + m - i - 1 for i, d in enumerate(releases))


def certify_shortest(puzzle, moves):
    program = lift_plan(puzzle, moves)
    checked = replay(puzzle, program)
    lower = release_potential(puzzle, abstract_initial(puzzle))
    return {"status": "OPTIMAL" if lower == len(program) else "FEASIBLE",
            "source_sha256": checked["source_sha256"],
            "program": program, "instructions": len(program),
            "initial_unseen_bound": len(puzzle.targets - initial(puzzle).seen),
            "release_lower_bound": lower,
            "utf8_bytes": checked["utf8_bytes"]}


def subset_distance(puzzle, state, wanted):
    """Exact projected distance. Record only the credits in 'wanted'."""
    wanted = frozenset(wanted) - state.seen
    if not wanted:
        return 0, 1
    contracted = Puzzle(puzzle.starting_values, wanted, puzzle.value_limit, puzzle.registers)
    root = Availability(state.values, frozenset())
    queue = deque([(root, 0)])
    reached = {root}
    while queue:
        current, d = queue.popleft()
        for _, nxt in abstract_moves(contracted, current):
            if nxt in reached:
                continue
            reached.add(nxt)
            if wanted <= nxt.seen:
                return d + 1, len(reached)
            queue.append((nxt, d + 1))
    return float("inf"), len(reached)


def release_hierarchy(puzzle, state, k):
    """A receiver hierarchy: exact hit costs on subsets, shared order on all.

    Do not identify separately acquired hitting costs with a jointly attainable
    assignment. The returned value is a certified lower bound; the order is
    a minimizer of a relaxation. A physical witness must still be supplied.
    """
    if k < 1:
        raise ValueError("Need positive subset order")
    targets = sorted(puzzle.targets - state.seen)
    m = len(targets)
    costs = [0] * (1 << m)
    prev = [None] * (1 << m)
    releases = [0] * (1 << m)
    probes = []
    for size in range(1, min(m, k) + 1):
        for ids in combinations(range(m), size):
            wanted = tuple(targets[i] for i in ids)
            d, states = subset_distance(puzzle, state, wanted)
            releases[sum(1 << i for i in ids)] = d
            probes.append({"targets": list(wanted), "distance": d, "states": states})
    for mask in range(1, 1 << m):
        predecessors = [mask ^ 1 << i for i in range(m) if (mask >> i & 1)]
        releases[mask] = max(releases[mask], max(releases[x] for x in predecessors))
        p = min(predecessors, key=lambda x: costs[x])
        costs[mask] = max(releases[mask], 1 + costs[p])
        prev[mask] = p
    order, mask = [], (1 << m) - 1
    while mask:
        p = prev[mask]
        order.append(targets[(p ^ mask).bit_length() - 1])
        mask = p
    return {"order": k, "lower": costs[-1], "relaxed_order": list(reversed(order)),
            "receiver_probes": probes}


def tight_frontier(puzzle, k):
    """Recover a tight physical witness, or certify at least one unit of slack.

    Full directed successors are evaluated at every visited nonterminal state.
    For an exclusion the reached set is closed under zero-slack successors.
    """
    probes = {}
    def price(state):
        if state not in probes:
            probes[state] = release_hierarchy(puzzle, state, k)
        return probes[state]["lower"]
    root = abstract_initial(puzzle)
    bound = price(root)
    if bound == float("inf"):
        return {"status": "INFEASIBLE_SUBSET"}
    previous = {root: None}
    queue = deque([root])
    transitions = tight = 0
    program = None
    while queue:
        state = queue.popleft()
        if puzzle.targets <= state.seen:
            moves = []
            cursor = state
            while previous[cursor] is not None:
                cursor, move = previous[cursor]
                moves.append(move)
            program = lift_plan(puzzle, list(reversed(moves)))
            assert replay(puzzle, program)["instructions"] == bound
            break
        for move, nxt in abstract_moves(puzzle, state):
            transitions += 1
            slack = 1 + price(nxt) - price(state)
            assert slack >= 0
            if slack == 0:
                tight += 1
                if nxt not in previous:
                    previous[nxt] = (state, move)
                    queue.append(nxt)
    return {"status": "TIGHT_WITNESS" if program is not None else "NO_TIGHT_PATH",
            "initial_bound": bound, "certified_lower": bound + int(program is None),
            "visited_states": len(previous), "priced_states": len(probes),
            "projected_state_admissions": sum(
                p["states"] for entry in probes.values() for p in entry["receiver_probes"]),
            "directed_transitions": transitions, "tight_transitions": tight,
            "program": program}
