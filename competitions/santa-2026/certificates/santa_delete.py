"""Audit a legal Santa portfolio under one deletion and at most one operand repair."""

import argparse
import csv
import hashlib
import json
from collections import Counter
from pathlib import Path


def evaluate(operator, left, right, limit):
    if left is None or right is None:
        return None
    if operator == "+":
        result = left + right
    elif operator == "-":
        result = left - right
    elif operator == "*":
        result = left * right
    elif operator == "/" and left % right == 0:
        result = left // right
    else:
        return None
    return result if 0 < result <= limit else None


def replay(program, starts, targets, limit):
    states = [starts + [None] * (48 - len(starts))]
    credit = Counter(starts)
    for operator, left, right, destination in program:
        if any(
            type(index) is not int or not 0 <= index < 48
            for index in (left, right, destination)
        ):
            raise ValueError("input instruction has an invalid register")
        registers = states[-1].copy()
        result = evaluate(operator, registers[left], registers[right], limit)
        if result is None:
            raise ValueError("input program contains an illegal operation")
        registers[destination] = result
        credit[result] += 1
        states.append(registers)
    if not all(credit[target] for target in targets):
        raise ValueError("input program misses a target")
    return states, credit


def shorten(program, starts, targets, limit, stats):
    while True:
        states, credit = replay(program, starts, targets, limit)

        def update_credit(difference, old, new):
            if old != new:
                if old in targets:
                    difference[old] = difference.get(old, 0) - 1
                if new in targets:
                    difference[new] = difference.get(new, 0) + 1

        def try_suffix(start, changed, difference, can_repair):
            # A changed entry stores the new value, including undefined.
            # Once the map is empty all later operations reproduce the old trace.
            for position in range(start, len(program)):
                if not changed:
                    break
                operator, left, right, destination = program[position]
                if left not in changed and right not in changed:
                    changed.pop(destination, None)
                    continue
                previous = states[position]
                left_value = changed.get(left, previous[left])
                right_value = changed.get(right, previous[right])
                expected = states[position + 1][destination]
                if can_repair:
                    for side, source in enumerate((left, right)):
                        if source not in changed:
                            continue
                        tested = set()
                        for register, original in enumerate(previous):
                            candidate = changed.get(register, original)
                            if (
                                register == source
                                or candidate is None
                                or candidate in tested
                            ):
                                continue
                            tested.add(candidate)
                            operands = (
                                (candidate, right_value)
                                if side == 0
                                else (left_value, candidate)
                            )
                            result = evaluate(operator, *operands, limit)
                            if result is None:
                                continue
                            branch = changed.copy()
                            if result == expected:
                                branch.pop(destination, None)
                            else:
                                branch[destination] = result
                            branch_credit = difference.copy()
                            update_credit(branch_credit, expected, result)
                            stats["alternative_paths"] += 1
                            if (
                                try_suffix(position + 1, branch, branch_credit, False)
                                is not None
                            ):
                                instruction = program[position].copy()
                                instruction[side + 1] = register
                                return position, instruction
                result = evaluate(operator, left_value, right_value, limit)
                if result is None:
                    return None
                update_credit(difference, expected, result)
                if result == expected:
                    changed.pop(destination, None)
                else:
                    changed[destination] = result
            if all(
                credit[target] + amount > 0 for target, amount in difference.items()
            ):
                return True
            return None

        for position, (_, _, _, destination) in enumerate(program):
            before = states[position][destination]
            after = states[position + 1][destination]
            changed = {} if before == after else {destination: before}
            difference = {}
            update_credit(difference, after, None)
            stats["deletions"] += 1
            replacement = try_suffix(position + 1, changed, difference, True)
            if replacement is None:
                continue
            if replacement is not True:
                index, instruction = replacement
                program[index] = instruction
            program = program[:position] + program[position + 1 :]
            break
        else:
            return program


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("puzzles", type=Path)
    parser.add_argument("portfolio", type=Path)
    parser.add_argument("output", type=Path, help="new CSV for the resulting programs")
    parser.add_argument("--minimum-length", type=int, default=9)
    args = parser.parse_args()
    if args.minimum_length < 0:
        parser.error("minimum length must be nonnegative")
    for source in (args.puzzles, args.portfolio):
        if not source.is_file():
            parser.error(f"input is not a file: {source}")
        if args.output.resolve() == source.resolve():
            parser.error("output must differ from both inputs")
    if args.puzzles.samefile(args.portfolio):
        parser.error("the two inputs must be distinct")
    if args.output.exists():
        parser.error("output already exists")

    programs = {}
    with args.portfolio.open(encoding="utf-8", newline="") as source:
        for row in csv.DictReader(source):
            if row["id"] in programs:
                raise ValueError("duplicate portfolio ID")
            programs[row["id"]] = json.loads(row["program"])
    stats = Counter()
    rows = []
    with args.puzzles.open(encoding="utf-8", newline="") as source:
        for row in csv.DictReader(source):
            program = programs.pop(row["id"])
            starts = json.loads(row["starting_values"])
            targets = set(json.loads(row["targets"]))
            limit = int(row["value_limit"])
            if len(program) < args.minimum_length:
                replay(program, starts, targets, limit)
            else:
                stats["rows"] += 1
                program = shorten(program, starts, targets, limit, stats)
            stats["score"] += len(program)
            rows.append((row["id"], json.dumps(program, separators=(",", ":"))))
    if programs:
        raise ValueError("portfolio contains IDs absent from the puzzle file")
    with args.output.open("x", encoding="utf-8", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(("id", "program"))
        writer.writerows(rows)
    print(dict(stats), hashlib.sha256(args.output.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
