"""Measure exact retained runtimes against sparse arithmetic and full-state tables.

Certificate acquisition, runtime construction, exhaustive table audits, retained
memory, full-state inputs, and attained-code inputs are reported separately. This
benchmark does not run the Lean model gate: its measured lifecycle is explicitly
conditional on a checked certificate, and kernel opening must be added separately.
It never changes historical benchmark evidence.
"""
import argparse
from datetime import datetime, timezone
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import ceil, prod
from pathlib import Path
import platform
import random
import re
from statistics import median
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.observation_compiler import Refused, Unresolved, compile_source
from src.observation_runtime import ReducedArithmetic, SmithArithmetic, TabulatedArithmetic
from tools.compile_observation import save_json
from verify_observation_runtime import AmbientOracle, aggregate_source, full_rank_source, source_fixture


def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def digest(value):
    return sha256(encoded(value)).hexdigest()


def timed(fn):
    start = perf_counter_ns()
    result = fn()
    return (perf_counter_ns() - start) / 1_000_000, result


def samples(fn, expected, repetitions):
    times = []
    for _ in range(repetitions):
        elapsed, actual = timed(fn)
        if actual != expected:
            raise AssertionError("A repeated benchmark changed an exact result")
        times.append(elapsed)
    return {"samples_ms": [round(t, 6) for t in times], "median_ms": round(median(times), 6)}


def retained_bytes(value):
    """CPython getsizeof estimate, counting shared retained objects once."""
    seen = set()
    def visit(x):
        if id(x) in seen:
            return 0
        seen.add(id(x))
        size = sys.getsizeof(x)
        if isinstance(x, dict):
            size += sum(visit(k) + visit(v) for k, v in x.items())
        elif isinstance(x, (tuple, list, set, frozenset)):
            size += sum(visit(y) for y in x)
        elif hasattr(x, "__dict__"):
            size += visit(vars(x))
        return size
    return visit(value)


def strict_residue(value, prime, modulus):
    if type(value) is int:
        return value % modulus
    if not isinstance(value, str) or not re.fullmatch(r"-?[1-9][0-9]*/[1-9][0-9]*", value):
        raise Refused("Expected a canonical prime-integral coefficient")
    a, b = map(int, value.split("/"))
    f = Fraction(a, b)
    if b == 1 or f.numerator != a or f.denominator != b or b % prime == 0:
        raise Refused("Expected a canonical prime-integral coefficient")
    return a * pow(b, -1, modulus) % modulus


class SparseSourceArithmetic:
    """Optimized original-source baseline; preconverted sparse column products."""
    def __init__(self, source):
        self.prime, self.precision = source["prime"], source["precision"]
        self.modulus = self.prime ** self.precision
        self.dimension, self.outputs = source["dimension"], source["outputs"]
        def columns(matrix, width):
            return tuple(tuple((i, r) for i, row in enumerate(matrix)
                               if (r := strict_residue(row[j], self.prime, self.modulus)))
                         for j in range(width))
        self.actions = tuple(columns(a, self.dimension) for a in source["actions"])
        self.output = columns(source["output"], self.outputs)

    def state(self, state):
        if not isinstance(state, list) or len(state) != self.dimension:
            raise Refused("State has the wrong number of coordinates")
        return tuple(strict_residue(x, self.prime, self.modulus) for x in state)

    def word(self, word):
        if not isinstance(word, list) or any(type(a) is not int or not 0 <= a < len(self.actions)
                                             for a in word):
            raise Refused("Word contains an action outside the declared alphabet")

    def multiply(self, row, columns):
        return tuple(sum(row[i] * v for i, v in column) % self.modulus for column in columns)

    def execute(self, state, word):
        self.word(word)
        row = self.state(state)
        for a in word:
            row = self.multiply(row, self.actions[a])
        return list(self.multiply(row, self.output))


class FullStateTable(SparseSourceArithmetic):
    """The same table optimization on the original, unreduced finite carrier."""
    def __init__(self, source, max_states, max_entries):
        super().__init__(source)
        self.states = self.modulus ** self.dimension
        self.entries = self.states * (self.dimension + len(self.actions) + self.outputs)
        if self.states > max_states or self.entries > max_entries:
            raise Unresolved("Original finite carrier exceeds the same table caps")
        self.codes = tuple(self.decode(i) for i in range(self.states))
        self.transitions = tuple(tuple(self.encode(self.multiply(x, a)) for a in self.actions)
                                 for x in self.codes)
        self.results = tuple(self.multiply(x, self.output) for x in self.codes)

    def encode(self, state):
        index, stride = 0, 1
        for value in state:
            index += value * stride
            stride *= self.modulus
        return index

    def decode(self, index):
        values = []
        for _ in range(self.dimension):
            index, digit = divmod(index, self.modulus)
            values.append(digit)
        return tuple(values)

    def execute(self, state, word):
        self.word(word)
        index = self.encode(self.state(state))
        for a in word:
            index = self.transitions[index][a]
        return list(self.results[index])

    def audit(self):
        edges = 0
        for index, row in enumerate(self.codes):
            if self.encode(row) != index or self.results[index] != self.multiply(row, self.output):
                raise AssertionError("Full-state table code/output check failed")
            for a, action in enumerate(self.actions):
                if self.codes[self.transitions[index][a]] != self.multiply(row, action):
                    raise AssertionError("Full-state table transition check failed")
                edges += 1
        return {"states": self.states, "edges": edges}


def query_batch(source, count, max_length, seed):
    rng = random.Random(seed)
    modulus = source["prime"] ** source["precision"]
    batch = []
    for i in range(count):
        state = [rng.randrange(-modulus, modulus * 2) for _ in range(source["dimension"])]
        if i % 17 == 0 and source["prime"] != 3:
            state = ["1/3"] * source["dimension"]
        length = 0 if i == 0 else 1 if i == 1 else rng.randrange(max_length // 2, max_length + 1)
        word = [rng.randrange(len(source["actions"])) for _ in range(length)]
        batch.append((state, word))
    return batch


def audit_quotient_table(source, cert, model):
    oracle = AmbientOracle(source, cert)
    states, edges = 0, 0
    for code in product(*(range(n) for n in oracle.sizes)):
        q = list(code)
        state = model.state_from_code(q)
        for word in [[]] + [[a] for a in range(len(source["actions"]))]:
            if model.execute_code(q, word) != oracle.execute(state, word):
                raise AssertionError("Quotient table disagrees with original-source arithmetic")
            edges += bool(word)
        states += 1
    return {"states": states, "edges": edges}


def break_even(extra_setup_ms, faster_batch_ms, baseline_batch_ms, query_count):
    saving = (baseline_batch_ms - faster_batch_ms) / query_count
    if saving <= 0:
        return None
    return max(0, ceil(extra_setup_ms / saving))


def run_case(name, source, args):
    raw = encoded(source)
    acquisition_ms, cert = timed(lambda: compile_source(json.loads(raw)))
    certificate_bytes = encoded(cert)
    source_ms, direct = timed(lambda: SparseSourceArithmetic(json.loads(raw)))
    builds, models, memory = {}, {}, {}
    for label, factory in (("original_reduced", ReducedArithmetic), ("smith", SmithArithmetic),
                           ("quotient_table", lambda c: TabulatedArithmetic(
                               c, max_states=args.max_states, max_entries=args.max_entries))):
        builds[label], models[label] = timed(lambda factory=factory: factory(cert))
        memory[label] = retained_bytes(models[label])
    audit_ms, audit = timed(lambda: audit_quotient_table(source, cert, models["quotient_table"]))
    full_table = None
    try:
        full_setup, full_table = timed(lambda: FullStateTable(source, args.max_states, args.max_entries))
        full_audit_ms, full_audit = timed(full_table.audit)
        full_info = {"status": "available", "setup_ms": full_setup, "audit_ms": full_audit_ms,
                     "audit": full_audit, "states": full_table.states, "entries": full_table.entries,
                     "retained_python_bytes": retained_bytes(full_table)}
    except Unresolved as exc:
        full_info = {"status": "over_cap", "reason": str(exc),
                     "states": direct.modulus ** direct.dimension,
                     "entries": direct.modulus ** direct.dimension *
                         (direct.dimension + len(direct.actions) + direct.outputs)}
    batch = query_batch(source, args.queries, args.max_word, args.seed + source["dimension"])
    expected = [direct.execute(s, w) for s, w in batch]
    expected_reports = [models["smith"].execute(s, w) for s, w in batch]
    if [r["output"] for r in expected_reports] != expected:
        raise AssertionError("Smith runtime disagrees with original source")
    code_batch = [(report["initial_code"], word) for report, (_, word) in zip(expected_reports, batch)]
    timings = {"state": {}, "code": {}}
    timings["state"]["sparse_source"] = samples(
        lambda: [direct.execute(s, w) for s, w in batch], expected, args.repetitions)
    for label, model in models.items():
        timings["state"][label] = samples(
            lambda model=model: [model.execute(s, w) for s, w in batch], expected_reports, args.repetitions)
        timings["code"][label] = samples(
            lambda model=model: [model.execute_code(c, w) for c, w in code_batch], expected_reports, args.repetitions)
    # This baseline charges the source execution for lifting compact input, as it
    # must operate on an actual ambient representative. The compact baselines do not lift.
    def source_codes(model):
        return [model.execute(models["smith"].state_from_code(c), w) for c, w in code_batch]
    timings["code"]["sparse_source_with_lift"] = samples(lambda: source_codes(direct), expected, args.repetitions)
    if full_table is not None:
        timings["state"]["full_state_table"] = samples(
            lambda: [full_table.execute(s, w) for s, w in batch], expected, args.repetitions)
        timings["code"]["full_state_table_with_lift"] = samples(
            lambda: source_codes(full_table), expected, args.repetitions)
    table_setup = builds["quotient_table"] + audit_ms
    wins = {}
    for horizon, baseline in (("state", "sparse_source"), ("state", "smith"),
                              ("code", "smith"), ("state", "full_state_table")):
        if baseline not in timings[horizon]:
            continue
        fast, slow = timings[horizon]["quotient_table"]["median_ms"], timings[horizon][baseline]["median_ms"]
        setup_difference = (table_setup - builds["smith"]) if baseline == "smith" else (
            acquisition_ms + table_setup - (full_info["setup_ms"] + full_info["audit_ms"]
                                           if baseline == "full_state_table" else source_ms))
        wins[horizon + "_vs_" + baseline] = {
            "retained_speed_ratio": round(slow / fast, 6) if fast else None,
            "extra_setup_excluding_kernel_ms": round(setup_difference, 6),
            "break_even_queries_excluding_kernel": break_even(setup_difference, fast, slow, args.queries)}
    return {"name": name, "synthetic": name not in {"two_mode", "shared_probe"},
            "description": "Dense switching source; every coordinate contributes to both declared aggregate family and total output"
                           if name.startswith("aggregate") else "Full-rank control with no state compression"
                           if name == "full_rank_control" else "Existing repository source fixture",
            "generated_source": source if name not in {"two_mode", "shared_probe"} else None,
            "source_sha256": sha256(raw).hexdigest(), "certificate_sha256": sha256(certificate_bytes).hexdigest(),
            "source_bytes": len(raw), "certificate_bytes": len(certificate_bytes),
            "dimension": source["dimension"], "rank": cert["rank"],
            "prime": source["prime"], "precision": source["precision"],
            "smith_exponents": cert["smith"]["exponents"],
            "runtime_info": models["quotient_table"].runtime_info,
            "lifecycle": {"certificate_acquisition_ms": acquisition_ms, "sparse_source_setup_ms": source_ms,
                          "runtime_setup_ms": builds, "independent_quotient_audit_ms": audit_ms,
                          "independent_quotient_audit": audit, "kernel_opening": "not measured here"},
            "retained_python_bytes": {"sparse_source": retained_bytes(direct), **memory},
            "full_state_table": full_info,
            "workload": {"seed": args.seed + source["dimension"], "queries": len(batch),
                         "action_steps": sum(len(w) for _, w in batch),
                         "word_lengths": [len(w) for _, w in batch],
                         "distinct_words": len({tuple(w) for _, w in batch}),
                         "inputs_sha256": digest(batch), "outputs_sha256": digest(expected),
                         "code_inputs_sha256": digest(code_batch)},
            "timings": timings, "comparisons": wins}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "check-logs/new-runtime.json")
    parser.add_argument("--queries", type=int, default=96)
    parser.add_argument("--max-word", type=int, default=256)
    parser.add_argument("--repetitions", type=int, default=3)
    parser.add_argument("--seed", type=int, default=714239)
    parser.add_argument("--max-states", type=int, default=65536)
    parser.add_argument("--max-entries", type=int, default=1000000)
    parser.add_argument("--dimension", type=int, default=16)
    args = parser.parse_args()
    if min(args.queries, args.max_word, args.repetitions, args.max_states, args.max_entries) < 1 or args.dimension < 2:
        parser.error("Positive workload/cap values and dimension >=2 are required")
    implementation_files = ("src/observation_compiler.py", "src/observation_runtime.py",
                            "tools/run_verified_compiler.py", "tests/verify_observation_runtime.py",
                            "tests/benchmark_observation_runtime.py")
    implementation_hashes = {path: sha256((ROOT / path).read_bytes()).hexdigest()
                             for path in implementation_files}
    cases = [(name, source_fixture(name)) for name in ("two_mode", "shared_probe")]
    cases.append(("full_rank_control", full_rank_source()))
    cases.append(("aggregate_dense", aggregate_source(args.dimension, seed=args.seed + 13)))
    result = {"schema": "observation-runtime-benchmark/1", "recorded_utc": datetime.now(timezone.utc).isoformat(),
              "environment": {"python": platform.python_version(), "platform": platform.platform()},
              "scope": "Exact finite-precision modular observations. No GPU, renderer, or universal speedup claim.",
              "trust": "Candidate certificate acquired here; independent Lean model gate must be measured separately before production use.",
              "timing_contract": "perf_counter_ns wall time; complete public-input validation included in retained calls; no word cache.",
              "memory_contract": "Retained Python object sizes with shared references counted once; not process RSS or peak allocation.",
              "caps": {"states": args.max_states, "scalar_entries": args.max_entries},
              "implementation_sha256": implementation_hashes,
              "repetitions": args.repetitions, "cases": []}
    for name, source in cases:
        case = run_case(name, source, args)
        result["cases"].append(case)
        print(json.dumps({"case": name, "rank": case["rank"], "comparisons": case["comparisons"]}), flush=True)
    if any(sha256((ROOT / path).read_bytes()).hexdigest() != value
           for path, value in implementation_hashes.items()):
        raise RuntimeError("Implementation changed during measurement; rerun against a stable snapshot")
    save_json(args.output, result)
    print("Exact source outputs and all attained table edges matched. Wrote", args.output)


if __name__ == "__main__":
    main()
