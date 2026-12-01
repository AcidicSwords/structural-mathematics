"""Compare complete checked compiler lifecycles against matched exact computations."""
import argparse
from copy import deepcopy
from datetime import datetime, timezone
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import gcd
from os import cpu_count
from pathlib import Path
import platform
import random
from statistics import median
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns


def encoded(value):
    return (json.dumps(value, indent=2, allow_nan=False) + "\n").encode("utf-8")


def fingerprint(value):
    return sha256(encoded(value)).hexdigest()


def timed(fn):
    before = perf_counter_ns()
    result = fn()
    return (perf_counter_ns() - before) / 1_000_000, result


def samples(values):
    return {"samples_ms": [round(v, 6) for v in values], "median_ms": round(median(values), 6)}


def must(condition, message):
    if not condition:
        raise AssertionError(message)


def repeated(fn, expected, repetitions):
    times = []
    for _ in range(repetitions):
        elapsed, actual = timed(fn)
        must(actual == expected, "Repeated computation changed its exact result")
        times.append(elapsed)
    return samples(times)


def residue(value, modulus):
    if type(value) is int:
        return value % modulus
    value = Fraction(value)
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def matrix_residues(matrix, modulus):
    return tuple(tuple(residue(x, modulus) for x in row) for row in matrix)


def direct_product(row, matrix, width, modulus):
    columns = zip(*matrix) if matrix else (() for _ in range(width))
    return tuple(sum(x * b for x, b in zip(row, col)) % modulus for col in columns)


class DirectObservation:
    """Acts on the original state and projects only after the last action."""

    def __init__(self, source):
        self.modulus = source["prime"] ** source["precision"]
        self.dimension, self.outputs = source["dimension"], source["outputs"]
        self.actions = [matrix_residues(a, self.modulus) for a in source["actions"]]
        self.output = matrix_residues(source["output"], self.modulus)

    def execute(self, state, word):
        x = tuple(residue(t, self.modulus) for t in state)
        for a in word:
            x = direct_product(x, self.actions[a], self.dimension, self.modulus)
        return list(direct_product(x, self.output, self.outputs, self.modulus))


def checked_model(api, raw):
    """Acquire and independently replay these bytes before constructing retained arithmetic."""
    costs = {}
    costs["construction"], cert = timed(lambda: api.compile_source(json.loads(raw)))
    with TemporaryDirectory(prefix="compiler-benchmark-") as tmp:
        sp, cp = (Path(tmp) / name for name in ("source.json", "certificate.json"))
        sp.write_bytes(raw)
        cp.write_bytes(encoded(cert))
        costs["kernel_model_replay"], proof = timed(lambda: api.verify(sp, cp))
    costs["prepare_reduced_arithmetic"], model = timed(lambda: api.ReducedArithmetic(cert))
    must(proof["status"] == "verified", "The source and certificate must pass kernel replay")
    return cert, proof, model, costs


def input_batch(source, seed, count, first_query):
    generator = random.Random(seed)
    modulus = source["prime"] ** source["precision"]
    batch = [first_query]
    for index in range(1, count):
        state = [generator.randrange(modulus) for _ in range(source["dimension"])]
        word = [generator.randrange(len(source["actions"])) for _ in range((index - 1) % 33)]
        batch.append((state, word))
    return batch


def finite_carrier(source, direct, model):
    """Check every finite source state, successor, and decoded representative in the two small fixtures."""
    fibers, observations, transitions = {}, {}, {}
    for state in product(range(direct.modulus), repeat=source["dimension"]):
        x = list(state)
        initial = model.execute(x, [])
        code = tuple(initial["initial_code"])
        fibers[code] = fibers.get(code, 0) + 1
        output = direct.execute(x, [])
        must(initial["output"] == output == observations.setdefault(code, output),
             "A single attained code gives two present observations")
        for a, action in enumerate(direct.actions):
            successor = list(direct_product(x, action, direct.dimension, direct.modulus))
            successor_code = tuple(model.execute(successor, [])["initial_code"])
            step = model.execute(x, [a])
            must(tuple(step["final_code"]) == successor_code == transitions.setdefault((code, a), successor_code)
                 and step["output"] == direct.execute(x, [a]), "A quotient transition failed on a source state")
    codes = set(product(*(range(size) for size in model.sizes)))
    must(set(fibers) == codes, "The arithmetic code carrier contains an unattained value")
    for code in codes:
        lifted = model.state_from_code(list(code))
        must(tuple(model.execute(lifted, [])["initial_code"]) == code, "Representative fails to encode back")
    table = [(code, observations[code], [transitions[code, a] for a in range(len(direct.actions))])
             for code in sorted(codes)]
    return {"source_states": sum(fibers.values()), "attained_codes": len(codes),
            "quotient_edges": len(transitions), "fiber_sizes": sorted(set(fibers.values())),
            "quotient_table_sha256": fingerprint(table)}


def observations(api, raw, seed, count, first_query, reps, kernel_reps):
    source = json.loads(raw)
    batch = input_batch(source, seed, count, first_query)
    direct = DirectObservation(source)
    def direct_batch():
        return [direct.execute(state, word) for state, word in batch]
    expected = direct_batch()
    state, word = first_query
    cold_times, opening_times, full_batch_times = [], [], []
    phase_times = {}
    for _ in range(kernel_reps):
        elapsed, (report, cold_cert) = timed(lambda: api.run(raw, state=state, word=word))
        must(report["status"] == "verified" and report["output"] == expected[0],
             "Ground kernel verdict and full-state observation disagree")
        cold_times.append(elapsed)

        start = perf_counter_ns()
        opened, (cert, proof, model, phases) = timed(lambda: checked_model(api, raw))
        opening_times.append(opened)
        def reduced_batch():
            return [model.execute(state, word)["output"] for state, word in batch]
        actual = reduced_batch()
        full_batch_times.append((perf_counter_ns() - start) / 1_000_000)
        must(actual == expected, "Original and reduced action words disagree")
        must(cert == cold_cert and proof["certificate_sha256"] == report["certificate_sha256"],
             "Cold and retained runs must validate the same certificate")
        for name, value in phases.items():
            phase_times.setdefault(name, []).append(value)

    def direct_lifecycle():
        model = DirectObservation(json.loads(raw))
        return [model.execute(s, w) for s, w in batch]
    def direct_single():
        return DirectObservation(json.loads(raw)).execute(state, word)
    return {
        "source_sha256": proof["source_sha256"], "certificate_sha256": proof["certificate_sha256"],
        "query_sha256": report["query_sha256"], "replay_axioms": proof["axioms"],
        "prime": source["prime"], "precision": source["precision"], "dimension": source["dimension"],
        "outputs": source["outputs"], "rank": cert["rank"], "smith_exponents": cert["smith"]["exponents"],
        "attained_states": report["attained_states"], "uncertainty": source["uncertainty"],
        "finite_carrier": finite_carrier(source, direct, model),
        "workload": {"seed": seed, "queries": count, "action_steps": sum(len(w) for _, w in batch),
                     "longest_word": max(len(w) for _, w in batch), "inputs_sha256": fingerprint(batch),
                     "matched_outputs_sha256": fingerprint(expected),
                     "example": {"state": state, "word": word, "output": expected[0]}},
        "fresh_single": {"direct": repeated(direct_single, expected[0], reps),
                         "compiler_with_model_and_ground_query_replay": samples(cold_times)},
        "fresh_batch": {"direct": repeated(direct_lifecycle, expected, reps),
                        "compiler_with_model_replay_then_all_queries": samples(full_batch_times),
                        "compiler_total_ms_per_query": round(median(full_batch_times) / count, 6)},
        "opening_checked_model": {"total": samples(opening_times),
                                  **{name: samples(times) for name, times in phase_times.items()}},
        "retained_batch": {"direct": repeated(direct_batch, expected, reps),
                           "compiler": repeated(reduced_batch, expected, reps)},
    }, cert


def probe_value(probe, matrix, modulus):
    return tuple(x for row in probe for x in direct_product(row, matrix, len(matrix[0]), modulus))


def full_probe_image(probe, nominal, modulus):
    k, a, b = len(probe), len(nominal), len(nominal[0])
    offset = probe_value(probe, nominal, modulus)
    columns = {tuple(sum(u * v for u, v in zip(row, c)) % modulus for row in probe)
               for c in product(range(modulus), repeat=a)}
    return {tuple((cols[j][i] + offset[i*b + j]) % modulus for i in range(k) for j in range(b))
            for cols in product(columns, repeat=b)}


def compact_probe_image(probe, nominal, generators, modulus):
    outputs = {probe_value(probe, nominal, modulus)}
    for matrix in generators:
        direction = probe_value(probe, matrix, modulus)
        outputs = {tuple((x + t*v) % modulus for x, v in zip(point, direction))
                   for point in outputs for t in range(modulus)}
    return outputs


def shared_probes(cert, source_digest, reps):
    source = cert["source"]
    req = source["uncertainty"]
    modulus = source["prime"] ** source["precision"]
    probes = [[list(row)] for row in product(range(modulus), repeat=req["rows"])]
    nominal = matrix_residues(req["nominal"], modulus)
    generators = [matrix_residues(g, modulus) for g in cert["alphabet"]["generators"]]
    def full():
        return [full_probe_image(x, nominal, modulus) for x in probes]
    def compact():
        return [compact_probe_image(x, nominal, generators, modulus) for x in probes]
    exact = full()
    must(compact() == exact, "Whole-matrix choices must match every simultaneous probe output")
    counts = [len(x) for x in exact]
    ideal_sizes = [(modulus // gcd(modulus, *probe[0])) ** req["cols"] for probe in probes]
    must(counts == ideal_sizes, "An affine probe image has the wrong column-ideal cardinality")
    both_rows = [[1, 0], [0, 1]]
    unit_error = [[1, 0, 0], [0, 0, 0]]
    target_matrix = [[(x + t) % modulus for x, t in zip(row, change)]
                     for row, change in zip(nominal, unit_error)]
    target = probe_value(both_rows, target_matrix, modulus)
    stronger_image = compact_probe_image(both_rows, nominal, generators, modulus)
    must(target not in stronger_image, "The one-probe alphabet unexpectedly covers the rank-two test")
    return {"source_sha256": source_digest, "certificate_sha256": fingerprint(cert),
            "prime": source["prime"], "precision": source["precision"], "nominal": req["nominal"],
            "rows": req["rows"], "cols": req["cols"], "probes": probes,
            "full_directions": req["rows"] * req["cols"], "compact_directions": len(generators),
            "output_counts": counts, "count_frequencies": {str(n): counts.count(n) for n in sorted(set(counts))},
            "output_sets_sha256": fingerprint([sorted(x) for x in exact]),
            "stronger_probe_counterexample": {"probe": both_rows, "full_perturbation": unit_error,
                    "full_affine_output": list(target), "compact_output_count": len(stronger_image),
                    "observed_by_compact_alphabet": False},
            "full_column_image": repeated(full, exact, reps),
            "compact_whole_matrix_image": repeated(compact, exact, reps)}


def square_source():
    action = [[0, 1], [0, 0]]
    return {"version": "operator-observation/1", "prime": 2, "precision": 3, "dimension": 2,
            "outputs": 1, "actions": [action], "output": [[0], [1]],
            "uncertainty": {"rows": 2, "cols": 2, "probes": 1, "choice": "independent",
                            "nominal": action}}


def boundedness(api, robust, reps, kernel_reps):
    source = square_source()
    raw = encoded(source)
    p, d = source["prime"], source["dimension"]
    order, strengths = 1, [0, 1, 2, 3]
    def elementary(dim):
        return [robust.Matrix(dim, dim, [int(i == j) for j in range(dim*dim)]) for i in range(dim*dim)]
    def generic(nominal, generators):
        outcomes = []
        for strength in strengths:
            letters = nominal + [robust.F(p)**strength * g for g in generators]
            z = robust.weighted_rates(letters, [order]*len(letters), p)
            outcomes.append([z["admitted"], str(z["constant"]) if z["admitted"] else None])
        return outcomes
    def analytic(nominal):
        outcomes = []
        for strength in strengths:
            z = robust.full_entry(nominal, [order], p, [strength])
            must(z["status"] in {"BOUNDED", "UNBOUNDED"}, "RS.04 requires an admitted nominal family")
            admitted = z["status"] == "BOUNDED"
            outcomes.append([admitted, str(z["constant"]) if admitted else None])
        return outcomes
    nominal = [robust.Matrix(source["actions"][0])]
    full = elementary(d)
    exact = analytic(nominal)
    setup, compact_lifecycle = [], []
    for _ in range(kernel_reps):
        before = perf_counter_ns()
        elapsed, (cert, proof, _, _) = timed(lambda: checked_model(api, raw))
        setup.append(elapsed)
        from_cert = [robust.Matrix(cert["source"]["actions"][0])]
        compact = [robust.Matrix(g) for g in cert["alphabet"]["generators"]]
        decisions = generic(from_cert, compact)
        compact_lifecycle.append((perf_counter_ns() - before) / 1_000_000)
        must(decisions == exact, "Compiled stress decisions disagree with the analytic baseline")
    must(generic(nominal, full) == exact, "Full generic boundedness or sharp intercept differs")
    must({a for a, _ in exact} == {True, False}, "Benchmark must exercise both boundedness verdicts")
    def fresh_full():
        given = json.loads(raw)
        return generic([robust.Matrix(given["actions"][0])], elementary(given["dimension"]))
    def fresh_analytic():
        return analytic([robust.Matrix(json.loads(raw)["actions"][0])])
    return {"source": source, "source_sha256": proof["source_sha256"],
            "certificate_sha256": proof["certificate_sha256"], "parent_rate": order,
            "strengths": strengths, "full_directions": len(full), "compact_directions": len(compact),
            "admitted_and_sharp_intercept": exact, "compiler_model_opening": samples(setup),
            "fresh_four_strengths": {"full_generic": repeated(fresh_full, exact, reps),
                    "from_checked_compiler": samples(compact_lifecycle),
                    "analytic_RS04": repeated(fresh_analytic, exact, reps)},
            "full_generic": repeated(lambda: generic(nominal, full), exact, reps),
            "compact_generic": repeated(lambda: generic(nominal, compact), exact, reps),
            "analytic_RS04": repeated(lambda: analytic(nominal), exact, reps)}


def rejected(fn, error, detail):
    try:
        fn()
    except error as exc:
        must(detail in str(exc), "The rejection had a different cause")
        return True
    raise AssertionError("A negative workload was accepted")


def invalidation(api, raw, cert, reps, kernel_reps):
    edited = json.loads(raw)
    edited["actions"][0][1][0] = 1
    edited_raw = encoded(edited)
    old = encoded(cert)
    state, word = [0, 1, 0, 0], [0]
    before = DirectObservation(json.loads(raw)).execute(state, word)
    after = DirectObservation(edited).execute(state, word)
    must(before == [4] and after == [1], "Edit must change the actual protected future output")

    def stale():
        return rejected(lambda: api.run(edited_raw, old, state=state, word=word),
                        api.Refused, "independent source differs")
    stale_times = repeated(stale, True, reps)
    fresh = []
    for _ in range(kernel_reps):
        elapsed, (report, new_cert) = timed(lambda: api.run(edited_raw, state=state, word=word))
        must(report["output"] == after and report["status"] == "verified", "Edited source replay failed")
        fresh.append(elapsed)
    old_count = edited["prime"] ** sum(max(edited["precision"] - e, 0) for e in cert["smith"]["exponents"])
    must((old_count, report["attained_states"]) == (16, 64), "Source edit must change the attained carrier")

    mutant = deepcopy(cert)
    mutant["basis"][0][0] += 1
    with TemporaryDirectory(prefix="compiler-benchmark-negative-") as tmp:
        sp, cp = (Path(tmp) / name for name in ("source.json", "certificate.json"))
        sp.write_bytes(raw)
        cp.write_bytes(encoded(mutant))
        denied = repeated(lambda: rejected(lambda: api.verify(sp, cp), api.Refused,
                         "Lean proved the submitted source, certificate or query fails its predicate"),
                         True, kernel_reps)
    budget = repeated(lambda: rejected(lambda: api.compile_source(edited, api.Budget(0)),
                                       api.Unresolved, "operation allowance"), True, reps)
    return {"source_sha256": sha256(raw).hexdigest(), "old_certificate_sha256": fingerprint(cert),
            "edit": "actions[0][1][0] from 4 to 1", "state": state, "word": word,
            "before": before, "after": after, "edited_source_sha256": report["source_sha256"],
            "old_attained_states": old_count, "new_attained_states": report["attained_states"],
            "new_certificate_sha256": fingerprint(new_cert), "edited_query_sha256": report["query_sha256"],
            "outcomes": {"stale_certificate": "source mismatch refused", "edited_recovery": "verified",
                         "altered_basis": "kernel proved false predicate", "zero_budget": "unresolved"},
            "stale_source_snapshot_refusal": stale_times, "fresh_edited_ground_proof": samples(fresh),
            "altered_basis_kernel_refusal": denied, "altered_certificate_sha256": fingerprint(mutant),
            "zero_budget_unresolved": budget}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path)
    parser.add_argument("--repetitions", type=int, default=5)
    parser.add_argument("--kernel-repetitions", type=int, default=1)
    parser.add_argument("--queries", type=int, default=128)
    args = parser.parse_args()
    if min(args.repetitions, args.kernel_repetitions, args.queries) < 1:
        parser.error("The repetition and query counts must be positive")
    repo = args.repo.resolve()
    sys.path.insert(0, str(repo))
    from tools import run_verified_compiler as api
    from tools.compile_observation import save_json
    from src import robust
    import sympy
    examples = repo / "examples/compiler"
    two_raw = (examples / "two_mode.json").read_bytes()
    shared_raw = (examples / "shared_probe.json").read_bytes()
    reps, kernel_reps = args.repetitions, args.kernel_repetitions
    result = {"recorded_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
              "environment": {"os": platform.system(), "machine": platform.machine(),
                              "os_release": platform.release(), "processor": platform.processor(),
                              "logical_cpus": cpu_count(),
                              "python": platform.python_version(), "sympy": sympy.__version__,
                              "lean_toolchain": (repo / "formal/lean-toolchain").read_text().strip()},
              "clock": "perf_counter_ns elapsed wall time, reported in milliseconds",
              "setup": "Fresh source and certificate snapshots with installed Lean and cached dependencies",
              "repetitions": reps, "kernel_repetitions": kernel_reps, "observations": {}}
    for name, raw, seed, query in (("two_mode", two_raw, 18329, ([1, 0, 0, 0], [1, 0])),
                                   ("shared_probe", shared_raw, 25791, (["1/3", 3], [0, 0]))):
        case, cert = observations(api, raw, seed, args.queries, query, reps, kernel_reps)
        result["observations"][name] = case
        if name == "two_mode":
            old_cert = cert
        else:
            result["shared_affine_outputs"] = shared_probes(cert, case["source_sha256"], reps)
    result["square_switched_threshold"] = boundedness(api, robust, reps, kernel_reps)
    result["negative_and_recovery"] = invalidation(api, two_raw, old_cert, reps, kernel_reps)
    output = args.output or repo / "evidence/compiler_benchmark.json"
    save_json(output, result)
    print(f"Verified exact observations, complete probe images, RS.04, and negative cases. Wrote {output}")


if __name__ == "__main__":
    main()

