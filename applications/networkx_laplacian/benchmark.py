"""Measure the complete existing API on independently recorded graph data.

Each timed sample constructs a fresh graph and calculates every requested score.
Both implementations use the same pinned NetworkX helpers and dispatch wrapper.
No graph is generated, padded, rescaled, sampled, or stripped of its weights.
"""

from __future__ import annotations

import argparse
import ast
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import time
import tracemalloc

from prepare import DEFAULT_WORKSPACE, HERE, git, sha256


DATASETS = ("karate", "les_miserables", "netscience")
ROUTES = ("original", "patched", "classical_local_reference")
RTOL = 5e-13
ATOL = 2e-15


def load_functions(workspace: Path):
    """Change only the baseline dispatch registry key, keeping its function body."""
    manifest = json.loads((HERE / "provenance.json").read_text())
    binding = manifest["networkx"]
    source = workspace / "networkx"
    if git(source, "rev-parse", "HEAD").decode().strip() != binding["commit"]:
        raise RuntimeError("Unpinned NetworkX checkout")
    changed = set(git(source, "diff", "--name-only", "HEAD").decode().splitlines())
    if changed != {item["path"] for item in [binding, *binding["companion_files"]]}:
        raise RuntimeError(f"Unexpected tracked changes to benchmarked dependency: {sorted(changed)}")
    baseline_bytes = git(source, "show", f'{binding["commit"]}:{binding["path"]}')
    if sha256(baseline_bytes) != binding["original_sha256"]:
        raise RuntimeError("Baseline source digest mismatch")
    if sha256((source / binding["path"]).read_bytes()) != binding["patched_sha256"]:
        raise RuntimeError("Patched source digest mismatch")
    for item in binding["companion_files"]:
        if sha256((source / item["path"]).read_bytes()) != item["patched_sha256"]:
            raise RuntimeError("Patched tests digest mismatch")
    sys.path.insert(0, str(source))
    import networkx as nx
    import numpy as np
    import scipy as sp

    if Path(nx.__file__).resolve().parent.parent != source.resolve():
        raise RuntimeError("Imported NetworkX from a different checkout")
    syntax = ast.parse(baseline_bytes)
    function = next(node for node in syntax.body if isinstance(node, ast.FunctionDef))
    body_before = ast.dump(ast.Module(body=function.body, type_ignores=[]))
    decorator = function.decorator_list[0]
    if not isinstance(decorator, ast.Call):
        raise RuntimeError("Unexpected baseline decorator")
    decorator.keywords.append(ast.keyword(arg="name", value=ast.Constant(value="_structural_laplacian_baseline")))
    ast.fix_missing_locations(syntax)
    if ast.dump(ast.Module(body=function.body, type_ignores=[])) != body_before:
        raise RuntimeError("Baseline function body changed")
    namespace = {"__name__": "_structural_laplacian_baseline"}
    exec(compile(syntax, "<pinned original NetworkX laplacian.py>", "exec"), namespace)
    return nx, np, sp, {
        "original": partial(namespace["laplacian_centrality"], backend="networkx"),
        "patched": partial(nx.laplacian_centrality, backend="networkx"),
        "classical_local_reference": classical_local_reference,
    }


def classical_local_reference(graph):
    """Known local formula, precomputing all degrees; positive simple graphs only.

    This stronger algorithmic baseline is not claimed as a new contribution or
    a complete replacement for the NetworkX API. See the cited 2012/2015 work.
    """
    if graph.is_directed() or graph.is_multigraph():
        raise ValueError("Reference scope is undirected simple graphs")
    degrees = {}
    for node, neighbors in graph.adj.items():
        if node in neighbors:
            raise ValueError("Reference scope excludes self-loops")
        weights = [attributes.get("weight", 1) for attributes in neighbors.values()]
        if any(weight < 0 for weight in weights):
            raise ValueError("Reference scope excludes negative weights")
        degrees[node] = sum(weights)
    full_energy = sum(value * value for value in degrees.values()) + 2 * sum(
        attributes.get("weight", 1) ** 2 for _, _, attributes in graph.edges(data=True)
    )
    return {
        node: float(
            (degrees[node] ** 2 + sum(
                attributes.get("weight", 1) ** 2
                + 2 * degrees[other] * attributes.get("weight", 1)
                for other, attributes in neighbors.items()
            )) / full_energy
        )
        for node, neighbors in graph.adj.items()
    }


def load_graph(dataset: str, workspace: Path, nx, sp):
    if dataset == "karate":
        return nx.karate_club_graph()
    if dataset == "les_miserables":
        return nx.les_miserables_graph()
    manifest = json.loads((HERE / "provenance.json").read_text())["netscience"]
    path = workspace / "networkx-laplacian-data" / "netscience.mtx"
    if sha256(path.read_bytes()) != manifest["matrix_sha256"]:
        raise RuntimeError("Dataset changed")
    # Matrix Market declares the original full shape, including isolated nodes.
    return nx.from_scipy_sparse_array(sp.io.mmread(path), create_using=nx.Graph)


def output_digest(scores: dict) -> str:
    return sha256(json.dumps(list(scores.items()), separators=(",", ":"), allow_nan=False).encode())


def compare(scores: dict, expected: dict, np) -> dict:
    if list(scores) != list(expected):
        raise AssertionError("Changed node coverage or output order")
    actual = np.array(list(scores.values()))
    reference = np.array(list(expected.values()))
    np.testing.assert_allclose(actual, reference, rtol=RTOL, atol=ATOL)
    absolute = np.abs(actual - reference)
    nonzero = reference != 0
    return {
        "scores_checked": len(expected),
        "bitwise_equal_float64": int(np.count_nonzero(actual.view(np.uint64) == reference.view(np.uint64))),
        "max_absolute_difference": float(absolute.max(initial=0)),
        "max_relative_difference_nonzero": float((absolute[nonzero] / np.abs(reference[nonzero])).max(initial=0)),
    }


def worker(workspace: Path, route: str, dataset: str, memory: bool):
    started = time.perf_counter()
    nx, np, sp, functions = load_functions(workspace)
    loaded = time.perf_counter()
    graph = load_graph(dataset, workspace, nx, sp)
    ready = time.perf_counter()
    if memory:
        tracemalloc.start()
    result = functions[route](graph)
    finished = time.perf_counter()
    measured = {
        "dependency_import_and_baseline_load_seconds": loaded - started,
        "graph_load_seconds": ready - loaded,
        "api_seconds": finished - ready,
        "worker_seconds": finished - started,
        "output_sha256": output_digest(result),
    }
    if memory:
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        measured["peak_traced_api_allocation_bytes"] = peak
        measured["timing_scope"] = "memory-instrumented; not used for speedup"
    print(json.dumps(measured), flush=True)


def run(workspace: Path, repeats: int, output: Path):
    nx, np, sp, functions = load_functions(workspace)
    manifest = json.loads((HERE / "provenance.json").read_text())
    report = {
        "schema": 1,
        "status": "RUNNING",
        "harness_sha256": sha256(Path(__file__).read_bytes()),
        "networkx": manifest["networkx"],
        "environment": {
            "python": sys.version,
            "numpy": np.__version__,
            "scipy": sp.__version__,
            "networkx_version": nx.__version__,
            "platform": platform.platform(),
            "processor": platform.processor(),
            "cpu_count": os.cpu_count(),
            "thread_environment": {name: os.environ.get(name) for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS")},
        },
        "protocol": {
            "repeats": repeats,
            "scope": "complete all-node normalized API call; fresh original graph per sample; graph loading also measured",
            "baseline": "pinned upstream body unchanged; only dispatch registry name renamed to coexist with patched API",
            "backend": "networkx explicitly selected for both API routes; no automatic alternate backend",
            "ordering": "all routes each repetition; reverse order on odd repetitions",
            "data": "complete independently recorded datasets with original weights, including isolates",
            "correctness_rtol": RTOL,
            "correctness_atol": ATOL,
            "cold_scope": "fresh Python subprocess; cached local dataset; includes interpreter, dependency loading, graph loading, API, and output serialization",
            "memory_scope": "fresh subprocess; peak tracemalloc allocation during complete API call; graph and imports already loaded",
            "novelty": "known local quadratic-energy cancellation; application and compatibility work, not a new centrality algorithm",
        },
        "datasets": [],
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    for dataset in DATASETS:
        graph = load_graph(dataset, workspace, nx, sp)
        expected = functions["original"](graph)
        item = {
            "name": dataset,
            "nodes": len(graph),
            "edges": graph.number_of_edges(),
            "isolates": nx.number_of_isolates(graph),
            "weights_preserved": True,
            "original_output_sha256": output_digest(expected),
            "routes": {},
        }
        for route in ROUTES:
            checked_scores = functions[route](graph)
            comparison = compare(checked_scores, expected, np)
            if dataset != "netscience" and comparison["bitwise_equal_float64"] != len(graph):
                raise AssertionError("Integer-weight real-network outputs must agree bit for bit")
            item["routes"][route] = {
                "correctness": comparison,
                "output_sha256": output_digest(checked_scores),
                "api_seconds": [],
                "graph_load_seconds": [],
                "load_plus_api_seconds": [],
            }
        for repetition in range(repeats):
            ordering = ROUTES if repetition % 2 == 0 else ROUTES[::-1]
            for route in ordering:
                started = time.perf_counter()
                fresh = load_graph(dataset, workspace, nx, sp)
                ready = time.perf_counter()
                scores = functions[route](fresh)
                done = time.perf_counter()
                compare(scores, expected, np)
                row = item["routes"][route]
                row["graph_load_seconds"].append(ready - started)
                row["api_seconds"].append(done - ready)
                row["load_plus_api_seconds"].append(done - started)
            print(f"{dataset}: repetition {repetition + 1}/{repeats} checked", file=sys.stderr, flush=True)
        for route in ROUTES:
            row = item["routes"][route]
            for column in ("api_seconds", "graph_load_seconds", "load_plus_api_seconds"):
                row[f"median_{column}"] = statistics.median(row[column])
        old, new = item["routes"]["original"], item["routes"]["patched"]
        item["api_speedup"] = old["median_api_seconds"] / new["median_api_seconds"]
        item["load_plus_api_speedup"] = old["median_load_plus_api_seconds"] / new["median_load_plus_api_seconds"]
        report["datasets"].append(item)
        output.write_text(json.dumps(report, indent=2) + "\n")

    report["netscience_process_measurements"] = {}
    for route in ("original", "patched"):
        record = {}
        for mode in ("cold", "memory"):
            command = [sys.executable, str(Path(__file__).resolve()), "--workspace", str(workspace),
                       "--worker", route, "--dataset", "netscience"]
            if mode == "memory":
                command.append("--memory")
            started = time.perf_counter()
            completed = subprocess.run(command, text=True, capture_output=True, check=True, timeout=180)
            wall = time.perf_counter() - started
            record[mode] = json.loads(completed.stdout)
            expected_digest = report["datasets"][-1]["routes"][route]["output_sha256"]
            if record[mode]["output_sha256"] != expected_digest:
                raise AssertionError(f"{mode} worker output differs from checked warm output")
            record[mode]["subprocess_wall_seconds"] = wall
            print(f"netscience: {route} {mode} checked", file=sys.stderr, flush=True)
        report["netscience_process_measurements"][route] = record
    report["status"] = "PASS"
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "output": str(output), "datasets": [
        {"name": item["name"], "api_speedup": item["api_speedup"], "load_plus_api_speedup": item["load_plus_api_speedup"]}
        for item in report["datasets"]
    ]}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=DEFAULT_WORKSPACE)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--output", type=Path, default=HERE / "evidence" / "benchmark.json")
    parser.add_argument("--worker", choices=ROUTES)
    parser.add_argument("--dataset", choices=DATASETS, default="netscience")
    parser.add_argument("--memory", action="store_true")
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    if args.worker:
        worker(args.workspace.resolve(), args.worker, args.dataset, args.memory)
    else:
        run(args.workspace.resolve(), args.repeats, args.output.resolve())
