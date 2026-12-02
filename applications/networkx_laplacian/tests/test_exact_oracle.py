"""Independent correctness checks for the NetworkX Laplacian optimization.

Run against a checkout containing the candidate change, for example::

    NETWORKX_SOURCE_DIR=/path/to/networkx PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 \
        python -m pytest applications/networkx_laplacian/tests/test_exact_oracle.py

The real-data checks use NetworkX's actual karate-club and Les Miserables
data. Constructed graphs below are semantic regression cases,
not performance evidence. The exact oracle deliberately performs the original
dense deletion, without using the candidate's local energy formula.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
import warnings

import pytest


SOURCE_COMMIT = "5320de00bb3516920819ad8285e97df8d76c0a3d"
SOURCE_FILE = "networkx/algorithms/centrality/laplacian.py"
SOURCE_SHA256 = "09384b026843ced721c0c5f56c4bc73220efc5e82962ccba5fc25a6f7bc70de8"
SOCIAL_DATA_SHA256 = "6ebcc049ca40c5619113113d27b16e889dbd419c419bc6d7a518027342281cfd"

if os.environ.get("NETWORKX_SOURCE_DIR"):
    sys.path.insert(0, str(Path(os.environ["NETWORKX_SOURCE_DIR"]).resolve()))

nx = pytest.importorskip("networkx")
np = pytest.importorskip("numpy")
pytest.importorskip("scipy")


@pytest.fixture(scope="module")
def source_dir():
    root = Path(
        os.environ.get("NETWORKX_SOURCE_DIR", Path(nx.__file__).resolve().parent.parent)
    ).resolve()
    assert Path(nx.__file__).resolve().parent == root / "networkx", (
        "Tests imported a different NetworkX package; set NETWORKX_SOURCE_DIR "
        "and disable unrelated pytest plugins."
    )
    return root


@pytest.fixture(scope="module")
def legacy(source_dir):
    """Load the pinned original body, removing only dispatch registration."""
    result = subprocess.run(
        ["git", "-C", str(source_dir), "show", f"{SOURCE_COMMIT}:{SOURCE_FILE}"],
        check=True,
        capture_output=True,
    )
    assert hashlib.sha256(result.stdout).hexdigest() == SOURCE_SHA256
    tree = ast.parse(result.stdout, filename=f"{SOURCE_COMMIT}:{SOURCE_FILE}")
    functions = [
        node
        for node in tree.body
        if isinstance(node, ast.FunctionDef) and node.name == "laplacian_centrality"
    ]
    assert len(functions) == 1
    # A second registration under the same dispatch name is rejected by NX.
    # The function body and its imports are otherwise the original source.
    functions[0].decorator_list = []
    namespace = {"__name__": "pinned_networkx_laplacian"}
    exec(compile(tree, f"{SOURCE_COMMIT}:{SOURCE_FILE}", "exec"), namespace)
    return namespace["laplacian_centrality"]


def fraction_deletion_oracle(graph, *, weight="weight"):
    """Return exact (full energy, unnormalized node scores) for an undirected G.

    Build adjacency directly from edge records; sum parallel edges, and retain
    self-loops in adjacency so that they cancel in D - A. Then literally delete
    each row and column and adjust the remaining diagonal by abs(L[j][i]), as
    the pinned function does. Signed weights therefore follow that function's
    existing semantics, rather than an alternative graph-deletion definition.

    This helper handles finite rational weights. Its callers separately test
    the public function's graph-size guard and undefined normalization cases.
    """
    assert not graph.is_directed()
    nodes = list(graph)
    positions = {node: index for index, node in enumerate(nodes)}
    adjacency = [[Fraction(0) for _ in nodes] for _ in nodes]
    for left, right, data in graph.edges(data=True):
        value = Fraction(1 if weight is None else data.get(weight, 1))
        row, column = positions[left], positions[right]
        adjacency[row][column] += value
        if row != column:
            adjacency[column][row] += value
    laplacian = [
        [
            (sum(adjacency[row], Fraction(0)) if row == column else Fraction(0))
            - adjacency[row][column]
            for column in range(len(nodes))
        ]
        for row in range(len(nodes))
    ]

    def energy(matrix):
        return sum((value * value for row in matrix for value in row), Fraction(0))

    full_energy = energy(laplacian)
    scores = {}
    for removed, node in enumerate(nodes):
        retained = [index for index in range(len(nodes)) if index != removed]
        smaller = [[laplacian[row][column] for column in retained] for row in retained]
        for diagonal, original in enumerate(retained):
            smaller[diagonal][diagonal] = laplacian[original][original] - abs(
                laplacian[original][removed]
            )
        scores[node] = full_energy - energy(smaller)
    return full_energy, scores


def assert_same_float_bits(actual, expected):
    """Compare order and IEEE binary64 values, treating NaNs as equivalent."""
    assert list(actual) == list(expected)
    for node, value in actual.items():
        target = float(expected[node])
        if math.isnan(target):
            assert math.isnan(value), (node, value, target)
        else:
            assert struct.pack("!d", float(value)) == struct.pack("!d", target), (
                node,
                value,
                target,
            )


def quiet_call(function, graph, **kwargs):
    # The legacy routine emits NumPy warnings on these intentionally invalid
    # numeric boundary cases; compare its returned behavior independently.
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        warnings.simplefilter("ignore", np.exceptions.ComplexWarning)
        return function(graph, **kwargs)


def test_pinned_real_data_provenance(source_dir, legacy):
    social_source = source_dir / "networkx/generators/social.py"
    assert hashlib.sha256(social_source.read_bytes()).hexdigest() == SOCIAL_DATA_SHA256
    assert (len(nx.karate_club_graph()), nx.karate_club_graph().number_of_edges()) == (
        34,
        78,
    )
    assert (
        len(nx.les_miserables_graph()),
        nx.les_miserables_graph().number_of_edges(),
    ) == (77, 254)


@pytest.fixture(scope="module", params=["karate", "les_miserables"])
def real_graph(request):
    factory = {
        "karate": nx.karate_club_graph,
        "les_miserables": nx.les_miserables_graph,
    }[request.param]
    return factory()


@pytest.fixture(scope="module", params=["weight", None], ids=["weighted", "unit"])
def real_reference(real_graph, request):
    weight = request.param
    energy, raw = fraction_deletion_oracle(real_graph, weight=weight)
    assert energy > 0
    assert energy.denominator == 1 and energy < 2**53
    assert all(value.denominator == 1 and abs(value) < 2**53 for value in raw.values())
    return real_graph, weight, energy, raw


@pytest.mark.parametrize("normalized", [False, True], ids=["raw", "normalized"])
def test_real_graphs_match_exact_deletion_bitwise(real_reference, legacy, normalized):
    graph, weight, energy, raw = real_reference
    expected = {
        node: float(value / energy if normalized else value) for node, value in raw.items()
    }
    for implementation in [legacy, nx.laplacian_centrality]:
        actual = implementation(graph, normalized=normalized, weight=weight)
        assert_same_float_bits(actual, expected)


@pytest.mark.parametrize("normalized", [False, True], ids=["raw", "normalized"])
def test_real_graph_subset_order_and_empty_requests(real_reference, legacy, normalized):
    graph, weight, energy, raw = real_reference
    nodes = list(graph)
    for requested in [nodes[::-1], [nodes[-1], nodes[0], nodes[len(nodes) // 2]], []]:
        expected = {
            node: float(raw[node] / energy if normalized else raw[node])
            for node in requested
        }
        for implementation in [legacy, nx.laplacian_centrality]:
            actual = implementation(
                graph, normalized=normalized, weight=weight, nodelist=requested
            )
            assert_same_float_bits(actual, expected)


def semantic_graphs():
    """Small constructed boundary cases; not benchmark or real-world data."""
    signed = nx.Graph()
    signed.add_weighted_edges_from([(0, 1, 3), (1, 2, -2), (2, 3, 5), (3, 0, -1)])
    signed.add_node("isolated")
    yield "signed", signed
    negative = nx.Graph()
    negative.add_weighted_edges_from([(0, 1, -3), (1, 2, -2), (2, 3, -4)])
    yield "negative", negative
    parallel = nx.MultiGraph()
    parallel.add_weighted_edges_from(
        [(0, 1, 5), (0, 1, -7), (1, 2, 3), (2, 0, 1), (2, 2, 11), (2, 2, -4)]
    )
    yield "parallel_and_loops", parallel
    cancelled = nx.MultiGraph()
    cancelled.add_weighted_edges_from([(0, 1, 7), (0, 1, -7), (1, 2, 4), (2, 3, 0)])
    yield "cancelled_parallel_and_zero", cancelled
    loops = nx.Graph()
    loops.add_weighted_edges_from([(0, 0, 50), (0, 1, 2), (1, 1, -7), (1, 2, 3)])
    yield "self_loops", loops
    custom = nx.Graph()
    custom.add_edge("a", "b", weight=19, strength=2)
    custom.add_edge("b", "c", weight=-4, strength=3)
    custom.add_edge("c", "a", strength=5)
    custom.add_edge("c", "d", weight=7)
    yield "custom_and_missing_attributes", custom
    binary = nx.Graph()
    binary.add_weighted_edges_from([(0, 1, 0.125), (1, 2, -0.25), (2, 0, 0.5)])
    yield "binary_rationals", binary


@pytest.mark.parametrize(
    "case,graph",
    list(semantic_graphs()),
    ids=lambda value: value if isinstance(value, str) else None,
)
@pytest.mark.parametrize("weight", ["weight", "strength", None])
@pytest.mark.parametrize("normalized", [False, True])
def test_exact_semantic_cases(case, graph, weight, normalized, legacy):
    energy, raw = fraction_deletion_oracle(graph, weight=weight)
    assert graph.size(weight=weight) != 0 and energy > 0
    requested = list(graph)[::-1]
    expected = {
        node: float(raw[node] / energy if normalized else raw[node]) for node in requested
    }
    for implementation in [legacy, nx.laplacian_centrality]:
        actual = implementation(
            graph, normalized=normalized, weight=weight, nodelist=requested
        )
        assert_same_float_bits(actual, expected)


@pytest.mark.parametrize("normalized", [False, True])
def test_nonbinary_float_weights_against_fraction_oracle(legacy, normalized):
    graph = nx.Graph()
    graph.add_weighted_edges_from([(0, 1, 0.1), (1, 2, -0.2), (2, 0, 0.7), (2, 3, 1.3)])
    energy, raw = fraction_deletion_oracle(graph)
    expected = {
        node: float(value / energy if normalized else value)
        for node, value in raw.items()
    }
    # Algebraic equality over exact rationals does not promise identical
    # floating-point rounding after the order of operations changes.
    for implementation in [legacy, nx.laplacian_centrality]:
        actual = implementation(graph, normalized=normalized)
        assert actual == pytest.approx(expected, rel=1e-12, abs=1e-12)


def test_cancellation_breaker_documents_float_difference(legacy):
    # A numerical-conditioning regression, not performance-corpus data.
    # Subtracting two enormous full energies loses the weak component's
    # contribution in the original routine. The exact real identity therefore
    # does not imply universal agreement with its floating-point evaluation.
    graph = nx.Graph()
    graph.add_weighted_edges_from([(0, 1, 1), (2, 3, 1e100)])
    _, exact = fraction_deletion_oracle(graph)
    original = legacy(graph, normalized=False)
    candidate = nx.laplacian_centrality(graph, normalized=False)
    for weak_node in [0, 1]:
        assert exact[weak_node] == Fraction(4)
        assert original[weak_node] == 0.0
        assert candidate[weak_node] == float(exact[weak_node])


@pytest.mark.parametrize("normalized", [False, True])
@pytest.mark.parametrize("value", [math.nan, math.inf, -math.inf, 1 + 2j])
def test_nonfinite_and_complex_match_pinned_dense_semantics(legacy, normalized, value):
    graph = nx.Graph()
    graph.add_weighted_edges_from([(0, 1, value), (1, 2, 2), (2, 0, 3)])
    expected = quiet_call(legacy, graph, normalized=normalized)
    actual = quiet_call(nx.laplacian_centrality, graph, normalized=normalized)
    assert_same_float_bits(actual, expected)


@pytest.mark.parametrize("normalized", [False, True])
@pytest.mark.parametrize("weight", [2**31, 2**32 + 1, 2**40, 2**62, -(2**62)])
def test_integer_overflow_retains_pinned_numeric_behavior(legacy, normalized, weight):
    graph = nx.Graph()
    graph.add_weighted_edges_from([(0, 1, weight), (1, 2, weight + 1), (2, 0, 3)])
    # NumPy's fixed-width integer overflow is existing public behavior here.
    # These cases compare that behavior; they are not exact-arithmetic claims.
    expected = quiet_call(legacy, graph, normalized=normalized)
    actual = quiet_call(nx.laplacian_centrality, graph, normalized=normalized)
    assert_same_float_bits(actual, expected)


@pytest.mark.parametrize("normalized", [False, True])
def test_signed_float_overflow_falls_back_to_dense(legacy, normalized):
    graph = nx.complete_graph(3)
    nx.set_edge_attributes(graph, -math.sqrt(np.finfo(float).max / 19), "weight")
    expected = quiet_call(legacy, graph, normalized=normalized)
    assert all(value == -math.inf for value in expected.values())
    actual = quiet_call(nx.laplacian_centrality, graph, normalized=normalized)
    assert_same_float_bits(actual, expected)


@pytest.mark.parametrize("normalized", [False, True])
@pytest.mark.parametrize("weight", [1e-162, -1e-162])
def test_subnormal_squaring_retains_pinned_numeric_behavior(legacy, normalized, weight):
    graph = nx.complete_graph(3)
    nx.set_edge_attributes(graph, weight, "weight")
    expected = quiet_call(legacy, graph, normalized=normalized)
    actual = quiet_call(nx.laplacian_centrality, graph, normalized=normalized)
    assert_same_float_bits(actual, expected)


@pytest.mark.parametrize("normalized", [False, True])
@pytest.mark.parametrize("node_count", [1, 3])
def test_pure_self_loops_retain_zero_energy_behavior(legacy, normalized, node_count):
    graph = nx.empty_graph(node_count)
    graph.add_weighted_edges_from((node, node, 2) for node in graph)
    expected = quiet_call(legacy, graph, normalized=normalized)
    actual = quiet_call(nx.laplacian_centrality, graph, normalized=normalized)
    assert_same_float_bits(actual, expected)


@pytest.mark.parametrize("normalized", [False, True])
@pytest.mark.parametrize("kind", ["empty_edges", "zero_weight", "signed_cancellation"])
def test_zero_size_guard_precedes_nodelist_validation(legacy, normalized, kind):
    graph = nx.empty_graph(3)
    if kind == "zero_weight":
        graph.add_edge(0, 1, weight=0)
    elif kind == "signed_cancellation":
        graph.add_weighted_edges_from([(0, 1, 2), (1, 2, -2)])
    assert graph.size(weight="weight") == 0
    for implementation in [legacy, nx.laplacian_centrality]:
        if normalized:
            with pytest.raises(ZeroDivisionError, match="zero full energy"):
                implementation(graph, normalized=True, nodelist=["missing", "missing"])
        else:
            actual = implementation(graph, normalized=False, nodelist=[0])
            assert actual == {0: 0, 1: 0, 2: 0}
            assert all(type(value) is int for value in actual.values())


@pytest.mark.parametrize("normalized", [False, True])
def test_null_graph_exception_is_unchanged(legacy, normalized):
    for implementation in [legacy, nx.laplacian_centrality]:
        with pytest.raises(nx.NetworkXPointlessConcept, match="null graph"):
            implementation(nx.Graph(), normalized=normalized)


@pytest.mark.parametrize("requested", [[0, 0], [0, "missing"], ["missing"]])
def test_invalid_nodelist_exception_is_unchanged(legacy, requested):
    graph = nx.path_graph(3)
    for implementation in [legacy, nx.laplacian_centrality]:
        with pytest.raises(nx.NetworkXError, match="duplicate nodes or nodes not in G"):
            implementation(graph, nodelist=requested)
