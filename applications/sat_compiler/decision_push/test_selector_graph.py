"""Independent actual-graph replay of the compact selector continuation.

This supplements the Lean full-port tensor theorem. It is not a proof of this
Python allocator or a general efficient partition algorithm.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import sys

APP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(APP / 'forcing_push'))
from signed_graph import GraphBuilder, WeightedGraph, exact_reference_partition


def unary(builder, a, b):
    u, v, r, s = builder.vertices(4)
    builder.add_edge(u, r, a)
    builder.add_edge(r, s, b)
    builder.add_edge(s, v, 1)
    builder.boundaries.append((u, v))
    return (u, v)


def selector_graph(s, t, a, b):
    assert len(s) == len(t)
    g = GraphBuilder()
    anchor = unary(g, a, b)
    left, right = g.eq2()
    outputs = []
    # Reverse recurrence creates the first bit last, then reverse the leaves.
    for _ in reversed(s):
        new_left, next_left, x, y = g.eq4()
        g.connect(next_left, left)
        left = new_left
        outputs.append((x, y))
    outputs.reverse()
    g.connect(anchor[0], left)
    g.connect(anchor[1], right)
    external = []
    for si, ti, pair in zip(s, t, outputs):
        if si == ti:
            cap = g.eq2()
            g.connect(pair[0], cap[0])
            g.connect(pair[1], cap[1])
            external.extend(unary(g, 0 if si else 1, 1 if si else 0))
        else:
            for source_port in pair:
                wire = g.negation() if si else g.eq2()
                g.connect(source_port, wire[0])
                external.append(wire[1])
    return g, tuple(external)


def induced(graph, deleted):
    kept = [x for x in range(graph.vertex_count) if x not in deleted]
    new = {old: i for i, old in enumerate(kept)}
    return WeightedGraph(len(kept), tuple((new[u], new[v], w)
        for u, v, w in graph.edges if u in new and v in new))


def interface_check(g, external):
    flat = [v for block in g.blocks for v in block]
    assert sorted(flat) == list(range(g.vertex_count))
    ports = [p for block in g.boundaries for p in block]
    endpoints = [v for u, v, c in g.wires for v in (u, v)]
    assert len(endpoints) == len(set(endpoints))
    assert set(endpoints).isdisjoint(external)
    assert sorted(ports) == sorted(endpoints + list(external))
    owner = {v: i for i, block in enumerate(g.blocks) for v in block}
    assert all(owner[u] == owner[v] for u, v in g.base_weights)


def run():
    cases = [
        ((), (), Fraction(2), Fraction(-1)),
        ((False,), (False,), Fraction(2), Fraction(-1)),
        ((False,), (True,), Fraction(2), Fraction(-1)),
        ((True,), (False,), Fraction(0), Fraction(3, 2)),
        ((False, True), (True, False), Fraction(1, 3), Fraction(-7, 4)),
        ((False, True), (False, False), Fraction(2), Fraction(-1)),
        ((True, False), (True, False), Fraction(1), Fraction(-1)),
    ]
    rows = []
    for s, t, a, b in cases:
        g, external = selector_graph(s, t, a, b)
        interface_check(g, external)
        total_states = 0
        checks = 0
        sphysical = tuple(v for bit in s for v in (bit, bit))
        tphysical = tuple(v for bit in t for v in (bit, bit))
        for bits in product((False, True), repeat=len(external)):
            deleted = {v for v, delete in zip(external, bits) if delete}
            value, states = exact_reference_partition(induced(g.freeze(), deleted), state_limit=20000)
            expected = (a if bits == sphysical else 0) + (b if bits == tphysical else 0)
            assert value == expected, (s, t, bits, value, expected)
            checks += 1
            total_states += states
        assert len(g.blocks) == 3*len(s)+2
        assert g.vertex_count <= 12*len(s)+6
        rows.append(dict(s=list(s),t=list(t),a=str(a),b=str(b),vertices=g.vertex_count,
                         local_cells=len(g.blocks),physical_boundary_checks=checks,
                         total_reference_states=total_states))
    result = {'status':'PASS','scope':'finite actual-graph replay; not a universal Python or runtime proof',
              'cases':rows,'total_physical_boundary_checks':sum(r['physical_boundary_checks'] for r in rows)}
    print(json.dumps(result,indent=2))

if __name__ == '__main__': run()
