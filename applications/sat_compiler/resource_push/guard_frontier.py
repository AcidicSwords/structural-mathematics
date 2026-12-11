"""Source-bound guards and certified resource-remapping frontier.

The producer uses only source scans, finite guard comparisons, and augmenting
paths.  The reader reconstructs every actual prefix and every generated edge
from the source.  Every discarded candidate has a *direct* certificate to a
retained candidate; no transitivity of the primitive comparator is assumed.

The protected conclusion is existence of a source model.  Counts and arbitrary
exterior goals are deliberately outside this interface.  All work is charged
to the actually acquired states; no polynomial frontier-width claim is made.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from itertools import combinations
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'matching_extension/theory'))
sys.path.insert(0, str(HERE.parent / 'matching_extension/compiler'))
from modulator import parse_blocks
from symbolic_matching import acquire_symbolic, verify_interface, fixed_resources
from acquired_matching import acquire, read_certificate, solve_matching, satisfies
from source_binding import source_digest


def source_hash(formula):
    return source_digest(formula)


def charge(operations, name, amount=1):
    if operations is not None:
        operations[name] = operations.get(name, 0) + amount


@dataclass(frozen=True)
class SourceFrame:
    formula: tuple[tuple[int, ...], ...]
    source_sha256: str
    blocks: tuple[tuple[int, ...], ...]
    edges: frozenset[tuple[int, int]]
    atoms: tuple[int, ...]
    pins: tuple[int, ...]
    resources: tuple[tuple[int, ...], ...]
    pin_coverage: tuple[int, ...]
    pin_neighbors: tuple[int, ...]
    # Every owned exterior source atom appears once, including candidates whose
    # guards will later be redundant.  Entries are (block, resource, atom, mask).
    candidates: tuple[tuple[int, int, int, int], ...]


@dataclass(frozen=True, order=True)
class GuardState:
    covered: int
    future_blocked: int
    # Sparse (block, resource, inclusion-minimal guard family) entries.
    cells: tuple[tuple[int, int, tuple[int, ...]], ...]


@dataclass(frozen=True)
class PrefixWitness:
    selected: int
    # Complete actual live candidate list, with remaining guards; not merely
    # one representative per minimal guard.  This is independently source read.
    candidates: tuple[tuple[int, int, int, int], ...]


@dataclass(frozen=True)
class GuardWitness:
    block: int
    source_guard: int
    target_guard: int
    source_atom: int
    target_atom: int


@dataclass(frozen=True)
class MatchedResource:
    kind: str                         # 'resource' or 'reservation'
    left: int
    right: int
    guards: tuple[GuardWitness, ...]
    reservation_atom: int | None = None


@dataclass(frozen=True)
class Domination:
    target: GuardState
    matching: tuple[MatchedResource, ...]


@dataclass(frozen=True)
class Transition:
    parent: GuardState
    take: bool
    target: GuardState
    representative: PrefixWitness


@dataclass
class ResourceAutomaton:
    frame: SourceFrame
    layers: tuple[dict[GuardState, PrefixWitness], ...]
    transitions: tuple[tuple[Transition, ...], ...]
    dominators: tuple[dict[GuardState, Domination], ...]
    operations: dict[str, int] = field(default_factory=dict)


@dataclass
class TerminalEvaluation:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)


@dataclass
class ResourceResult:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)


def acquire_frame(formula, pins=None, resources=None):
    """Certify a source frame; custom pins need not be a greedy P3 packing.

    The executable sufficient condition is checked directly: after deleting
    the supplied distinct sorted source pins, exclusion components are cliques.
    With no supplied pins the existing certified greedy acquisition is used.
    """
    parsed = parse_blocks(formula)
    if parsed is None:
        raise ValueError('Expected disjoint positive blocks and negative loopless edges.')
    f, blocks, edges, atoms = parsed
    if pins is None:
        interface, reason = acquire_symbolic(f)
        if interface is None:
            raise ValueError(reason)
        pins = interface.deleted
    pins = tuple(pins)
    if (any(type(v) is not int for v in pins) or tuple(sorted(set(pins))) != pins
            or not set(pins) <= set(atoms)):
        raise ValueError('Pins must be distinct sorted source atoms.')
    expected_resources = fixed_resources(atoms, edges, pins)
    resources = expected_resources if resources is None else tuple(tuple(q) for q in resources)
    if resources != expected_resources:
        raise ValueError('Resources must partition all exterior exclusion components.')
    if any(tuple(sorted(pair)) not in edges for q in resources for pair in combinations(q, 2)):
        raise ValueError('The exterior exclusion graph is not a union of cliques.')
    pindex = {v: i for i, v in enumerate(pins)}
    resource_of = {v: q for q, members in enumerate(resources) for v in members}
    adjacency = {v: set() for v in atoms}
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    coverage = [0] * len(pins)
    candidates = []
    for b, block in enumerate(blocks):
        for v in block:
            if v in pindex:
                coverage[pindex[v]] = 1 << b
            else:
                guard = sum(1 << pindex[p] for p in adjacency[v] if p in pindex)
                candidates.append((b, resource_of[v], v, guard))
    neighbors = tuple(sum(1 << pindex[p] for p in adjacency[v] if p in pindex) for v in pins)
    return SourceFrame(f, source_hash(f), blocks, edges, atoms, pins, resources,
                       tuple(coverage), neighbors, tuple(sorted(candidates)))


def verify_frame(frame):
    try:
        return (isinstance(frame, SourceFrame) and frame.source_sha256 == source_hash(frame.formula)
                and frame == acquire_frame(frame.formula, frame.pins, frame.resources))
    except (TypeError, ValueError, AttributeError, KeyError, IndexError):
        return False


def minimal_guards(guards, operations=None):
    kept = []
    for guard in sorted(set(guards), key=lambda x: (x.bit_count(), x)):
        redundant = False
        for other in kept:
            charge(operations, 'guard_minimality_checks')
            if other & ~guard == 0:
                redundant = True
                break
        if not redundant:
            kept.append(guard)
    return tuple(sorted(kept))


def cells_from_candidates(candidates, operations=None):
    grouped = {}
    for b, q, _, guard in candidates:
        grouped.setdefault((b, q), []).append(guard)
    return tuple((b, q, minimal_guards(guards, operations))
                 for (b, q), guards in sorted(grouped.items()))


def source_prefix(frame, index, selected, operations=None):
    """Independent, complete source semantics for one actual safe prefix."""
    if (type(index) is not int or not 0 <= index <= len(frame.pins)
            or type(selected) is not int or not 0 <= selected < 1 << index):
        raise ValueError('Invalid actual prefix.')
    remaining = ((1 << len(frame.pins)) - 1) ^ ((1 << index) - 1)
    covered = blocked = 0
    for i in range(index):
        if selected & (1 << i):
            if selected & frame.pin_neighbors[i]:
                raise ValueError('The selected prefix has a source exclusion conflict.')
            covered |= frame.pin_coverage[i]
            blocked |= frame.pin_neighbors[i]
    candidates = []
    for b, q, v, guard in frame.candidates:
        charge(operations, 'source_candidate_reads')
        if not covered & (1 << b) and not guard & selected:
            candidates.append((b, q, v, guard & remaining))
    witness = PrefixWitness(selected, tuple(candidates))
    return GuardState(covered, blocked & remaining,
                      cells_from_candidates(witness.candidates, operations)), witness


def transition_options(frame, index, state, witness, operations=None):
    """Use the local skip/take guard recurrence, retaining all source candidates."""
    bit = 1 << index
    remaining = ((1 << len(frame.pins)) - 1) ^ ((1 << (index + 1)) - 1)
    for take in (False, True):
        if take and state.future_blocked & bit:
            continue
        covered = state.covered | (frame.pin_coverage[index] if take else 0)
        blocked = state.future_blocked | (frame.pin_neighbors[index] if take else 0)
        cells = []
        for b, q, guards in state.cells:
            if covered & (1 << b):
                continue
            following = minimal_guards((g & remaining for g in guards if not take or not g & bit),
                                       operations)
            if following:
                cells.append((b, q, following))
        candidates = []
        for b, q, v, guard in witness.candidates:
            charge(operations, 'transition_candidate_reads')
            if not covered & (1 << b) and (not take or not guard & bit):
                candidates.append((b, q, v, guard & remaining))
        target = GuardState(covered, blocked & remaining, tuple(cells))
        rep = PrefixWitness(witness.selected | (bit if take else 0), tuple(candidates))
        yield Transition(state, take, target, rep)


def cell_map(state):
    return {(b, q): guards for b, q, guards in state.cells}


def candidate_atom(witness, block, resource, guard):
    return next(v for b, q, v, g in witness.candidates
                if (b, q, g) == (block, resource, guard))


def left_domain(frame, first, second):
    common = tuple(b for b in range(len(frame.blocks))
                   if not (first.covered | second.covered) & (1 << b))
    common_set = set(common)
    active = sorted({q for b, q, _ in first.cells if b in common_set})
    reserved = tuple(b for b in range(len(frame.blocks))
                     if first.covered & (1 << b) and not second.covered & (1 << b))
    return common, tuple(('resource', q) for q in active) + tuple(('reservation', b) for b in reserved)


def compatible_edge(common, label, right, first_cells, second_cells, first_rep, second_rep,
                    operations=None, obligations=None, first_atoms=None, second_atoms=None):
    kind, left = label
    def atom(witness, index, b, q, guard):
        return candidate_atom(witness, b, q, guard) if index is None else index[b, q, guard]
    if kind == 'reservation':
        if 0 not in second_cells.get((left, right), ()):
            return None
        return MatchedResource(kind, left, right, (), atom(second_rep, second_atoms, left, right, 0))
    witnesses = []
    if obligations is None:
        obligations = tuple((b, guard) for b in common for guard in first_cells.get((b, left), ()))
    for b, guard in obligations:
        chosen = None
        for other in second_cells.get((b, right), ()):
            charge(operations, 'guard_subset_checks')
            if other & ~guard == 0:
                chosen = other
                break
        if chosen is None:
            return None
        witnesses.append(GuardWitness(b, guard, chosen,
            atom(first_rep, first_atoms, b, left, guard), atom(second_rep, second_atoms, b, right, chosen)))
    return MatchedResource(kind, left, right, tuple(witnesses))


def acquire_domination(frame, first, first_rep, second, second_rep, operations=None):
    """Find the covering injection by finite bipartite augmenting paths."""
    charge(operations, 'dominance_comparisons')
    if second.future_blocked & ~first.future_blocked:
        return None
    common, left = left_domain(frame, first, second)
    if len(left) > len(frame.resources):
        return None
    first_cells, second_cells = cell_map(first), cell_map(second)
    first_atoms, second_atoms, second_rows, obligations = {}, {}, {}, {}
    for b, q, v, guard in first_rep.candidates:
        first_atoms.setdefault((b, q, guard), v)
    for b, q, v, guard in second_rep.candidates:
        second_atoms.setdefault((b, q, guard), v)
    for b, q, _ in second.cells:
        second_rows.setdefault(b, []).append(q)
    common_set = set(common)
    for b, q, guards in first.cells:
        if b in common_set:
            obligations.setdefault(q, []).extend((b, guard) for guard in guards)
    if first == second:
        matching = []
        for label in left:
            charge(operations, 'compatibility_pairs')
            proof = compatible_edge(common, label, label[1], first_cells, second_cells,
                first_rep, second_rep, operations, obligations[label[1]], first_atoms, second_atoms)
            if proof is None:
                raise AssertionError('Identity refinement failed on source guards.')
            matching.append(proof)
            charge(operations, 'compatibility_edges')
        charge(operations, 'successful_dominations')
        return Domination(second, tuple(matching))
    graph = {}
    proofs = {}
    for label in left:
        graph[label] = []
        # Every nonreservation left resource has an actual common-row guard.
        # A compatible target must occur in each such row; using one sparsest
        # source row omits only edges already disproved by empty target cells.
        required = obligations[label[1]] if label[0] == 'resource' else None
        pivot = min((b for b, _ in required), key=lambda b: len(second_rows.get(b, ()))) if required else label[1]
        for right in second_rows.get(pivot, ()):
            charge(operations, 'compatibility_pairs')
            proof = compatible_edge(common, label, right, first_cells, second_cells,
                                    first_rep, second_rep, operations, required, first_atoms, second_atoms)
            if proof is not None:
                graph[label].append(right)
                proofs[label, right] = proof
                charge(operations, 'compatibility_edges')
        if not graph[label]:
            return None
    left_match, right_match = {}, {}
    for start in left:
        queue, seen, predecessor = deque([start]), {start}, {}
        free = None
        while queue and free is None:
            label = queue.popleft()
            for right in graph[label]:
                charge(operations, 'remapping_matching_edge_scans')
                if right in predecessor:
                    continue
                predecessor[right] = label
                if right not in right_match:
                    free = right
                    break
                following = right_match[right]
                if following not in seen:
                    seen.add(following)
                    queue.append(following)
        if free is None:
            return None
        right = free
        while True:
            label = predecessor[right]
            previous = left_match.get(label)
            left_match[label] = right
            right_match[right] = label
            if previous is None:
                break
            right = previous
    charge(operations, 'successful_dominations')
    return Domination(second, tuple(proofs[label, left_match[label]] for label in left))


def _verify_domination(frame, first, first_rep, second, second_rep, certificate):
    if (not isinstance(certificate, Domination) or certificate.target != second
            or second.future_blocked & ~first.future_blocked):
        return False
    common, left = left_domain(frame, first, second)
    matching = certificate.matching
    if (not isinstance(matching, tuple) or len(matching) != len(left)
            or any(not isinstance(edge, MatchedResource) for edge in matching)
            or tuple((edge.kind, edge.left) for edge in matching) != left
            or any(type(edge.left) is not int or type(edge.right) is not int
                   or not 0 <= edge.right < len(frame.resources) for edge in matching)
            or len({edge.right for edge in matching}) != len(matching)):
        return False
    a, b = cell_map(first), cell_map(second)
    actual_a = set(first_rep.candidates)
    actual_b = set(second_rep.candidates)
    for edge in matching:
        if edge.kind == 'reservation':
            if (edge.guards != () or type(edge.reservation_atom) is not int
                    or 0 not in b.get((edge.left, edge.right), ())
                    or (edge.left, edge.right, edge.reservation_atom, 0) not in actual_b):
                return False
        else:
            expected = tuple((row, guard) for row in common for guard in a.get((row, edge.left), ()))
            if (edge.reservation_atom is not None or not isinstance(edge.guards, tuple)
                    or any(not isinstance(g, GuardWitness) for g in edge.guards)
                    or tuple((g.block, g.source_guard) for g in edge.guards) != expected):
                return False
            for g in edge.guards:
                if (any(type(x) is not int for x in (g.block, g.source_guard, g.target_guard,
                                                    g.source_atom, g.target_atom))
                        or g.target_guard not in b.get((g.block, edge.right), ())
                        or g.target_guard & ~g.source_guard
                        or (g.block, edge.left, g.source_atom, g.source_guard) not in actual_a
                        or (g.block, edge.right, g.target_atom, g.target_guard) not in actual_b):
                    return False
    return True


def verify_domination(frame, index, first, first_rep, second, second_rep, certificate):
    try:
        return (verify_frame(frame)
                and source_prefix(frame, index, first_rep.selected) == (first, first_rep)
                and source_prefix(frame, index, second_rep.selected) == (second, second_rep)
                and _verify_domination(frame, first, first_rep, second, second_rep, certificate))
    except (TypeError, ValueError, AttributeError, KeyError, IndexError, StopIteration):
        return False


def prune_candidates(frame, candidates, operations):
    """Maintain direct-to-kept certificates even when primitive tests do not compose.

    A kept target is removed only after every candidate currently mapped to it
    has acquired its own direct certificate to the new target.  Pair results
    are cached within this layer, so at most C**2 comparisons are acquired.
    """
    kept, mapping, groups, cache = {}, {}, {}, {}

    def compare(first, second):
        pair = first, second
        if pair not in cache:
            cache[pair] = acquire_domination(frame, first, candidates[first],
                                            second, candidates[second], operations)
        return cache[pair]

    for state, representative in candidates.items():
        certificate = next((c for target in kept if (c := compare(state, target)) is not None), None)
        if certificate is not None:
            mapping[state] = certificate
            groups[certificate.target].append(state)
            continue
        previous = tuple(kept)
        kept[state] = representative
        identity = compare(state, state)
        if identity is None:
            raise AssertionError('Source-derived guard simulation must be reflexive.')
        mapping[state] = identity
        groups[state] = [state]
        for old in previous:
            group = groups[old]
            replacements = {s: compare(s, state) for s in group}
            if all(proof is not None for proof in replacements.values()):
                mapping.update(replacements)
                groups[state].extend(group)
                del groups[old]
                del kept[old]
    return kept, mapping


def acquire_frontier(frame):
    if not verify_frame(frame):
        raise ValueError('The source frame did not verify.')
    ops = {name: 0 for name in (
        'transitions', 'candidate_states', 'dominance_comparisons', 'guard_subset_checks',
        'guard_minimality_checks', 'compatibility_pairs', 'compatibility_edges',
        'remapping_matching_edge_scans', 'successful_dominations', 'source_candidate_reads',
        'transition_candidate_reads', 'equality_merges')}
    state, representative = source_prefix(frame, 0, 0, ops)
    layer = {state: representative}
    layers, all_edges, maps = [layer], [], []
    ops.update(retained_states=1, maximum_width=1, pins=len(frame.pins),
               maximum_guard_entries=sum(len(gs) for _, _, gs in state.cells))
    for index in range(len(frame.pins)):
        candidates, edges = {}, []
        for state, representative in layer.items():
            for edge in transition_options(frame, index, state, representative, ops):
                edges.append(edge)
                if edge.target in candidates:
                    ops['equality_merges'] += 1
                candidates.setdefault(edge.target, edge.representative)
                ops['maximum_guard_entries'] = max(ops['maximum_guard_entries'],
                    sum(len(gs) for _, _, gs in edge.target.cells))
        ops['transitions'] += len(edges)
        ops['candidate_states'] += len(candidates)
        layer, mapping = prune_candidates(frame, candidates, ops)
        layers.append(layer)
        all_edges.append(tuple(edges))
        maps.append(mapping)
        ops['retained_states'] += len(layer)
        ops['maximum_width'] = max(ops['maximum_width'], len(layer))
    return ResourceAutomaton(frame, tuple(layers), tuple(all_edges), tuple(maps), ops)


def verify_frontier(automaton):
    """Check full transition coverage and every direct replacement from raw source."""
    try:
        if not isinstance(automaton, ResourceAutomaton) or not verify_frame(automaton.frame):
            return False
        frame = automaton.frame
        if (len(automaton.layers) != len(frame.pins) + 1
                or len(automaton.transitions) != len(frame.pins)
                or len(automaton.dominators) != len(frame.pins)):
            return False
        initial, rep = source_prefix(frame, 0, 0)
        if automaton.layers[0] != {initial: rep}:
            return False
        for index, layer in enumerate(automaton.layers):
            if not isinstance(layer, dict) or not layer:
                return False
            for state, representative in layer.items():
                if (not isinstance(state, GuardState) or not isinstance(representative, PrefixWitness)
                        or source_prefix(frame, index, representative.selected) != (state, representative)):
                    return False
            if index == len(frame.pins):
                continue
            # Independent source acquisition, rather than producer transition code.
            expected_edges, candidates = [], {}
            for state, representative in layer.items():
                for take in (False, True):
                    selected = representative.selected | ((1 << index) if take else 0)
                    try:
                        target, witness = source_prefix(frame, index + 1, selected)
                    except ValueError:
                        continue
                    edge = Transition(state, take, target, witness)
                    expected_edges.append(edge)
                    candidates.setdefault(target, witness)
            if tuple(expected_edges) != automaton.transitions[index]:
                return False
            following, mapping = automaton.layers[index + 1], automaton.dominators[index]
            if (not isinstance(following, dict) or not isinstance(mapping, dict)
                    or set(mapping) != set(candidates) or not set(following) <= set(candidates)
                    or any(representative != candidates[state] for state, representative in following.items())):
                return False
            for state, certificate in mapping.items():
                if (not isinstance(certificate, Domination) or certificate.target not in following
                        or not _verify_domination(frame, state, candidates[state], certificate.target,
                                                  following[certificate.target], certificate)):
                    return False
        return True
    except (TypeError, ValueError, AttributeError, KeyError, IndexError, StopIteration):
        return False


def terminal_residual(frame, state, representative):
    rows = {b: [] for b in range(len(frame.blocks)) if not state.covered & (1 << b)}
    for b, q, guards in state.cells:
        if guards != (0,):
            raise ValueError('A terminal guard contains a remaining pin.')
        rows[b].append(candidate_atom(representative, b, q, 0))
    eligible = {v for row in rows.values() for v in row}
    return tuple(tuple(row) for row in rows.values()) + tuple(
        (-a, -b) for a, b in sorted(frame.edges) if a in eligible and b in eligible)


def evaluate_terminal(frame, state, representative):
    residual = terminal_residual(frame, state, representative)
    outcome = solve_matching(residual)
    if outcome.status not in ('sat', 'unsat'):
        raise AssertionError('A checked exterior clique frame gives a matching instance.')
    values = {}
    if outcome.status == 'sat':
        selected = {v for i, v in enumerate(frame.pins) if representative.selected & (1 << i)}
        values = {v: v in selected or outcome.values.get(v, False) for v in frame.atoms}
        if not satisfies(frame.formula, values):
            raise AssertionError('The terminal source reconstruction failed.')
    return TerminalEvaluation(outcome.status, values,
                              {'source_sha256': frame.source_sha256, 'matching': outcome.certificate},
                              outcome.operations)


def verify_terminal(frame, state, representative, outcome):
    try:
        if (not isinstance(outcome, TerminalEvaluation) or outcome.status not in ('sat', 'unsat')
                or outcome.certificate.get('source_sha256') != frame.source_sha256
                or source_prefix(frame, len(frame.pins), representative.selected) != (state, representative)):
            return False
        residual = terminal_residual(frame, state, representative)
        acquired, _ = acquire(residual)
        if acquired is None:
            return False
        cert = outcome.certificate['matching']
        if not isinstance(cert, dict):
            return False
        if cert.get('kind') == 'matching':
            if set(cert) != {'kind', 'picks'} or any(type(v) is not int for v in cert['picks']):
                return False
        elif cert.get('kind') == 'hall':
            if (set(cert) != {'kind', 'demand', 'neighbors'}
                    or any(type(v) is not int for v in cert['demand'] + cert['neighbors'])):
                return False
        else:
            return False
        checked = read_certificate(acquired, cert)
        if checked.status != outcome.status or checked.certificate != cert:
            return False
        if outcome.status == 'unsat':
            return outcome.values == {}
        selected = {v for i, v in enumerate(frame.pins) if representative.selected & (1 << i)}
        values = {v: v in selected or checked.values.get(v, False) for v in frame.atoms}
        return (outcome.values == values and all(type(v) is bool for v in outcome.values.values())
                and satisfies(frame.formula, values))
    except (TypeError, ValueError, AttributeError, KeyError, IndexError, StopIteration):
        return False


def solve_frame(frame, initial_probe=True):
    # An actual all-false pin assignment can certify SAT before any frontier
    # acquisition.  Its failure is merely one rejected assignment, never UNSAT.
    probe = None
    if initial_probe:
        if not verify_frame(frame):
            raise ValueError('The source frame did not verify.')
        zero, rep = source_prefix(frame, len(frame.pins), 0)
        probe = evaluate_terminal(frame, zero, rep)
        if probe.status == 'sat':
            operations = {name: 0 for name in (
                'transitions', 'candidate_states', 'dominance_comparisons', 'guard_subset_checks',
                'guard_minimality_checks', 'compatibility_pairs', 'compatibility_edges',
                'remapping_matching_edge_scans', 'successful_dominations', 'transition_candidate_reads',
                'equality_merges', 'retained_states', 'maximum_width', 'maximum_guard_entries')}
            operations.update(pins=len(frame.pins), source_candidate_reads=len(frame.candidates),
                matching_calls=1, initial_matching_probes=1,
                terminal_matching_edge_scans=probe.operations['matching_edge_scans'])
            return ResourceResult('sat', probe.values,
                {'kind': 'zero-pin-witness', 'frame': frame, 'outcome': probe}, operations)
    automaton = acquire_frontier(frame)
    outcomes = []
    scans = 0 if probe is None else probe.operations['matching_edge_scans']
    probes = int(probe is not None)
    for state, representative in automaton.layers[-1].items():
        outcome = evaluate_terminal(frame, state, representative)
        outcomes.append((state, outcome))
        scans += outcome.operations['matching_edge_scans']
        if outcome.status == 'sat':
            return ResourceResult('sat', outcome.values,
                {'kind': 'frontier', 'automaton': automaton, 'outcomes': tuple(outcomes), 'initial_probe': probe},
                dict(automaton.operations, matching_calls=len(outcomes) + probes,
                     initial_matching_probes=probes, terminal_matching_edge_scans=scans))
    return ResourceResult('unsat', {},
        {'kind': 'frontier', 'automaton': automaton, 'outcomes': tuple(outcomes), 'initial_probe': probe},
        dict(automaton.operations, matching_calls=len(outcomes) + probes,
             initial_matching_probes=probes, terminal_matching_edge_scans=scans))


def verify_frame_result(frame, result):
    try:
        if (not verify_frame(frame) or not isinstance(result, ResourceResult)
                or result.status not in ('sat', 'unsat') or not isinstance(result.values, dict)
                or any(type(value) is not bool for value in result.values.values())):
            return False
        kind = result.certificate.get('kind')
        if kind == 'zero-pin-witness':
            zero, rep = source_prefix(frame, len(frame.pins), 0)
            outcome = result.certificate['outcome']
            return (result.certificate['frame'] == frame and result.status == 'sat'
                    and outcome.status == 'sat' and verify_terminal(frame, zero, rep, outcome)
                    and result.values == outcome.values)
        if kind != 'frontier':
            return False
        automaton = result.certificate['automaton']
        if automaton.frame != frame or not verify_frontier(automaton):
            return False
        probe = result.certificate['initial_probe']
        if probe is not None:
            zero, rep = source_prefix(frame, len(frame.pins), 0)
            if probe.status != 'unsat' or not verify_terminal(frame, zero, rep, probe):
                return False
        seen = set()
        outcomes = result.certificate['outcomes']
        for number, (state, outcome) in enumerate(outcomes):
            if state not in automaton.layers[-1] or state in seen:
                return False
            seen.add(state)
            if not verify_terminal(frame, state, automaton.layers[-1][state], outcome):
                return False
            if outcome.status == 'sat':
                return (number == len(outcomes) - 1 and result.status == 'sat'
                        and result.values == outcome.values)
        return result.status == 'unsat' and result.values == {} and seen == set(automaton.layers[-1])
    except (TypeError, ValueError, AttributeError, KeyError, IndexError):
        return False


def solve_by_resource_frontier(interface):
    if not verify_interface(interface):
        raise ValueError('The conditional interface did not match its source.')
    return solve_frame(acquire_frame(interface.formula, interface.deleted, interface.resources))


def verify_resource_frontier_result(interface, result):
    try:
        return (verify_interface(interface)
                and verify_frame_result(acquire_frame(interface.formula, interface.deleted, interface.resources), result))
    except (TypeError, ValueError, AttributeError, KeyError, IndexError):
        return False


def solve_source(formula):
    interface, reason = acquire_symbolic(formula)
    if interface is None:
        return ResourceResult('unsupported', certificate={'reason': reason})
    return solve_by_resource_frontier(interface)
