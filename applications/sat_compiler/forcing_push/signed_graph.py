"""Concrete exact signed-graph translation of finite CNF.

The representation has linear vertex/edge bounds. Its supplied reference
partition evaluator is exponential in general. This is not a polynomial SAT
solver. The Lean files verify the primitive signatures and mathematical
composition laws; they do not verify the Python interpreter or this program.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product


@dataclass(frozen=True)
class Literal:
    variable: int
    negated: bool = False

    def complement(self):
        return Literal(self.variable, not self.negated)


@dataclass(frozen=True)
class WeightedGraph:
    vertex_count: int
    # Exactly one ordered representative u < v per undirected edge.
    edges: tuple


class GraphBuilder:
    def __init__(self):
        self.vertex_count = 0
        self.weights = {}
        self.base_weights = {}
        self.blocks = []
        self.boundaries = []
        self.wires = []

    def vertices(self, count):
        start = self.vertex_count
        self.vertex_count += count
        result = tuple(range(start, start + count))
        self.blocks.append(result)
        return result

    def add_edge(self, a, b, weight=1):
        self._accumulate(self.weights, a, b, weight)
        self._accumulate(self.base_weights, a, b, weight)

    def _accumulate(self, table, a, b, weight):
        if a == b:
            raise ValueError('Matching edges must have distinct endpoints.')
        if not 0 <= a < self.vertex_count or not 0 <= b < self.vertex_count:
            raise ValueError('An edge endpoint is outside the declared graph.')
        key = (min(a, b), max(a, b))
        value = table.get(key, Fraction(0)) + Fraction(weight)
        if value:
            table[key] = value
        else:
            table.pop(key, None)

    def connect(self, a, b, weight=1):
        self._accumulate(self.weights, a, b, weight)
        self.wires.append((a, b, Fraction(weight)))

    def eq2(self):
        a, b = self.vertices(2)
        self.add_edge(a, b)
        self.boundaries.append((a, b))
        return a, b

    def eq4(self):
        v = self.vertices(6)
        for a in range(6):
            for b in range(a + 1, 6):
                weight = Fraction(-2 if a < 4 and b < 4 else 1)
                if a == 0:
                    weight *= Fraction(-1, 12)
                self.add_edge(v[a], v[b], weight)
        self.boundaries.append(v[:4])
        return v[:4]

    def negation(self):
        a, b, internal = self.vertices(3)
        self.add_edge(a, internal)
        self.add_edge(b, internal)
        self.boundaries.append((a, b))
        return a, b

    def clause(self, width):
        if not 0 <= width <= 3:
            raise ValueError('The primitive clause width must be at most three.')
        if width == 0:
            self.vertices(1)  # An isolated internal vertex gives scalar zero.
            self.boundaries.append(())
            return ()
        vertices = self.vertices(2 * width)
        self.boundaries.append(vertices)
        pairs = tuple((vertices[2 * i], vertices[2 * i + 1]) for i in range(width))
        if width >= 2:
            for a, b in pairs:
                self.add_edge(a, b)
            for i in range(width):
                self.add_edge(pairs[i][1], pairs[(i + 1) % width][0],
                              -1 if i == width - 1 else 1)
        return pairs

    def freeze(self):
        return WeightedGraph(self.vertex_count,
                             tuple((a, b, w) for (a, b), w in sorted(self.weights.items())))

    def freeze_base(self):
        return WeightedGraph(self.vertex_count,
                             tuple((a, b, w) for (a, b), w in sorted(self.base_weights.items())))


def validate_source(variable_count, clauses):
    if type(variable_count) is not int or variable_count < 0:
        raise ValueError('The declared finite variable domain must be nonnegative.')
    result = tuple(tuple(clause) for clause in clauses)
    for clause in result:
        for literal in clause:
            if (not isinstance(literal, Literal) or type(literal.variable) is not int
                    or not 0 <= literal.variable < variable_count
                    or type(literal.negated) is not bool):
                raise ValueError('Each literal must name a declared variable and a Boolean sign.')
    return result


def lower_wide_clauses(variable_count, clauses):
    """A parsimonious functional-OR chain, including its final true pin.

z = x OR y is represented by (x OR y OR NOT z), (NOT x OR z),
(NOT y OR z). Every source assignment has exactly one auxiliary assignment
when the original clause is true, and no accepted auxiliary assignment otherwise.
    """
    result = []
    next_variable = variable_count
    for clause in clauses:
        if len(clause) <= 3:
            result.append(clause)
            continue
        carry = clause[0]
        for literal in clause[1:]:
            out = Literal(next_variable)
            next_variable += 1
            result.extend(((carry, literal, out.complement()),
                           (carry.complement(), out), (literal.complement(), out)))
            carry = out
        result.append((carry,))
    return next_variable, tuple(result)


@dataclass(frozen=True)
class Compilation:
    graph: WeightedGraph
    base_graph: WeightedGraph
    blocks: tuple
    boundary_ports: tuple
    wires: tuple
    original_variables: int
    original_clauses: tuple
    lowered_variables: int
    lowered_clauses: tuple
    source_literals: int
    lowered_literals: int
    eq4_cells: int
    eq2_cells: int
    negation_cells: int
    vertex_bound: int
    edge_bound: int


def compile_cnf(variable_count, clauses):
    """Compile with size measured in declared domain plus source literals/clauses.

The explicit finite domain includes unused variables and therefore counts them.
For arbitrary source variable names without a declared domain, compile_formula
first renames the actually occurring variables; this avoids expanding numeric
name gaps into unused variables.
    """
    source = validate_source(variable_count, clauses)
    source_literals = sum(map(len, source))
    lowered_variables, lowered = lower_wide_clauses(variable_count, source)
    graph = GraphBuilder()
    demands = [[] for _ in range(lowered_variables)]
    for clause in lowered:
        ports = graph.clause(len(clause))
        for literal, pair in zip(clause, ports):
            demands[literal.variable].append((literal.negated, pair))
    negative_count = 0
    for variable_demands in demands:
        left, right = graph.eq2()
        for negated, clause_pair in variable_demands:
            a, internal_wire, x, y = graph.eq4()
            graph.connect(internal_wire, left)
            left = a
            for variable_port, clause_port in zip((x, y), clause_pair):
                if negated:
                    input_port, output_port = graph.negation()
                    graph.connect(variable_port, input_port)
                    graph.connect(output_port, clause_port)
                    negative_count += 1
                else:
                    graph.connect(variable_port, clause_port)
        # Closing the two anchor ports sums one shared Boolean variable.
        # With no occurrence, this adds to the EQ2 edge and gives scalar two.
        graph.connect(left, right)
    frozen = graph.freeze()
    lowered_literals = sum(map(len, lowered))
    vertex_bound = 2 * variable_count + 100 * source_literals + len(source)
    edge_bound = 2 * variable_count + 184 * source_literals
    if frozen.vertex_count > vertex_bound or len(frozen.edges) > edge_bound:
        raise AssertionError('The proved written size bound was violated.')
    compiled = Compilation(frozen, graph.freeze_base(), tuple(graph.blocks),
                       tuple(graph.boundaries), tuple(graph.wires),
                       variable_count, source, lowered_variables, lowered,
                       source_literals, lowered_literals, lowered_literals,
                       lowered_variables, negative_count, vertex_bound, edge_bound)
    check_interface(compiled)
    return compiled


def check_interface(compiled):
    """Check concrete hypotheses of the Lean graph-to-tensor gluing theorem.

This is an exact finite checker for the emitted object, not a proof of its own
Python implementation or of the source-to-network semantic correspondence.
    """
    total = compiled.graph.vertex_count
    if compiled.base_graph.vertex_count != total:
        raise ValueError('Base and assembled vertex sets differ.')
    flattened = tuple(v for block in compiled.blocks for v in block)
    if len(set(flattened)) != len(flattened) or set(flattened) != set(range(total)):
        raise ValueError('Base blocks do not partition the actual vertices.')
    if len(compiled.blocks) != len(compiled.boundary_ports):
        raise ValueError('Each base block requires its actual boundary list.')
    ownership = {v: j for j, block in enumerate(compiled.blocks) for v in block}
    declared_ports = tuple(v for boundary in compiled.boundary_ports for v in boundary)
    for block, boundary in zip(compiled.blocks, compiled.boundary_ports):
        if any(v not in block for v in boundary):
            raise ValueError('A boundary vertex is outside its block.')
    endpoints = tuple(v for a, b, _ in compiled.wires for v in (a, b))
    if len(set(endpoints)) != len(endpoints):
        raise ValueError('Wire endpoints are not pairwise distinct.')
    if sorted(endpoints) != sorted(declared_ports):
        raise ValueError('Every declared boundary port must be used exactly once.')
    reconstructed = {}
    for a, b, weight in compiled.base_graph.edges:
        if not (0 <= a < b < total) or not weight:
            raise ValueError('Invalid base edge.')
        if (a, b) in reconstructed:
            raise ValueError('Duplicate base edge.')
        if ownership[a] != ownership[b]:
            raise ValueError('The base has a forbidden cross-block edge.')
        reconstructed[a, b] = weight
    for a, b, weight in compiled.wires:
        if not (0 <= a < total and 0 <= b < total) or a == b:
            raise ValueError('Invalid wire endpoint.')
        key = min(a, b), max(a, b)
        reconstructed[key] = reconstructed.get(key, Fraction(0)) + weight
        if reconstructed[key] == 0:
            del reconstructed[key]
    expected = tuple((a, b, w) for (a, b), w in sorted(reconstructed.items()))
    if compiled.graph.edges != expected:
        raise ValueError('Assembled weights do not equal base weights plus wires.')
    return True


def compile_formula(clauses):
    """Normalize only occurring nonnegative variable names, preserving model count.

The returned names say which original variable each dense variable represents.
The count is over those occurring variables, including the empty-domain case.
    """
    source = tuple(tuple(clause) for clause in clauses)
    for clause in source:
        for literal in clause:
            if (not isinstance(literal, Literal) or type(literal.variable) is not int
                    or literal.variable < 0 or type(literal.negated) is not bool):
                raise ValueError('Expected nonnegative variable names and Boolean signs.')
    names = tuple(sorted({literal.variable for clause in source for literal in clause}))
    dense = {name: i for i, name in enumerate(names)}
    renamed = tuple(tuple(Literal(dense[l.variable], l.negated) for l in clause) for clause in source)
    return compile_cnf(len(names), renamed), names


def evaluate(clauses, assignment):
    return all(any(bool(assignment[l.variable]) != l.negated for l in clause)
               for clause in clauses)


def brute_model_count(variable_count, clauses):
    return sum(evaluate(clauses, assignment)
               for assignment in product((False, True), repeat=variable_count))


def exact_reference_partition(graph, *, state_limit=1000000):
    """Independent exact matching recursion with memoization and degree choice.

The limit is an explicit test resource cap, not a completeness shortcut. If
exceeded, an exception is raised and no answer is returned. The algorithm has
no polynomial bound. Its return includes the actual visited-state count.
    """
    neighbors = [dict() for _ in range(graph.vertex_count)]
    for a, b, weight in graph.edges:
        if not (0 <= a < b < graph.vertex_count) or not weight:
            raise ValueError('Invalid weighted graph.')
        neighbors[a][b] = weight
        neighbors[b][a] = weight
    states = 0

    @lru_cache(maxsize=None)
    def visit(mask):
        nonlocal states
        states += 1
        if states > state_limit:
            raise RuntimeError('Exact reference evaluation exceeded its stated state cap.')
        if mask == 0:
            return Fraction(1)
        if mask.bit_count() % 2:
            return Fraction(0)
        vertices = [i for i in range(graph.vertex_count) if mask >> i & 1]
        a = min(vertices, key=lambda i: sum(mask >> j & 1 for j in neighbors[i]))
        candidates = [(b, w) for b, w in neighbors[a].items() if mask >> b & 1]
        if not candidates:
            return Fraction(0)
        remainder = mask ^ (1 << a)
        return sum((weight * visit(remainder ^ (1 << b)) for b, weight in candidates),
                   Fraction(0))

    value = visit((1 << graph.vertex_count) - 1)
    return value, states
