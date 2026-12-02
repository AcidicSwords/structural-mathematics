"""Retained exact execution on a previously checked observation certificate.

These constructors do not validate or certify the input certificate.  The public
checked-session layer owns that obligation.  All stored arithmetic is detached
from the caller's dictionaries; finite transition tables contain only tuples.

The original runner remains the independent reduced-coordinate implementation.
The new Smith backend operates directly on the attained cyclic coordinates.  A
capped finite table replaces each action application by an integer lookup.
"""

from math import prod

from src.observation_compiler import Refused, Unresolved, coefficient, natural
from tools.run_verified_compiler import ReducedArithmetic as _OriginalReducedArithmetic
from tools.run_verified_compiler import row_times


DEFAULT_MAX_STATES = 65_536
DEFAULT_MAX_ENTRIES = 1_000_000


def residue(value, prime, modulus):
    """Preserve the source grammar while avoiding Rational allocation for ints."""
    if type(value) is int:
        return value % modulus
    value = coefficient(value, prime)  # In particular, bool is not an integer token.
    return int(value.p) * pow(int(value.q), -1, modulus) % modulus


def _validate_word(word, actions):
    if not isinstance(word, list) or any(
        type(a) is not int or not 0 <= a < actions for a in word
    ):
        raise Refused("Word contains an action outside the declared alphabet")


def _validate_code(code, sizes):
    if not isinstance(code, list) or len(code) != len(sizes) or any(
        type(t) is not int or not 0 <= t < size for t, size in zip(code, sizes)
    ):
        raise Refused("Smith coordinates are outside the attained precision carrier")


def _table_requirements(certificate):
    source = certificate["source"]
    sizes = tuple(source["prime"] ** max(source["precision"] - e, 0)
                  for e in certificate["smith"]["exponents"])
    states = prod(sizes)
    actions = len(certificate["reduced_actions"])
    # Every stored code digit, successor index and output residue is charged.
    entries = states * (certificate["rank"] + actions + source["outputs"])
    return sizes, states, entries


def _check_table_limits(certificate, max_states, max_entries):
    natural(max_states, "max_states")
    natural(max_entries, "max_entries")
    sizes, states, entries = _table_requirements(certificate)
    if states > max_states or entries > max_entries:
        raise Unresolved(
            f"Finite table requires {states} states and {entries} scalar entries; "
            f"limits are {max_states} states and {max_entries} entries"
        )
    return sizes, states, entries


class ReducedArithmetic(_OriginalReducedArithmetic):
    """Unchanged original execute, with compact input and runtime metadata added."""

    def __init__(self, certificate):
        super().__init__(certificate)
        self._right_inverse = tuple(
            tuple(residue(x, self.prime, self.modulus) for x in row)
            for row in certificate["smith"]["right_inverse"]
        )
        self.active = tuple(i for i, size in enumerate(self.sizes) if size > 1)
        self.attained_states = prod(self.sizes)
        self.runtime_info = {
            "backend": "reduced",
            "attained_states": self.attained_states,
            "active_modes": len(self.active),
            "active_mode_indices": list(self.active),
            "rank": self.rank,
            "transition_entries": 0,
            "table_entries": 0,
        }

    def _vector_from_code(self, code):
        diagonal = tuple(t * scale for t, scale in zip(code, self.scales))
        return row_times(diagonal, self._right_inverse, self.rank, self.modulus)

    def execute_code(self, code, word):
        """Execute from compact coordinates without lifting an ambient state."""
        _validate_code(code, self.sizes)
        _validate_word(word, len(self.steps))
        z = self._vector_from_code(code)
        for action in word:
            z = row_times(z, self.steps[action], self.rank, self.modulus)
        return {"initial_code": list(code), "final_code": self.code(z),
                "output": list(row_times(z, self.output, self.outputs, self.modulus))}


class SmithArithmetic(ReducedArithmetic):
    """Sparse exact actions on the nontrivial cyclic Smith coordinates.

    If U P V = diag(p**e_i), then code_i(x) is
    (x U**-1)_i modulo p**max(precision-e_i, 0).  Consequently encoding needs
    only the active columns of U**-1.  A homomorphism of the attained product
    of cyclic groups is determined by its values on their coordinate units.
    Those values are acquired from the original reduced-matrix arithmetic.
    """

    def __init__(self, certificate):
        super().__init__(certificate)
        self._active_sizes = tuple(self.sizes[i] for i in self.active)
        left_inverse = certificate["smith"]["left_inverse"]
        self._encoder = tuple(
            tuple((j, value) for j in range(self.dimension)
                  if (value := residue(left_inverse[j][i], self.prime, size)))
            for i, size in zip(self.active, self._active_sizes)
        )

        # Images of actual attained cyclic generators, not guessed field coordinates.
        output_rows = []
        action_rows = [[] for _ in self.steps]
        for i in self.active:
            code = [int(j == i) for j in range(self.rank)]
            z = self._vector_from_code(code)
            if self.code(z) != code:
                raise ArithmeticError("Smith unit does not round-trip through its reduced representative")
            output_rows.append(row_times(z, self.output, self.outputs, self.modulus))
            for a, step in enumerate(self.steps):
                next_code = self.code(row_times(z, step, self.rank, self.modulus))
                action_rows[a].append(tuple(next_code[j] for j in self.active))

        # Check that choosing another integer representative of a cyclic digit
        # changes neither the next code nor its protected output.
        for i, size in enumerate(self._active_sizes):
            if any(size * x % self.modulus for x in output_rows[i]):
                raise ArithmeticError("Smith output does not descend to the attained cyclic carrier")
            for rows in action_rows:
                if any(size * x % target for x, target in zip(rows[i], self._active_sizes)):
                    raise ArithmeticError("Smith action does not descend to the attained cyclic carrier")

        self._smith_steps = tuple(
            tuple(tuple((i, row[j]) for i, row in enumerate(rows) if row[j])
                  for j in range(len(self.active)))
            for rows in action_rows
        )
        self._smith_output_columns = tuple(
            tuple((i, row[j]) for i, row in enumerate(output_rows) if row[j])
            for j in range(self.outputs)
        )
        self.runtime_info = dict(self.runtime_info, backend="smith")

    def encode(self, state):
        """Return full-length canonical Smith digits for an admitted state."""
        if not isinstance(state, list) or len(state) != self.dimension:
            raise Refused("State has the wrong number of coordinates")
        # Validate every coordinate even when the observation carrier is a singleton.
        x = tuple(residue(v, self.prime, self.modulus) for v in state)
        active = tuple(sum(x[i] * value for i, value in column) % size
                       for column, size in zip(self._encoder, self._active_sizes))
        return self._full_code(active)

    def _full_code(self, active):
        result = [0] * self.rank
        for i, value in zip(self.active, active):
            result[i] = value
        return result

    def _step(self, active, action):
        return tuple(sum(active[i] * value for i, value in column) % size
                     for column, size in zip(self._smith_steps[action], self._active_sizes))

    def _observe(self, active):
        return tuple(sum(active[i] * value for i, value in column) % self.modulus
                     for column in self._smith_output_columns)

    def execute(self, state, word):
        _validate_word(word, len(self.steps))
        return self._execute_valid_code(self.encode(state), word)

    def execute_code(self, code, word):
        _validate_code(code, self.sizes)
        _validate_word(word, len(self.steps))
        return self._execute_valid_code(code, word)

    def _execute_valid_code(self, code, word):
        active = tuple(code[i] for i in self.active)
        for action in word:
            active = self._step(active, action)
        return {"initial_code": list(code), "final_code": self._full_code(active),
                "output": list(self._observe(active))}


class TabulatedArithmetic(SmithArithmetic):
    """Complete attained-state lookup table, with explicit allocation limits.

    A cell is checked against the original reduced arithmetic before it enters
    the table.  This is an exact arithmetic check, not a Lean certificate replay.
    The source certificate must be admitted separately by the checked session.
    """

    def __init__(self, certificate, max_states=DEFAULT_MAX_STATES,
                 max_entries=DEFAULT_MAX_ENTRIES):
        _, states, entries = _check_table_limits(certificate, max_states, max_entries)
        super().__init__(certificate)
        stride = 1
        strides = []
        for size in self.sizes:
            strides.append(stride)
            stride *= size
        self._strides = tuple(strides)
        codes, transitions, outputs = [], [], []
        for state_id in range(states):
            rest = state_id
            code = []
            for size in self.sizes:
                rest, digit = divmod(rest, size)
                code.append(digit)
            active = tuple(code[i] for i in self.active)
            z = self._vector_from_code(code)
            if self.code(z) != code:
                raise ArithmeticError("A table code does not match its reduced representative")
            observed = self._observe(active)
            if observed != row_times(z, self.output, self.outputs, self.modulus):
                raise ArithmeticError("Finite table output differs from the reduced matrices")
            successors = []
            for action, step in enumerate(self.steps):
                next_code = self._full_code(self._step(active, action))
                reduced_next = self.code(row_times(z, step, self.rank, self.modulus))
                if next_code != reduced_next:
                    raise ArithmeticError("Finite table transition differs from the reduced matrices")
                successors.append(self._state_id(next_code))
            codes.append(tuple(code))
            transitions.append(tuple(successors))
            outputs.append(observed)
        self.table_codes = tuple(codes)
        self.transitions = tuple(transitions)
        self.table_outputs = tuple(outputs)
        self.runtime_info = dict(
            self.runtime_info,
            backend="table",
            transition_entries=states * len(self.steps),
            table_entries=entries,
            table_cells_checked=states * (len(self.steps) + 1),
            max_states=max_states,
            max_entries=max_entries,
        )

    def _state_id(self, code):
        return sum(digit * stride for digit, stride in zip(code, self._strides))

    def export_table(self):
        """Return detached finite data for an independent checker or serialization."""
        return {"codes": [list(code) for code in self.table_codes],
                "transitions": [list(row) for row in self.transitions],
                "outputs": [list(row) for row in self.table_outputs]}

    def _execute_valid_code(self, code, word):
        current = self._state_id(code)
        for action in word:
            current = self.transitions[current][action]
        return {"initial_code": list(code), "final_code": list(self.table_codes[current]),
                "output": list(self.table_outputs[current])}


def build_runtime(certificate, backend="auto", max_states=DEFAULT_MAX_STATES,
                  max_entries=DEFAULT_MAX_ENTRIES):
    """Prepare a retained runtime; this function does not certify its input.

    Auto selects a table only within both caps, otherwise exact Smith execution.
    An explicitly requested table reports resource exhaustion as Unresolved.
    """
    if backend not in ("auto", "reduced", "smith", "table"):
        raise Refused("Runtime backend must be auto, reduced, smith, or table")
    natural(max_states, "max_states")
    natural(max_entries, "max_entries")
    if backend == "reduced":
        return ReducedArithmetic(certificate)
    if backend == "smith":
        return SmithArithmetic(certificate)
    if backend == "table":
        return TabulatedArithmetic(certificate, max_states, max_entries)
    try:
        _check_table_limits(certificate, max_states, max_entries)
    except Unresolved as exc:
        model = SmithArithmetic(certificate)
        model.runtime_info = dict(model.runtime_info, table_fallback=str(exc),
                                  max_states=max_states, max_entries=max_entries)
        return model
    return TabulatedArithmetic(certificate, max_states, max_entries)
