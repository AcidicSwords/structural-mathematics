"""Read-only proposal tracing of the frozen exact record-polynomial interpreter.

The samples are actual input integers. Their truth-table lanes are substituted
only in a cloned function's globals; the checked source files are unchanged.
The result is explicitly proposal evidence, not a full-domain certificate.
Every accepted circuit edit must still pass the original full-input checker
and the separate deterministic phase check on the same binary artifact.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import importlib.util
import inspect
from pathlib import Path
import struct
import sys
from types import FunctionType, MappingProxyType
from typing import Callable, Mapping


HERE = Path(__file__).resolve().parent
_CHECKER_CANDIDATES = (HERE.parents[1] / "contextual_compilation/math_bridge",
                       HERE.parents[1] / "quantum-research/math_bridge")
DEFAULT_CHECKER_DIRECTORY = next((path for path in _CHECKER_CANDIDATES if path.is_dir()),
                                 _CHECKER_CANDIDATES[0])
CHECKER_SHA256 = "5a1a9e19ba55cbd50726d7226696f720f6bbf18288202e3da5d3d218507b9567"
HELPER_SHA256 = "4131658c2b35fca309769012ebd9ea11e7deb9bfbdb70f75287b61d6e856350d"


@dataclass(frozen=True)
class CutState:
    """State immediately before canonical instruction start_index (zero-based)."""

    start_index: int
    line: str
    quantum: tuple[Mapping[int, int], ...]
    classical: tuple[frozenset[int], ...]
    active: frozenset[int]
    stack_depth: int
    fresh_outcomes: int
    domain: int
    phase: Mapping[int, tuple[int, int, int]] | None = None


def load_checker(directory: Path = DEFAULT_CHECKER_DIRECTORY):
    directory = Path(directory).resolve()
    source = directory / "check_record_polynomials.py"
    helper = directory / "check_all_branches.py"
    raw, helper_raw = source.read_bytes(), helper.read_bytes()
    if hashlib.sha256(raw).hexdigest() != CHECKER_SHA256:
        raise RuntimeError("unexpected record-checker source; update only after explicit review")
    if hashlib.sha256(helper_raw).hexdigest() != HELPER_SHA256:
        raise RuntimeError("unexpected base-helper source")
    spec = importlib.util.spec_from_file_location("proposal_trace_record_checker", source)
    module = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(directory))
    try:
        spec.loader.exec_module(module)
    finally:
        sys.path.pop(0)
    imported_helper = Path(inspect.getsourcefile(module.variable_truth))
    if hashlib.sha256(imported_helper.read_bytes()).hexdigest() != HELPER_SHA256:
        raise RuntimeError("an incompatible helper was already imported")
    return module


def trace_program(canonical_text: str, *, qubit_count: int, bit_count: int,
                  input_qubits: list[int], input_values: list[int],
                  on_cut: Callable[[CutState], None],
                  checker_directory: Path = DEFAULT_CHECKER_DIRECTORY,
                  max_terms: int = 2048, max_seconds: float = 180,
                  include_phase: bool = False) -> dict:
    """Execute all records over explicit sampled inputs, invoking on_cut(state).

    Quantum maps have keys that are record-variable monomial masks; each value
    is an input truth-table mask. Lane j corresponds to input_values[j]. The
    mappings and classical arrays exposed to callbacks cannot mutate the engine.
    A callback may retain them: the engine's qxor/qmul create fresh dictionaries.
    Callback exceptions propagate after restoring the previous Python tracer.
    """
    values = tuple(input_values)
    if (not values or len(set(values)) != len(values) or
            any(type(x) is not int or not 0 <= x < 1 << len(input_qubits) for x in values)):
        raise ValueError("input_values must be distinct valid basis integers")
    source_before = Path(__file__).read_bytes()
    checker = load_checker(checker_directory)
    columns = []
    for bit in range(len(input_qubits)):
        column = 0
        for lane, value in enumerate(values):
            column |= ((value >> bit) & 1) << lane
        columns.append(column)

    def actual_input_truth(bit, length):
        if length != len(values):
            raise RuntimeError("unexpected truth-table initialization")
        return columns[bit]

    globals_copy = dict(checker.analyze.__globals__)
    globals_copy["variable_truth"] = actual_input_truth
    run = FunctionType(checker.analyze.__code__, globals_copy,
                       "sampled_record_proposal_trace", checker.analyze.__defaults__)
    run.__kwdefaults__ = dict(checker.analyze.__kwdefaults__ or {})
    source_lines, first_line = inspect.getsourcelines(checker.analyze)
    matching = [first_line + i for i, line in enumerate(source_lines)
                if line.strip() == "t = line.split()"]
    if len(matching) != 1:
        raise RuntimeError("cannot identify the checked instruction-boundary trace site")
    cut_line = matching[0]
    count = 0

    def trace(frame, event, arg):
        nonlocal count
        if frame.f_code is not run.__code__:
            return None
        if event == "line" and frame.f_lineno == cut_line:
            state = frame.f_locals
            on_cut(CutState(
                start_index=state["line_no"] - 1,
                line=state["line"],
                quantum=tuple(MappingProxyType(q) for q in state["quantum"]),
                classical=tuple(state["classical"]),
                active=state["active"], stack_depth=len(state["stack"]),
                fresh_outcomes=state["outcomes"], domain=state["domain"],
                phase=MappingProxyType(dict(state["e"].phase)) if include_phase else None))
            count += 1
        return trace

    previous_trace = sys.gettrace()
    if previous_trace is not None:
        raise RuntimeError("a Python tracer is already active; use a separate process")
    sys.settrace(trace)
    try:
        underlying = run(canonical_text, qubit_count=qubit_count, bit_count=bit_count,
                         input_qubits=input_qubits, minimum=0, maximum=len(values) - 1,
                         max_terms=max_terms, max_seconds=max_seconds)
    finally:
        sys.settrace(previous_trace)
    if (Path(__file__).read_bytes() != source_before or
            checker.SOURCE_PATH.read_bytes() != checker.SOURCE_BYTES or
            checker.BASE_PATH.read_bytes() != checker.BASE_BYTES):
        raise RuntimeError("trace or checker source changed during execution")
    input_bytes = b"".join(struct.pack("<Q", value) for value in values)
    return {"status": "PASS_PROPOSAL_TRACE_ON_EXPLICIT_INPUTS",
            "full_contest_domain_certificate": False,
            "sample_count": len(values), "sample_ordered_uint64le_sha256": hashlib.sha256(input_bytes).hexdigest(),
            "instruction_boundaries_seen": count,
            "measurement_records_exhaustive_within_sample": True,
            "fresh_outcomes": underlying["symbolic_fresh_hmr_variables"],
            "largest_intermediate_record_degree": underlying["largest_intermediate_record_degree"],
            "canonical_text_sha256": hashlib.sha256(canonical_text.encode()).hexdigest(),
            "checker_sha256": CHECKER_SHA256, "helper_sha256": HELPER_SHA256,
            "trace_source_sha256": hashlib.sha256(source_before).hexdigest(),
            "seconds": underlying["seconds"]}
