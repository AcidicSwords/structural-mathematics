"""Open a source-bound model once and evaluate batches on its exact quotient.

The original single-query runner remains the route for a separately replayed
ground answer.  This module makes retained execution public and records that
distinction explicitly.  A table backend additionally replays every table cell
in Lean and applies the all-word simulation theorem when the model is opened.
"""

from copy import deepcopy
from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import tempfile
from time import perf_counter

from src.observation_compiler import Refused, Unresolved, compile_source
from src.observation_runtime import DEFAULT_MAX_ENTRIES, DEFAULT_MAX_STATES, build_runtime
from tools.compile_observation import load_bytes, save_json
from tools.run_verified_compiler import verify


def _digest(raw):
    return hashlib.sha256(raw).hexdigest()


def _serialize(value):
    return (json.dumps(value, indent=2, allow_nan=False) + "\n").encode("utf-8")


def _bytes(raw, label):
    if not isinstance(raw, (bytes, bytearray)):
        raise Refused(f"{label} must be independent UTF-8 JSON bytes")
    return bytes(raw)


def validate_queries(queries):
    """Validate the batch grammar before paying to open a checked model."""
    if not isinstance(queries, list):
        raise Refused("Queries must be a JSON array")
    for query in queries:
        if not isinstance(query, dict) or set(query) not in (
            {"state", "word"}, {"code", "word"}
        ):
            raise Refused("Each query must contain word and exactly one of state or code")
        if not isinstance(query["word"], list):
            raise Refused("A query word must be a JSON array")
        if not isinstance(query.get("state", query.get("code")), list):
            raise Refused("A query state or code must be a JSON array")


@dataclass(frozen=True, slots=True)
class OpenedObservation:
    """An in-process snapshot of checked inputs and their prepared runtime.

    Obtain this through open_model.  No persistent cache is trusted, no input
    path is reopened for execution, and returned reports are detached copies.
    Python execution itself is not a new kernel proof of each returned answer.
    """

    _source_bytes: bytes = field(repr=False)
    _certificate_bytes: bytes = field(repr=False)
    _runtime: object = field(repr=False)
    _report_json: str = field(repr=False)

    @property
    def report(self):
        return json.loads(self._report_json)

    @property
    def certificate_bytes(self):
        return self._certificate_bytes

    def require_source(self, source_bytes):
        """Refuse reuse with any different byte snapshot, including source edits."""
        if _bytes(source_bytes, "Source") != self._source_bytes:
            raise Refused("This retained model belongs to different source bytes; reopen it")

    def execute(self, state, word):
        return self._runtime.execute(state, word)

    def execute_code(self, code, word):
        return self._runtime.execute_code(code, word)

    def execute_many(self, queries, *, replay_queries=False):
        validate_queries(queries)
        # This copy belongs to the measured batch.  Later caller edits cannot
        # change which words a requested ground-proof replay must establish.
        started = perf_counter()
        queries = deepcopy(queries)
        results = [self.execute(query["state"], query["word"]) if "state" in query
                   else self.execute_code(query["code"], query["word"]) for query in queries]
        for query, result in zip(queries, results):
            if "code" in query and result["initial_code"] != query["code"]:
                raise ArithmeticError("Execution changed the caller's initial compact coordinates")
        execution_ms = (perf_counter() - started) * 1000
        replay_ms = 0.0
        query_reports = []
        if replay_queries and queries:
            from tools import replay_compiler

            started = perf_counter()
            with tempfile.TemporaryDirectory(prefix="structural-batch-queries-") as tmp:
                directory = Path(tmp)
                sp, cp = directory / "source.json", directory / "certificate.json"
                sp.write_bytes(self._source_bytes)
                cp.write_bytes(self._certificate_bytes)
                jobs = []
                bindings = []
                for i, (query, result) in enumerate(zip(queries, results)):
                    state = query.get("state")
                    if state is None:
                        state = self._runtime.state_from_code(query["code"])
                    qp = directory / f"query-{i}.json"
                    save_json(qp, {"state": state, "word": query["word"], **result})
                    jobs.append((sp, cp, qp, True))
                    bindings.append({"source_sha256": _digest(self._source_bytes),
                                     "certificate_sha256": _digest(self._certificate_bytes),
                                     "query_sha256": _digest(qp.read_bytes())})
                try:
                    query_reports = replay_compiler.replay_batch(jobs)
                except replay_compiler.Unresolved as exc:
                    raise Unresolved(str(exc)) from exc
                except replay_compiler.Refused as exc:
                    raise Refused(str(exc)) from exc
                if len(query_reports) != len(bindings) or any(
                    row.get("status") != "verified" or any(row.get(key) != value
                                                            for key, value in binding.items())
                    for row, binding in zip(query_reports, bindings)
                ):
                    raise RuntimeError("Ground-query replay does not bind the actual query snapshots")
            replay_ms = (perf_counter() - started) * 1000
        return {
            "status": "ground_queries_verified" if replay_queries else "evaluated",
            "model": self.report,
            "query_count": len(queries),
            "action_count": sum(len(query["word"]) for query in queries),
            "query_execution_ms": execution_ms,
            "ground_replay_ms": replay_ms,
            "query_proofs": query_reports if replay_queries else None,
            "results": results,
        }


def open_model(source_bytes, certificate_bytes=None, *, backend="auto", budget=None,
               max_states=DEFAULT_MAX_STATES, max_entries=DEFAULT_MAX_ENTRIES):
    """Compile and replay one immutable source snapshot, then retain its executor.

    Newly discovered data may be used to construct an untrusted table candidate;
    no query result is exposed until the source, certificate and table replay.
    A caller-supplied certificate is replayed before it controls construction.
    Table caps include codes, transitions and output cells.  Auto falls back to
    sparse Smith arithmetic when a complete table exceeds either cap.
    """
    started = perf_counter()
    source_bytes = _bytes(source_bytes, "Source")
    source = load_bytes(source_bytes)
    supplied = certificate_bytes is not None
    acquisition_start = perf_counter()
    if supplied:
        certificate_bytes = _bytes(certificate_bytes, "Certificate")
        certificate = load_bytes(certificate_bytes)
        if not isinstance(certificate, dict) or certificate.get("source") != source:
            raise Refused("The independent source differs from the certificate")
    else:
        certificate = compile_source(source, budget)
        certificate_bytes = _serialize(certificate)
    acquisition_ms = (perf_counter() - acquisition_start) * 1000

    verification_ms = 0.0
    with tempfile.TemporaryDirectory(prefix="structural-retained-model-") as tmp:
        directory = Path(tmp)
        sp, cp = directory / "source.json", directory / "certificate.json"
        sp.write_bytes(source_bytes)
        cp.write_bytes(certificate_bytes)
        prior_report = None
        if supplied:
            mark = perf_counter()
            prior_report = verify(sp, cp)
            verification_ms += (perf_counter() - mark) * 1000

        mark = perf_counter()
        runtime = build_runtime(certificate, backend, max_states, max_entries)
        construction_ms = (perf_counter() - mark) * 1000
        mark = perf_counter()
        if runtime.runtime_info["backend"] == "table":
            from tools.replay_observation_table import replay_table

            table_bytes = _serialize(runtime.export_table())
            tp = directory / "table.json"
            tp.write_bytes(table_bytes)
            proof = replay_table(sp, cp, tp)
            expected_table = _digest(table_bytes)
            if proof.get("table_sha256") != expected_table:
                raise RuntimeError("Table replay does not bind the actual runtime snapshot")
        else:
            proof = prior_report if prior_report is not None else verify(sp, cp)
        verification_ms += (perf_counter() - mark) * 1000

    if (proof.get("status") != "verified"
            or proof.get("source_sha256") != _digest(source_bytes)
            or proof.get("certificate_sha256") != _digest(certificate_bytes)):
        raise RuntimeError("Model replay does not bind the actual source and certificate bytes")
    report = {
        "source_sha256": _digest(source_bytes),
        "certificate_sha256": _digest(certificate_bytes),
        "source_model_verification": "lean_kernel",
        "table_verification": "lean_kernel" if runtime.runtime_info["backend"] == "table" else None,
        "table_sha256": proof.get("table_sha256"),
        "runtime": deepcopy(runtime.runtime_info),
        "execution_scope": "Python execution of the checked model; optional separate ground-query replay",
        "acquisition_ms": acquisition_ms,
        "runtime_construction_ms": construction_ms,
        "kernel_replay_ms": verification_ms,
        "open_total_ms": (perf_counter() - started) * 1000,
        "certificate_supplied": supplied,
        "axioms": proof.get("axioms", []),
    }
    return OpenedObservation(source_bytes, certificate_bytes, runtime, json.dumps(report))
