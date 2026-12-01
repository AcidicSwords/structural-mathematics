"""Bounded construction of conditional Horn macros for the CO.03 corpus.

The Python grammar proposes traces. Lean independently parses their complete
source, capability, requested rule and ordered applications before promotion.
"""
import argparse
from collections import deque
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys

from src import research_calculus as calculus
from tools import compile_research_corpus as corpus


FACTS = ("coordinates", "protected", "pullback", "generated", "short", "future")
SEPARATOR = "~"
MODULE = "SpectralCertificates.ResearchMacroReplay"


@dataclass(frozen=True)
class Clause:
    premises: frozenset[int]
    conclusion: int


PREFIX = Clause(frozenset({0, 1, 2}), 4)
HORIZON = Clause(frozenset({1, 2, 3, 4}), 5)
PRIMITIVES = (PREFIX, HORIZON)
OBSERVATION = Clause(frozenset({0, 1, 2, 3}), 5)


@dataclass(frozen=True)
class Search:
    status: str
    trace: tuple[int, ...] | None
    expanded: int
    rule_checks: int
    failed: tuple[str, ...]


def construct(old, proposal, *, max_steps, max_states):
    """Breadth-first grammar: each production adds one new fact by an old rule.

    Search begins with exactly the declared premises, independent of any
    ambient problem seeds. The depth bound and expanded-state bound count
    different resources. Crossing either leaves the result unresolved.
    """
    for limit in (max_steps, max_states):
        if type(limit) is not int or limit < 0:
            raise ValueError("Macro bounds must be nonnegative integers")
    start = proposal.premises
    queue = deque([(start, ())])
    seen = {start}
    failed = set()
    expanded = rule_checks = 0
    cut = False
    while queue:
        known, trace = queue.popleft()
        if proposal.conclusion in known:
            return Search("candidate", trace, expanded, rule_checks, tuple(sorted(failed)))
        if expanded == max_states:
            return Search("unresolved", None, expanded, rule_checks,
                          tuple(sorted(failed | {"expanded-state cap"})))
        expanded += 1
        for i, rule in enumerate(old):
            rule_checks += 1
            missing = rule.premises - known
            if missing:
                failed.add(f"rule {i} missing {','.join(map(str, sorted(missing)))}")
                continue
            if rule.conclusion in known:
                failed.add(f"rule {i} adds no fact")
                continue
            successor = known | {rule.conclusion}
            if successor in seen:
                continue
            if len(trace) == max_steps:
                cut = True
                failed.add("depth cap")
                continue
            seen.add(successor)
            queue.append((successor, (*trace, i)))
    return Search("unresolved" if cut else "no_candidate_in_grammar", None,
                  expanded, rule_checks, tuple(sorted(failed)))


def encode(source, capability, proposal, trace):
    for value in (source, capability):
        corpus.wire(value)
        if SEPARATOR in value:
            raise ValueError("Reserved separator in corpus input")

    def indices(values):
        if any(type(i) is not int or i < 0 for i in values):
            raise ValueError("Expected nonnegative integer indices")
        return ",".join(map(str, values))

    return SEPARATOR.join(("macro-v1", source, capability, indices(sorted(proposal.premises)),
                           indices([proposal.conclusion]), indices(trace)))


def conditional_boundary(current, prior, established, *, max_subsets=None):
    """Recompute on independent rule/seed/source changes, then remove supplied
    conditions. The caller must justify established facts to interpret the
    resulting conditional supports as factual conclusions.
    """
    acquired = set(established)
    if not acquired <= set(prior.optional_facts):
        raise ValueError("Established fact outside the conditional premise palette")
    if prior.problem_sha256 != calculus.problem_digest(current) or prior.status != "complete":
        prior = calculus.minimal_supports(current, prior.target, prior.optional_facts,
                                         max_subsets=max_subsets)
    differences = {frozenset(row) - acquired for row in prior.supports}
    boundary = [tuple(sorted(row)) for row in differences
                if not any(other < row for other in differences)]
    return prior.status, tuple(sorted(boundary))


def kernel_script(source, capability, certificate):
    values = [corpus.lean_literal(value) for value in (source, capability, certificate)]
    return f'''import {MODULE}
open SpectralCertificates
open ResearchMacroReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace MacroSubmission
def request : String := {values[0]}
def capability : String := {values[1]}
def trace : String := {values[2]}
theorem corpusEvidence : CorpusReplay.Accepted request capability := by decide
theorem replayEvidence :
    check observationRules observationFacts request capability trace observationMacro = true := by decide
theorem observed : CorpusReplay.Conclusion request :=
  observation_application request capability trace corpusEvidence replayEvidence
#print axioms observed
end MacroSubmission
'''


def kernel_replay(source, capability, certificate):
    result = corpus.run_lean(kernel_script(source, capability, certificate))
    transcript = result.stdout + result.stderr
    if result.returncode:
        raise ValueError("Lean rejected macro replay:\n" + transcript)
    report = re.search(r"'MacroSubmission\.observed' (?:does not depend on any axioms|"
                       r"depends on axioms:\s*\[([^\]]*)\])", transcript)
    if report is None:
        raise RuntimeError("Missing axiom report for the applied macro")
    axioms = {name.strip() for name in (report[1] or "").split(",") if name.strip()}
    if axioms - corpus.PERMITTED_AXIOMS:
        raise RuntimeError(f"Unexpected axioms for the applied macro: {sorted(axioms)}")
    return transcript


def build_replay():
    subprocess.run(["lake", "build", MODULE], cwd=corpus.FORMAL, check=True,
                   stdout=subprocess.DEVNULL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("generate", "replay"))
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--capability", type=Path, required=True)
    parser.add_argument("--macro", type=Path, required=True)
    parser.add_argument("--max-steps", type=int, default=2)
    parser.add_argument("--max-states", type=int, default=32)
    args = parser.parse_args()
    source = corpus.read_wire(args.source)
    capability = corpus.check_envelope(source, corpus.read_json(args.capability))
    if args.command == "generate":
        found = construct(PRIMITIVES, OBSERVATION, max_steps=args.max_steps,
                          max_states=args.max_states)
        if found.trace is None:
            print(json.dumps(vars(found), indent=2))
            return
        candidate = encode(source, capability, OBSERVATION, found.trace)
    else:
        candidate = corpus.read_wire(args.macro)
    build_replay()
    transcript = kernel_replay(source, capability, candidate)
    if args.command == "generate":
        args.macro.write_bytes(candidate.encode("ascii"))
    print(transcript.strip())


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(str(err))
