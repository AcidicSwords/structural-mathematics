"""Construct and kernel-check source-bound finite research plans and cost bounds."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

import compile_research_corpus as corpus

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import research_calculus as calculus

MODULE = "SpectralCertificates.ResearchPlanCertificate"
FACTS = ("seed", "a", "b", "h", "target")
BITS = {name: 1 << i for i, name in enumerate(FACTS)}
ACTIONS = {
    "direct_a": (("seed",), "a"),
    "direct_b": (("seed",), "b"),
    "shared": (("seed",), "h"),
    "reuse_a": (("h",), "a"),
    "reuse_b": (("h",), "b"),
    "finish": (("a", "b"), "target"),
}
DEFAULT_MODEL = "RC.04/1|target|direct_a:4,direct_b:4,shared:5,reuse_a:0,reuse_b:0,finish:0"


def require(test, message):
    if not test:
        raise ValueError(message)


def read_model(wire):
    parts = wire.split("|")
    require(len(parts) == 3 and parts[0] == "RC.04/1" and parts[1] in BITS,
            "Invalid independent cost model or target")
    offers = {}
    if parts[2] != "-":
        for cell in parts[2].split(","):
            pair = cell.split(":")
            require(len(pair) == 2 and pair[0] in ACTIONS and pair[0] not in offers and
                    re.fullmatch(r"0|[1-9][0-9]*", pair[1]), f"Invalid or repeated offer {cell}")
            offers[pair[0]] = int(pair[1])
    return parts[1], offers


def problem(request, capability, model):
    goal, offers = read_model(model)
    sources = tuple(calculus.Source(name, hashlib.sha256(value.encode("ascii")).hexdigest())
                    for name, value in (("request", request), ("capability", capability), ("palette", model)))
    source_ids = tuple(item.id for item in sources)
    facts = tuple(calculus.Fact(name, "corpus_capability", corpus.sha(name.encode("ascii")),
                                source_ids, ("RC.04", "CO.03")) for name in FACTS)
    rules = tuple(calculus.Rule(name, ACTIONS[name][0], ACTIONS[name][1], cost, source_ids,
                                ("RC.04", "CO.03"), "admitted") for name, cost in offers.items())
    return calculus.Problem(sources, facts, rules, ("seed",)), goal, offers


def lower_bounds(goal, offers, cost):
    """Backward monotone-state distances clipped at cost, including unreachable states."""
    labels = [cost] * (1 << len(FACTS))
    edges = [(sum(BITS[name] for name in ACTIONS[action][0]), BITS[ACTIONS[action][1]], price)
             for action, price in offers.items()]
    for state in reversed(range(len(labels))):
        if state & BITS[goal]:
            labels[state] = 0
        else:
            for needs, output, price in edges:
                if needs & state == needs and not output & state:
                    labels[state] = min(labels[state], price + labels[state | output])
    return labels


def proposal(request, capability, model, mode, steps=(), cost=None, witness="-"):
    offers = ",".join(f"{name}:{price}" for name, price in steps) or "-"
    price = "-" if cost is None else str(cost)
    return "^".join(("PLAN/1", request, capability, model, mode, offers, price, witness))


def construct(request, capability, model, cap=None):
    instance, goal, offers = problem(request, capability, model)
    search = calculus.minimum_plan(instance, goal, max_expanded_states=cap)
    if search.status == "unresolved":
        return search.status, None
    if search.status == "unreachable_in_palette":
        closed = sum(BITS[f] for f in calculus.closure(instance))
        return search.status, proposal(request, capability, model, "unreachable", witness=str(closed))
    plan = search.plan
    calculus.replay(instance, goal, plan)
    steps = [(step.rule_id, step.cost) for step in plan.applications]
    table = ",".join(map(str, lower_bounds(goal, offers, plan.total_cost)))
    return "minimum", proposal(request, capability, model, "minimum", steps, plan.total_cost, table)


def check_module():
    proc = subprocess.run(["lake", "build", MODULE], cwd=corpus.FORMAL, capture_output=True,
                          text=True, encoding="utf-8", errors="replace")
    if proc.returncode:
        raise RuntimeError(proc.stdout + proc.stderr)


def script(request, capability, model, proof):
    literals = [corpus.lean_literal(v) for v in (request, capability, model, proof)]
    names = ("request", "capability", "model", "proposal")
    declarations = "\n".join(f"def {key} : String := {value}" for key, value in zip(names, literals))
    return f"""import {MODULE}
open {MODULE}
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
namespace ResearchPlanSubmission
{declarations}
theorem accepted : PlanAccepted request capability model proposal := by decide
theorem result : ParsedVerdict request capability model proposal :=
  plan_sound request capability model proposal accepted
#print axioms result
end ResearchPlanSubmission
"""


def replay(request, capability, model, proof):
    proc = corpus.run_lean(script(request, capability, model, proof))
    transcript = proc.stdout + proc.stderr
    if proc.returncode:
        raise ValueError("Lean rejected the plan certificate:\n" + transcript)
    report = re.search(r"'ResearchPlanSubmission\.result' (?:does not depend on any axioms|"
                       r"depends on axioms:\s*\[([^\]]*)\])", transcript)
    if not report:
        raise RuntimeError("Missing axiom report for the checked plan")
    axioms = sorted(a.strip() for a in (report[1] or "").split(",") if a.strip())
    require(set(axioms) <= corpus.PERMITTED_AXIOMS, f"Unexpected axioms: {axioms}")
    return axioms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for mode in ("construct", "replay"):
        p = sub.add_parser(mode)
        p.add_argument("--source", type=Path, default=corpus.FIXTURE / "mod8.request")
        p.add_argument("--capability", type=Path, help="JSON exported by compile_research_corpus.py")
        p.add_argument("--model", type=Path, help="independent target, enabled actions and prices")
        p.add_argument("--plan", type=Path, required=True)
        if mode == "construct":
            p.add_argument("--max-expanded-states", type=int)
    args = parser.parse_args()
    request = corpus.read_wire(args.source)
    package = (corpus.read_json(args.capability) if args.capability else
               corpus.envelope(request, corpus.read_wire(corpus.FIXTURE / "mod8.rule")))
    capability = corpus.check_envelope(request, package)
    model = corpus.read_wire(args.model) if args.model else DEFAULT_MODEL
    read_model(model)
    if args.command == "construct":
        status, proof = construct(request, capability, model, args.max_expanded_states)
        if proof is None:
            corpus.build_replay()
            corpus.kernel_replay(request, capability)
            print(json.dumps({"status": status, "certificate_written": False}))
            return
    else:
        proof = corpus.read_wire(args.plan)
    check_module()
    axioms = replay(request, capability, model, proof)
    if args.command == "construct":
        args.plan.write_bytes(proof.encode("ascii"))
    fields = proof.split("^")
    print(json.dumps({"status": fields[4], "target": read_model(model)[0],
                      "cost": None if fields[6] == "-" else int(fields[6]),
                      "axioms": axioms}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError) as exc:
        sys.exit(str(exc))
