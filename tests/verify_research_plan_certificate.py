"""Check positive and adversarial finite-plan certificates against the actual Lean parser."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import replay_research_plan as planner

corpus = planner.corpus


def run():
    request = corpus.read_wire(corpus.FIXTURE / "mod8.request")
    capability = corpus.read_wire(corpus.FIXTURE / "mod8.rule")
    model = planner.DEFAULT_MODEL
    status, minimum = planner.construct(request, capability, model)
    assert status == "minimum" and minimum.split("^")[6] == "5"
    direct = (("direct_a", 4), ("direct_b", 4), ("finish", 0))
    cheap = (("shared", 5), ("reuse_a", 0), ("reuse_b", 0), ("finish", 0))
    cases = []

    def add(label, valid, proof, query=request, rule=capability, palette=model):
        cases.append((label, valid, (query, rule, palette, proof)))

    def trace(mode, steps=(), cost=None, witness="-"):
        return planner.proposal(request, capability, model, mode, steps, cost, witness)

    add("minimum_five", True, minimum)
    add("feasible_eight", True, trace("feasible", direct, 8))
    add("repeat_paid_action", True, trace("feasible", (cheap[0],) + cheap, 10))
    add("repeat_zero_action", True, trace("feasible", cheap + (("finish", 0),), 5))
    assert planner.construct(request, capability, model, cap=0) == ("unresolved", None)

    for label, palette, expected, cost in (
            ("zero_cost", model.replace("shared:5", "shared:0"), "minimum", 0),
            ("empty_plan", "RC.04/1|seed|-", "minimum", 0),
            ("unreachable_target", "RC.04/1|target|-", "unreachable_in_palette", None),
            ("missing_finish", model.replace(",finish:0", ""), "unreachable_in_palette", None)):
        result, proof = planner.construct(request, capability, palette)
        assert result == expected
        if cost is not None:
            assert proof.split("^")[6] == str(cost)
        add(label, True, proof, palette=palette)

    labels = [int(n) for n in minimum.split("^")[-1].split(",")]
    # Make the expensive plan appear minimal even after matching its initial price.
    # The separate shared edge now disproves the submitted potential inequality.
    forged = labels.copy()
    forged[planner.BITS["seed"]] = 8
    add("expensive_minimum", False, trace("minimum", direct, 8, ",".join(map(str, forged))))
    terminal = labels.copy()
    terminal[planner.BITS["target"]] = 1
    add("omitted_terminal", False, trace("minimum", cheap, 5, ",".join(map(str, terminal))))
    add("missing_state_label", False, trace("minimum", cheap, 5, ",".join(map(str, labels[1:]))))
    add("forged_application_price", False, trace("feasible", (("shared", 4),) + cheap[1:], 4))
    add("forged_total", False, trace("feasible", cheap, 4))
    add("missing_finish_premise", False, trace("feasible", (direct[0], direct[-1]), 4))
    add("unreached_requested_target", False, trace("feasible", cheap[:-1], 5))
    add("closed_set_omits_successor", False, trace("unreachable", witness="1"))
    add("closed_set_contains_goal", False, trace("unreachable", witness="31"))
    add("closed_set_omits_seed", False, trace("unreachable", witness="0"))
    add("different_expected_price", False, minimum, palette=model.replace("shared:5", "shared:6"))
    add("different_expected_target", False, minimum, palette=model.replace("|target|", "|a|"))
    add("duplicate_rule", False, minimum, palette=model + ",shared:5")
    add("unsigned_cost_required", False, minimum, palette=model.replace("shared:5", "shared:-1"))

    changed = request.replace("0227", "0226")
    reviewed_change = capability.replace(request, changed)
    add("stale_source_and_witness_binding", False, minimum, query=changed, rule=reviewed_change)
    fake = capability.replace("1401|10000400", "1401|10000300")
    add("fully_rebound_invalid_chart", False, minimum.replace(capability, fake), rule=fake)
    add("trailing_authority_flag", False, minimum + "^admitted")
    for malformed in (model + "|free:target", model + ",direct_a:4",
                      model.replace("shared:5", "shared:05")):
        try:
            planner.read_model(malformed)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid independent acquisition model accepted")

    # Reuse literal inputs across cases so each theorem is about its own submitted data.
    values = {}
    definitions = []
    checks = []
    for label, valid, inputs in cases:
        refs = []
        for value in inputs:
            if value not in values:
                symbol = f"input{len(values)}"
                values[value] = symbol
                definitions.append(f"def {symbol} : String := {corpus.lean_literal(value)}")
            refs.append(values[value])
        args = " ".join(refs)
        if valid:
            checks.extend((f"theorem {label} : PlanAccepted {args} := by decide",
                           f"example : ParsedVerdict {args} := plan_sound {args} {label}"))
        else:
            checks.append(f"theorem {label} : ¬ PlanAccepted {args} := by decide")
    body = "\n".join([f"import {planner.MODULE}", f"open {planner.MODULE}",
                      "set_option maxRecDepth 32768", "set_option maxHeartbeats 12000000",
                      "namespace PlanCertificateRegression", *definitions, *checks,
                      "end PlanCertificateRegression"])
    planner.check_module()
    checked = corpus.run_lean(body)
    if checked.returncode:
        raise AssertionError(checked.stdout + checked.stderr)
    axioms = planner.replay(request, capability, model, minimum)
    return {"status": "PASS", "checks": len(cases), "proved_acceptances": sum(c[1] for c in cases),
            "proved_rejections": sum(not c[1] for c in cases), "minimum_shared_cost": 5,
            "feasible_direct_cost": 8, "zero_cap": "unresolved", "axioms": axioms}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    result = json.dumps(run(), indent=2) + "\n"
    if args.output:
        args.output.write_text(result, encoding="utf-8", newline="\n")
    print(result, end="")


if __name__ == "__main__":
    main()
