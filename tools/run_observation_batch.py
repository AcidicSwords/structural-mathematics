"""Open a checked observation model once and evaluate a JSON batch of action words."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.observation_compiler import Budget, Refused, Unresolved, natural
from src.observation_runtime import DEFAULT_MAX_ENTRIES, DEFAULT_MAX_STATES
from src.verified_observation_runtime import open_model, validate_queries
from tools.compile_observation import load_bytes, save_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--queries", type=Path, required=True,
                        help='JSON array of {"state": [...], "word": [...]} or {"code": [...], "word": [...]}')
    parser.add_argument("--certificate", type=Path)
    parser.add_argument("--backend", choices=("auto", "table", "smith", "reduced"), default="auto")
    parser.add_argument("--max-states", type=int, default=DEFAULT_MAX_STATES)
    parser.add_argument("--max-entries", type=int, default=DEFAULT_MAX_ENTRIES)
    parser.add_argument("--budget", type=int, default=2_000_000)
    parser.add_argument("--replay-queries", action="store_true",
                        help="also prove each submitted ground answer through the original Lean checker")
    parser.add_argument("--output", type=Path, help="atomically save the complete report instead of printing it")
    args = parser.parse_args()
    if args.output and args.output.resolve() in {
        path.resolve() for path in (args.source, args.queries, args.certificate) if path
    }:
        parser.error("Choose an output path distinct from all input files")
    try:
        queries = load_bytes(args.queries.read_bytes())
        validate_queries(queries)
        model = open_model(
            args.source.read_bytes(), args.certificate.read_bytes() if args.certificate else None,
            backend=args.backend, budget=Budget(natural(args.budget, "budget")),
            max_states=natural(args.max_states, "max_states"),
            max_entries=natural(args.max_entries, "max_entries"),
        )
        report = model.execute_many(queries, replay_queries=args.replay_queries)
        if args.output:
            save_json(args.output, report)
            print(json.dumps({"status": report["status"], "query_count": report["query_count"],
                              "backend": report["model"]["runtime"]["backend"],
                              "output": str(args.output)}))
        else:
            print(json.dumps(report, indent=2))
    except Unresolved as exc:
        print(json.dumps({"status": "unresolved", "reason": str(exc)}))
        return 3
    except (Refused, ValueError, OSError) as exc:
        print(json.dumps({"status": "refused", "reason": str(exc)}))
        return 2
    except RuntimeError as exc:
        print(json.dumps({"status": "error", "reason": str(exc)}))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
