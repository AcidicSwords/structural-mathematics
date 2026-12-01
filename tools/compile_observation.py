"""Construct a candidate certificate for finite prime-integral rational matrix input."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.observation_compiler import Budget, Refused, Unresolved, compile_source, decimal_integer
from tools.compile_research_corpus import unique_fields


def load_bytes(raw):
    try:
        return json.loads(raw, object_pairs_hook=unique_fields, parse_int=decimal_integer)
    except RecursionError as exc:
        raise Unresolved("Input exceeds the runtime JSON nesting allowance") from exc


def save_json(path, value):
    """Publication replaces the destination only after exact construction succeeds."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile("w", encoding="utf-8", newline="\n", dir=path.parent,
                            prefix=path.name + ".", suffix=".tmp", delete=False) as writer:
        temporary = Path(writer.name)
        try:
            json.dump(value, writer, indent=2, allow_nan=False)
            writer.write("\n")
        except BaseException:
            writer.close()
            temporary.unlink(missing_ok=True)
            raise
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--budget", type=int, default=2_000_000)
    parser.add_argument("--max-bits", type=int, default=4096)
    args = parser.parse_args()
    if min(args.budget, args.max_bits) < 0:
        parser.error("Resource limits must be nonnegative")
    if args.source.resolve() == args.output.resolve():
        parser.error("Source and certificate must have distinct paths")
    try:
        source = load_bytes(args.source.read_bytes())
        cert = compile_source(source, Budget(args.budget, args.max_bits))
        save_json(args.output, cert)
    except Unresolved as exc:
        print(json.dumps({"status": "unresolved", "reason": str(exc)}))
        return 3
    except (Refused, ValueError, OSError) as exc:
        print(json.dumps({"status": "refused", "reason": str(exc)}))
        return 2
    print(json.dumps({"status": "candidate", "rank": cert["rank"],
                      "smith_exponents": cert["smith"]["exponents"],
                      "alphabet_generators": len(cert["alphabet"]["generators"]) if cert["alphabet"] else 0}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
