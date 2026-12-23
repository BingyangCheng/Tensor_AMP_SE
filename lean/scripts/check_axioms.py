#!/usr/bin/env python3
"""Check Lean's actual #print axioms output; this script does not compile proofs."""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MAIN = "AmpLean.nativeAMP_theorem_4_3"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms:[ \t]*\[\s*([^\[\]]*?)\s*\]"
    r"|does not depend on any axioms)[ \t]*$", re.MULTILINE
)


def read_report(path, expected):
    seen = {}
    for m in REPORT.finditer(path.read_text(encoding="utf-8")):
        name, body = m.groups()
        if name in seen:
            raise ValueError(f"{path}: duplicate report for {name}")
        axioms = frozenset(x.strip() for x in body.split(",")) if body else frozenset()
        if axioms - ALLOWED:
            raise ValueError(f"{path}: {name} uses unexpected axioms: {sorted(axioms - ALLOWED)}")
        seen[name] = axioms
    if set(seen) != expected:
        raise ValueError(f"{path}: missing {sorted(expected - seen.keys())}; "
                         f"unexpected {sorted(seen.keys() - expected)}")
    return seen


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--main", action="store_true", help="expect only the main theorem")
    ap.add_argument("logs", type=Path, nargs="+", help="one or more Lean transcripts to compare")
    args = ap.parse_args()
    expected = {MAIN}
    if not args.main:
        source = (ROOT / "AmpLean/TrustCheck.lean").read_text(encoding="utf-8")
        targets = re.findall(r"^#print axioms[ \t]+(\S+)[ \t]*$", source, re.MULTILINE)
        expected = set(targets)
        if len(targets) != len(expected) or MAIN not in expected:
            raise ValueError("TrustCheck.lean must list each target once and include the main theorem.")
    first = read_report(args.logs[0], expected)
    for path in args.logs[1:]:
        other = read_report(path, expected)
        if first != other:
            raise ValueError(f"{path}: axiom dependencies differ from {args.logs[0]}")
    print(f"Axiom check passed: {len(first)} declaration(s), {len(args.logs)} transcript(s).")
    print(f"{MAIN}: {', '.join(sorted(first[MAIN])) or '(no axioms)'}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        raise SystemExit(str(exc))
