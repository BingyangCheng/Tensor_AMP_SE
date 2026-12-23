#!/usr/bin/env python3
"""Reject common placeholders in source; NOT a Lean parser or theorem checker."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
standalone = root / "standalone/TensorAMP.lean"
module_names = re.findall(r"^import (AmpLean\.\S+)$", (root / "AmpLean.lean").read_text(encoding="utf-8"), re.M)
modules = [root / (name.replace(".", "/") + ".lean") for name in module_names]
license_text = (root.parent / "LICENSE").read_text(encoding="utf-8").rstrip()
header = (
    f"/-\n{license_text}\n-/\n\n"
    "import Mathlib\n\n"
    "/-! State evolution for tensor AMP (Theorem 4.3, arXiv:2612.32051).\n"
    "This file combines the AmpLean modules and uses Lean and mathlib v4.19.0. -/\n\n"
)
seen = set()
bodies = []
for name, path in zip(module_names, modules):
    source = path.read_text(encoding="utf-8")
    dependencies = set(re.findall(r"^import (AmpLean\.\S+)$", source, re.M))
    if not dependencies <= seen:
        raise SystemExit(f"Internal dependency missing or out of order in {name}: {sorted(dependencies - seen)}")
    bodies.append(re.sub(r"^import (?:Mathlib|AmpLean\.\S+)\n", "", source, flags=re.M).strip())
    seen.add(name)
expected = header + "\n\n".join(bodies)
trust_check = (root / "AmpLean/TrustCheck.lean").read_text(encoding="utf-8")
expected += "\n\n" + trust_check.removeprefix("import AmpLean\n").strip() + "\n"
if standalone.read_text(encoding="utf-8") != expected:
    raise SystemExit("Standalone source is out of sync with the modules and TrustCheck.")
paths = [root / "AmpLean.lean", *sorted((root / "AmpLean").glob("*.lean")), standalone]
for path in paths:
    text = path.read_text(encoding="utf-8")
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    bad = re.findall(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", text)
    if bad:
        raise SystemExit(f"Forbidden placeholder or trust shortcut in {path}: {bad}")
print("LEXICAL_CHECK_PASS: no listed placeholders in source. This is not compilation.")
print("STANDALONE_SYNC_PASS: single-file source matches the imported modules.")
