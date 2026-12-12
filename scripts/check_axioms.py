"""Check the 30 axiom reports printed by Lean for the public entry point."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(output):
    source = (ROOT / "lean/AllResults.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    if len(names) != 30 or len(set(names)) != 30:
        raise ValueError("Expected 30 distinct declarations in AllResults.lean")
    reports = {}
    for name, entries in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", output):
        if name in reports:
            raise ValueError(f"Duplicate report for {name}")
        reports[name] = {item.strip() for item in entries.split(",")}
    if set(reports) != set(names):
        raise ValueError(f"Missing or unexpected reports: {sorted(set(reports) ^ set(names))}")
    for name in names:
        if reports[name] != AXIOMS:
            raise ValueError(f"{name} depends on {sorted(reports[name])}")
    print(f"Checked {len(names)} declarations. Axioms: {', '.join(sorted(AXIOMS))}")


if __name__ == "__main__":
    check(sys.stdin.read())
