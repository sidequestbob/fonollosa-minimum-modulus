"""Replay this referee's audit. Requires only the Python standard library.

Use --compare to also check every layer row against the author's builder.
The numerical artifact in ../checks/layers.json is the sole proof input
consumed by the independent checks without that flag.
"""
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MANUSCRIPT = ROOT.parent/"checks"


def hashes():
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest().upper()
            for p in sorted(MANUSCRIPT.iterdir())
            if p.suffix in {".tex", ".py", ".json"}}


def main():
    before = hashes()
    jobs = {"check_cuts.py": "cuts", "check_rows.py": "rows",
            "check_local.py": "local", "check_incidence.py": "incidence",
            "search_small.py": "census", "check_layers.py": "layers"}
    for script, key in jobs.items():
        extra = ["--compare"] if key == "layers" and "--compare" in sys.argv else []
        cmd = [sys.executable, "-I", "-B", str(ROOT/script), *extra]
        result = subprocess.run(cmd, check=True, stdout=subprocess.PIPE, text=True)
        print(script, "passed", result.stdout.strip().splitlines()[-1], flush=True)
        (ROOT/f"{key}-output.txt").write_text(result.stdout, encoding="ascii")
    current = hashes()
    if current != before:
        print("Inputs changed during verification:",
              sorted(k for k in current.keys()|before.keys() if current.get(k) != before.get(k)))
        raise SystemExit(1)
    lines = [f"{value} {name}\n" for name, value in current.items()]
    (ROOT/"verified.txt").write_text("".join(lines), encoding="ascii")


if __name__ == "__main__":
    main()
