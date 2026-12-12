"""Verify every computational assertion with the Python standard library."""
from pathlib import Path
import subprocess
import sys


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    here = Path(__file__).resolve().parent
    for name in ("local.py", "graph.py", "layers.py"):
        print("Checking", name, flush=True)
        subprocess.run([sys.executable, "-I", "-B", str(here / name)], check=True)
    print("All checks passed.")


if __name__ == "__main__":
    main()
