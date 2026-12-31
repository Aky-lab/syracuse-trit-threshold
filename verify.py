"""Run from a checkout."""
from pathlib import Path
import subprocess
import sys
import os

if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("Assertions must be enabled")
base = Path(__file__).resolve().parent
subprocess.run(["lean", "Proof.lean"], cwd=base, check=True)
for path in sorted((base / "checks").glob("*.py")):
    print("Checking", path.name, flush=True)
    subprocess.run([sys.executable, "-B", str(path)], cwd=base, check=True)
