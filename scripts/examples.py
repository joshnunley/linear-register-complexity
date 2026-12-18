"""Run all independent small checks from a clean interpreter. Standard library only."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
if sys.version_info < (3, 11):
    sys.exit("Use Python 3.11 or newer")
for path in sorted((root / "checks").glob("check_*.py")):
    print(path.name, flush=True)
    subprocess.run([sys.executable, "-E", "-B", str(path)], check=True)
