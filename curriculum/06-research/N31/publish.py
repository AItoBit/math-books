"""Rebuild N31 with Node.js, then verify every Lean theorem."""
from pathlib import Path
import subprocess
subprocess.run(["node", str(Path(__file__).with_name("publish.js"))], check=True)
