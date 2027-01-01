"""Compile the Chapter 58 finite census and reject unexpected axiom dependencies."""
from pathlib import Path
import re
import subprocess

source = Path(__file__).with_name("SignCensus.lean")
result = subprocess.run(["lean", str(source)], check=True, text=True, capture_output=True)
if result.stderr:
    raise RuntimeError(result.stderr)
expected = ["enumeration", "histogram", "moments", "deflated", "aligned"]
lines = result.stdout.splitlines()
if len(lines) != len(expected):
    raise ValueError(f"Unexpected axiom output: {result.stdout}")
for name, line in zip(expected, lines):
    match = re.fullmatch(
        r"'C26\.SignCensus\." + name +
        r"' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
    if not match:
        raise ValueError(f"Unexpected report: {line}")
    dependencies = set(match[1].split(", ")) if match[1] else set()
    if not dependencies <= {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"{name} uses {dependencies}")
print(result.stdout, end="")
