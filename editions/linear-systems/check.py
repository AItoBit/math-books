"""Run from the root after building MathBooks.LinearSystems."""
import re
import subprocess
from pathlib import Path

source = Path("MathBooks/LinearSystems.lean").read_text(encoding="utf-8")
if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b", source):
    raise SystemExit("Disallowed proof shortcut in LinearSystems.lean")

names = []
scope = []
for line in source.splitlines():
    if m := re.match(r"^namespace (\S+)", line):
        scope.append(m.group(1))
    elif m := re.match(r"^end (\S+)", line):
        if scope and m.group(1) == scope[-1]:
            scope.pop()
    elif m := re.match(r"^(?:@\[[^]]+\] )?(?:theorem|lemma) (\S+)", line):
        names.append(".".join([*scope, m.group(1)]))

if not names or len(set(names)) != len(names):
    raise SystemExit("Missing or repeated names in the audit")
commands = "import MathBooks.LinearSystems\n" + "".join(
    f"#print axioms {n}\n" for n in names
)
run = subprocess.run(["lake", "env", "lean", "--stdin"], input=commands,
                     text=True, capture_output=True)
print(run.stdout)
print(run.stderr)
run.check_returncode()
allowed = {"Classical.choice", "propext", "Quot.sound"}
reports = {}
for match in re.finditer(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", run.stdout):
    deps = {d.strip() for d in (match[2] or "").split(",") if d.strip()}
    if deps - allowed:
        raise SystemExit(f"Unexpected dependencies for {match[1]}: {deps - allowed}")
    reports[match[1]] = deps
if set(names) != set(reports):
    raise SystemExit(f"Incomplete axiom report: {set(names) ^ set(reports)}")
print(f"Checked dependencies for {len(names)} named results.")
