"""Extract direct references among the numbered theorems of F24 with Lean 4.36."""
from pathlib import Path
import subprocess, json, hashlib
assert __debug__, "Run without Python optimization"
root = Path(__file__).resolve().parent
audit = json.loads((root/"audit.json").read_text(encoding="utf-8"))
src = (root/"F24.lean").read_bytes()
assert hashlib.sha256(src).hexdigest() == audit["source_sha256"]
names = list(audit["dependencies"])
query = """
open Lean
run_cmd do
  let env ← getEnv
  let names : List Name := [""" + ",".join("`" + n for n in names) + """]
  for n in names do
    let some c := env.find? n | throwError "missing declaration {n}"
    let some body := c.value? true | throwError "no body for {n}"
    for (tag, expr) in [("type", c.type), ("proof", body)] do
      for d in expr.getUsedConstants do
        if names.contains d then
          IO.println s!"edge {n} {tag} {d}"
    IO.println s!"seen {n}"
"""
cmd = src.decode().replace("import Std", "import Std\nimport Lean.Elab.Command", 1)
run = subprocess.run(["lean", "--stdin"], input=cmd + query, capture_output=True,
                     encoding="utf-8")
if run.returncode:
    raise SystemExit(run.stdout+run.stderr)
seen = []
edges = []
for line in run.stdout.splitlines():
    if line.startswith("seen "):
        seen.append(line.split()[1])
    elif line.startswith("edge "):
        _, user, tag, dep = line.split()
        edges.append((user,tag,dep))
    else:
        raise ValueError(line)
assert seen == names
sample = {"F24." + n for n in ("least", "boundary", "reuse", "simulate", "conservative")}
assert {(x, tag, y) for x, tag, y in edges if x in sample and y in sample} == {
    ("F24.reuse", "proof", "F24.boundary"),
    ("F24.simulate", "proof", "F24.least"),
    ("F24.conservative", "proof", "F24.reuse"),
    ("F24.conservative", "proof", "F24.simulate"),
}
assert {y for x, tag, y in edges if x == "F24.inlined" and tag == "proof"} == {
    "F24.least", "F24.reuse"
}
print("user\tpart\tprerequisite")
for edge in sorted(set(edges)):
    print("\t".join(edge))
