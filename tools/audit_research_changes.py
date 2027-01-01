"""Compile changed study manuscripts and check each reported axiom by name."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def check_reports(names, output):
    found = []
    for line in output.splitlines():
        if not line.strip():
            continue
        match = REPORT.fullmatch(line)
        if not match:
            raise ValueError(f"Unexpected Lean output: {line}")
        found.append(match[1])
        used = {a.strip() for a in (match[2] or "").split(",") if a.strip()}
        if used - ALLOWED:
            raise ValueError(f"Unapproved axioms: {line}")
    if not names or found != names:
        raise ValueError(f"Expected {names}, received {found}")


def audit(path):
    code = path.stem
    source = path.read_text(encoding="utf-8")
    # These studies have one namespace per volume. Ignore the Verso prose.
    body = re.sub(r"/-.*?-/", "", source, flags=re.S)
    body = re.sub(r"--.*", "", body)
    if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b", body):
        raise ValueError(f"Unreviewed proof escape in {path}")
    names = [code + "." + name for name in re.findall(
        r"^[ \t]*(?:theorem|lemma)\s+([\w'.]+)", body, re.M)]
    print(f"Auditing {path} SHA256 {hashlib.sha256(path.read_bytes()).hexdigest()}", flush=True)
    with tempfile.TemporaryDirectory() as d:
        test = Path(d) / "Audit.lean"
        test.write_text(source + "\n" + "".join(f"#print axioms {n}\n" for n in names),
                        encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(test)], text=True,
                                capture_output=True)
        print(result.stdout, flush=True)
        print(result.stderr, file=sys.stderr, flush=True)
        result.check_returncode()
        check_reports(names, result.stdout)
    print(f"Verified {code}: {len(names)} declarations", flush=True)


def changed(base):
    paths = subprocess.check_output(
        ["git", "diff", "--diff-filter=ACMT", "--no-renames", "--name-only",
         base + "...HEAD", "--", "MathBooks/Research"], text=True)
    for name in paths.splitlines():
        if re.fullmatch(r"MathBooks/Research/(?:N\d+|G30|X8|T12)\.lean", name):
            yield Path(name)


if __name__ == "__main__":
    paths = list(changed(sys.argv[1]))
    if not paths:
        print("No changes to the N-series, G30, X8 or T12 manuscripts.")
    for path in paths:
        audit(path)
