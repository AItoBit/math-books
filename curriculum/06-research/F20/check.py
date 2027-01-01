"""Replay F20, including documentation, and audit every named proof."""
import hashlib, re, subprocess, sys, os
from pathlib import Path
here = Path(__file__).resolve().parent
src = (here / 'F20.lean').read_bytes()
canonical = here.parents[2] / 'MathBooks/Research/F20.lean'
if canonical.exists() and src != canonical.read_bytes():
    raise ValueError('F20 source copies diverged')
body = re.sub(r'/-!.*?-/', '', src.decode(), flags=re.S)
if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b',body):
    raise ValueError('Untrusted proof command')
names = ['F20.'+s for s in re.findall(r'^(?:theorem|lemma) (\S+)',body,re.M)]
queries = ''.join('#print axioms '+n+'\n' for n in names)
print('F20 audit',hashlib.sha256(src).hexdigest(),flush=True)
lean = os.environ.get('LEAN', 'lean')
version = subprocess.check_output([lean,'--version'],text=True).strip()
print(version,flush=True)
required = (Path(__file__).resolve().parents[2] / "lean-toolchain").read_text().strip().rsplit(":", 1)[1].removeprefix("v")
if f"version {required}," not in version:
    raise ValueError(version)
p = subprocess.run([lean,'-Ddoc.verso=true','-DwarningAsError=true','--stdin'],
    input=src.decode()+'\n'+queries,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(p.stdout,flush=True)
p.check_returncode()
records = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",p.stdout,re.M)
if not names or [a for a,b in records]!=names:
    raise ValueError('Incomplete axiom report')
for name, deps in records:
    if deps and set(deps.split(', '))-{'propext','Classical.choice','Quot.sound'}:
        raise ValueError((name,deps))
used = sorted({dep for _, deps in records if deps for dep in deps.split(', ')})
lines = [s for s in p.stdout.splitlines() if s.startswith("'F20.")]
summary = [version, 'F20.lean   SHA256 ' + hashlib.sha256(src).hexdigest(),
           'Lean documentation mode: Verso', f'Checked declarations: {len(names)}',
           'Observed dependencies: ' + (', '.join(used) or 'none'), '']
audit = here/'axioms.txt'
if '--write' in sys.argv:
    audit.write_text('\n'.join(summary+lines)+'\n',encoding='utf-8')
elif audit.read_text(encoding='utf-8').splitlines()[1:] != (summary+lines)[1:]:
    raise ValueError('Stale F20 axiom report. Review the changes and rerun with --write.')
print('F20 checked',len(names),flush=True)
