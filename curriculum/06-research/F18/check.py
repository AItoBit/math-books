"""Check the F18 source and print the actual, reproducible Lean audit."""
import hashlib
import re
import subprocess
from pathlib import Path

folder = Path(__file__).resolve().parent
src = (folder / 'F18.lean').read_text(encoding='utf-8')
version = subprocess.check_output(['lean','--version'], text=True).strip()
if 'version 4.36.0,' not in version:
    raise RuntimeError(version)
body = re.sub(r'/-!.*?-/', '', src, flags=re.S)
if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b', body):
    raise ValueError('Untrusted declaration')
names = ['F18.' + x for x in re.findall(r'^(?:theorem|lemma) (\w+)', body, re.M)]
assert names and len(set(names)) == len(names)
cmd = ['lean', '-Ddoc.verso=true', '-DwarningAsError=true', '--stdin']
queries = ''.join(f'#print axioms {n}\n' for n in names)
proc = subprocess.run(cmd, input=src+'\n'+queries, capture_output=True, text=True)
if proc.returncode:
    print(proc.stderr, proc.stdout, flush=True)
    proc.check_returncode()
records = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",proc.stdout,re.M)
if [r[0] for r in records] != names:
    raise ValueError(proc.stdout)
used = {a.strip() for _, xs in records if xs for a in xs.split(',')}
if used - {'propext','Classical.choice','Quot.sound'}:
    raise ValueError(used)
report = (version+'\nF18.lean   SHA256 '+hashlib.sha256(src.encode()).hexdigest()+
          '\nLean documentation mode: Verso\nChecked declarations: '+str(len(names))+
          '\nObserved dependencies: '+', '.join(sorted(used))+'\n\n'+proc.stdout.strip()+'\n')
print('F18-AUDIT-BEGIN\n'+report+'F18-AUDIT-END',flush=True)
if (folder.parents[2]/'MathBooks/Research/F18.lean').read_text(encoding='utf-8') != src:
    raise ValueError('F18 authoring source and reading copy differ')
if (folder/'axioms.txt').read_text(encoding='utf-8') != report:
    raise ValueError('Stale F18 axiom audit')

# Check the expanded manuscript before refreshing the published copies.
subprocess.run(['python3', str(folder/'preflight.py')], check=True)
