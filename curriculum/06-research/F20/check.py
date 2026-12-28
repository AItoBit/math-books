"""Replay F20, including documentation, and audit every named proof."""
import hashlib, re, subprocess
from pathlib import Path
here = Path(__file__).resolve().parent
src = (here / 'F20.lean').read_bytes()
ext = here / 'Further.lean'
if ext.exists():
    src = src.rstrip() + b'\n\n' + ext.read_bytes()
body = re.sub(r'/-!.*?-/', '', src.decode(), flags=re.S)
if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b',body):
    raise ValueError('Untrusted proof command')
names = ['F20.'+s for s in re.findall(r'^(?:theorem|lemma) (\S+)',body,re.M)]
queries = ''.join('#print axioms '+n+'\n' for n in names)
print('F20 audit',hashlib.sha256(src).hexdigest(),flush=True)
subprocess.run(['lean','--version'],check=True)
p = subprocess.run(['lean','-Ddoc.verso=true','-DwarningAsError=true','--stdin'],
    input=src.decode()+'\n'+queries,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(p.stdout,flush=True)
p.check_returncode()
records = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",p.stdout,re.M)
if not names or [a for a,b in records]!=names:
    raise ValueError('Incomplete axiom report')
for name, deps in records:
    if deps and set(deps.split(', '))-{'propext','Classical.choice','Quot.sound'}:
        raise ValueError((name,deps))
print('F20 checked',len(names),flush=True)
