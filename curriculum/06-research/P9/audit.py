"""Replay the P9 proof audit and structural checks, from a repository checkout."""
import hashlib, json, re, subprocess, sys, zipfile
from pathlib import Path
from xml.etree import ElementTree as ET
import pymupdf

folder = Path(__file__).resolve().parent
root = folder.parents[2]
book = root / 'MathBooks/Research/P9.lean'
s = book.read_text(encoding='utf8')
assert book.read_bytes() == (folder/'P9.lean').read_bytes()
names = re.findall(r'(?m)^theorem (\w+)', s)
assert len(names) == len(set(names)) == 40
audit = (folder/'Audit.lean').read_text(encoding='utf8')
assert names == re.findall(r'(?m)^#print axioms P9\.(\w+)', audit)
assert not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|sorryAx)\b', re.sub(r'(?s)/-!.*?-/', '', s))

def lean(*args):
    p = subprocess.run(['lake','env','lean','-j','2',*args], cwd=root,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = p.stdout.decode('utf-8').replace('\r\n','\n')
    if p.returncode or 'error:' in out or 'warning:' in out:
        raise RuntimeError(out)
    return out

target = '.lake/build/lib/lean/MathBooks/Research/P9.olean'
if '--reports-only' in sys.argv:
    out = (folder/'checks.txt').read_text(encoding='utf8')
else:
    (root/target).parent.mkdir(exist_ok=True, parents=True)
    lean('-o',target,'MathBooks/Research/P9.lean')
    out = lean('curriculum/06-research/P9/Audit.lean')
    (folder/'checks.txt').write_bytes(out.encode())
lines = [line for line in out.splitlines() if 'depends on axioms' in line or 'does not depend on any axioms' in line]
assert len(lines) == len(names), lines
permitted = {'propext','Classical.choice','Quot.sound'}
used = set()
for n, line in zip(names, lines):
    assert "'P9."+n+"'" in line, line
    assert re.search(r'(?m)^P9\.'+n+r'\b',out)
    if '[' in line:
        used.update(line.split('[')[1].split(']')[0].split(', '))
        assert set(line.split('[')[1].split(']')[0].split(', ')) <= permitted, line
    else:
        assert 'does not depend on any axioms' in line
header = (f"{(root/'lean-toolchain').read_text().strip()}\n"
          f"P9.lean   SHA256 {hashlib.sha256(book.read_bytes()).hexdigest()}\n"
          f"Lean documentation mode: Verso\nChecked declarations: {len(names)}\n"
          f"Observed dependencies: {', '.join(sorted(used)) or 'none'}\n\n")
(folder/'axioms.txt').write_bytes((header+'\n'.join(lines)+'\n').encode())

with pymupdf.open(folder/'P9.pdf') as d:
    assert len(d)==400 and len(d.get_toc())>=40
    for i,page in enumerate(d,1):
        text = page.get_text()
        assert len(text)>65, (i,text)
        if i>1:
            assert str(i) in text.split()[-4:], (i,text[-60:])
    for n in names:
        # The laboratory follows ten sections; preceding pairs have a plate.
        c = int(re.findall(r'(?m)^# (\d+)\. ', s[:s.index('theorem '+n+' ')])[-1])
        page = 13+11*(c-1)+(c-1)//2+10
        assert n in d[page-1].get_text(), (n,page)

with zipfile.ZipFile(folder/'P9.epub') as z:
    assert z.testzip() is None
    assert z.namelist()[0]=='mimetype' and z.read('mimetype')==b'application/epub+zip'
    for f in z.namelist():
        if f.endswith(('.xhtml','.svg','.opf','.xml')):
            ET.fromstring(z.read(f))
    x=''.join(z.read('EPUB/ch%d.xhtml'%i).decode() for i in range(36))
    assert all('theorem '+n in x for n in names)
    assert all('id="p%d"'%i in x for i in range(2,401))
assert s.count('**Solution.**')==s.count('**Exercise.**')+s.count('**Problem.**')==40
assert len(re.findall(r'(?m)^## Figure \d+ · ',s))==16
assert len(re.findall(r'(?m)^## Lean · ',s))==32
def sha(f):
    return hashlib.sha256((folder/f).read_bytes()).hexdigest()
data = dict(language='en', status='draft', code='P9', target_pdf_pages=400,
            formalization='selected finite results and conditional steps only',
            chapters=32, solutions=40, figures=16, pdf_pages=400, theorems=len(names),
            toolchain=(root/'lean-toolchain').read_text().strip(),
            libraries={a['name']:a['rev'] for a in json.loads((root/'lake-manifest.json').read_text())['packages']
                       if a['name'] in ('verso','mathlib')},
            sha256={f:sha(f) for f in ['P9.lean','Audit.lean','P9.pdf','P9.html','P9.epub','checks.txt','axioms.txt','book.py','figures.py']})
(folder/'edition.json').write_bytes((json.dumps(data,indent=2)+'\n').encode())
print('P9 checks passed for the selected declarations, their dependencies and the reading editions.')
