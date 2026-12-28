"""Run in the edition directory. The web reader and EPUB contain the complete proof archive."""
from pathlib import Path
from zipfile import ZipFile
import json,hashlib,re,subprocess
import xml.etree.ElementTree as ET
import sys
src = Path('ModelTheory.lean').read_bytes()
report=json.loads(Path('audit.json').read_text())
assert hashlib.sha256(src).hexdigest()==report['sha256']
assert not re.search(rb'\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|unsafe)\s+',src,re.M)
names=report['targets']
assert len(set(names))==len(names)==len(re.findall(rb'^(?:theorem|lemma) ',src,re.M))
probe=src.decode()+'\n'+''.join('#print axioms '+n+'\n' for n in names)
p=subprocess.run(['lean','-Ddoc.verso=true','-DwarningAsError=true','--stdin'],input=probe,text=True,capture_output=True)
if p.returncode:sys.exit(p.stdout+p.stderr)
for n in names:
    line=re.search("^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",p.stdout,re.M)
    assert line, n
    deps=sorted(x.strip() for x in (line[1] or '').split(',') if x.strip())
    assert deps==report['axioms'][n] and set(deps)<={'Classical.choice','Quot.sound','propext'},n
print('Lean verified',len(names),'theorems')
modules=json.loads(Path('modules.json').read_text())
with ZipFile('ModelTheory.epub') as z:
    assert z.testzip() is None and z.infolist()[0].filename=='mimetype'
    for n in z.namelist():
        if not n.endswith(('xhtml','xml','opf')):continue
        root=ET.fromstring(z.read(n))
        for tag in root.iter():
            if 'href' in tag.attrib:assert 'EPUB/'+tag.attrib['href'] in z.namelist()
    for name,blob in modules.items():
        tree=ET.fromstring(z.read('EPUB/proof-'+name[:-5]+'.xhtml'))
        data=tree.find('.//{*}code').text.encode()
        assert hashlib.sha1(('blob %s\0'%len(data)).encode()+data).hexdigest()==blob,name
        assert not re.search(rb'\b(?:sorry|admit|sorryAx)\b|^\s*axiom\s+',data,re.M),name
        if '--extract' in sys.argv:
            Path('mathlib').mkdir(exist_ok=True)
            (Path('mathlib')/name).write_bytes(data)
print('EPUB links and original Git blobs checked for',len(modules),'Mathlib modules')
if '--print' in sys.argv:
    import fitz
    d=fitz.open('ModelTheory.pdf')
    assert len(d)==450 and all(p.get_text().strip() for p in d)
    links=[l for p in d for l in p.get_links()]
    for l in links:
        i=l.get('page')
        assert (1<=int(i)<=450 if isinstance(i,str) else 0<=i<450)
    print(len(d),'pages and',len(links),'internal links')
