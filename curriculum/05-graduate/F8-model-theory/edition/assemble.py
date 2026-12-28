from pathlib import Path
import json,re,sys
def read(p): return Path(p).read_text(encoding="utf-8").strip()
def write(p,s):Path(p).write_text(s,encoding='utf-8')
base=read("orig.lean")
preface=read("preface.txt")
assert '# Relational embeddings' in base
base=base[:base.index('# Model Theory')]+preface+'\n\n'+base[base.index('# Relational embeddings'):]

def extract(s):
    sections=[]
    for i,t in enumerate(re.split(r'(?ms)/-!\s*(.*?)\s*-/',s)):
        if not t.strip():continue
        if i%2==0:
            if sections: sections[-1][1].append(('code',t.strip()))
        else:
            for p in re.split(r'\n\s*\n',t.strip()):
                if p.startswith('# '):sections.append((p[2:].strip(),[]))
                else: sections[-1][1].append(('head' if p.startswith('## ') else 'text',p.removeprefix('## ').replace('**','').replace(chr(96),'').replace('\n',' ')))
    return sections
def clean(t):
    # Protect math delimiters and declaration names from the Verso parser.
    return re.sub(r'cl\(\{2\}\)|\[a\]|[\w₀-₉.]*_[\w₀-₉.]+',lambda m:chr(96)+m[0]+chr(96),t)
units=[]
for f in ['structures','models','applications']:
    for u in re.split(r'(?m)^@@ ',read(f+'.txt'))[1:]:
        h,t=u.strip().split('\n',1)
        mod,title=h.split(' | ')
        paras=[]
        for par in re.split(r'\n\s*\n',t.strip()):
            par=par.strip().replace('\n',' ')
            if par.startswith('## '): paras.append(('head',par[3:]))
            else:paras.append(('text',par))
        units.append((mod,title,paras))
if len(sys.argv)==1:assert len(units)==34,len(units)
sections=[('',title,blocks) for title,blocks in extract(base)]
sections[0]=('',"Before the first proof",sections[0][2])
lean=base+'\n\n'
for mod,title,blocks in units:
    body='\n\n'.join(('## ' if tag=='head' else '')+clean(text) for tag,text in blocks)
    lean+='/-!\n# '+title+'\n\n'+body+'\n\n[Mathlib.ModelTheory.'+mod+'](books/ModelTheory/#proof-'+mod+').\n-/\n\n'
    sections.append((mod,title,blocks))
end='\n\n'.join(read(f+'.lean') for f in ['Los','Maximal','extensions'])
sections.extend(('',t,b) for t,b in extract(end))
lean+=end+'\n'
lean=lean.replace('## How to use this volume','[Course and library proofs](books/ModelTheory/) · [PDF](books/ModelTheory/ModelTheory.pdf) · [EPUB](books/ModelTheory/ModelTheory.epub)\n\n## How to use this volume',1)
write('ModelTheory.lean',lean)
write('chapters.json',json.dumps(sections,ensure_ascii=False,indent=1))
print('Chapters',len(sections),'units',len(units),'words',len(lean.split()))
# Keep the independently edited introductory chapters available as a live import.
imports='import MathBooks.ModelTheory\n\nset_option doc.verso.suggestions false\nset_option warningAsError true\n\n'
opening=lean[lean.index('/-!'):lean.index('# Relational embeddings')]
start=lean.index('/-!\n# '+units[0][1])
write('ModelTheoryCourse.lean',imports+opening+'[Read the opening chapters](MathBooks/ModelTheory/).\n-/\n\n'+lean[start:])
