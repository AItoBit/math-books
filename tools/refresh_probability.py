"""Synchronize the study edition, chapter tables and counts after a verified build.

Run tools/print_courses.py first and supply the report from tools/third_year.py.
"""
from pathlib import Path
from base64 import b64encode
from hashlib import sha256
from html import escape
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import json
import re

from third_year import ROOT, inventory
from third_year_figures import svg, FIGURES, EXTRA

YEAR = ROOT / 'Year 3'
ARCHIVE = YEAR / 'Year3_Study_Project.zip'
FILE = 'MathBooks/Probability.lean'
SITE = 'https://aitobit.github.io/math-books/'


def study(src, chapters, deps):
    pieces = re.split(r'^/-!\s*## \d+\. [^\n]+', src, flags=re.M)
    intro = pieces.pop(0).split('# Probability and measure')[1].split('-/')[0]
    sections = [intro] + pieces
    labels = ['Reading routes']
    blocks = []
    audit = ['<p>Names and axiom dependencies for this volume. Run the checks in README.md to reproduce the index.</p>']
    art = ROOT / 'web/probability'
    figures = json.loads((art/'figures.json').read_text(encoding='utf-8'))
    for i, part in enumerate(sections):
        body = []
        if i:
            title = chapters[i-1]['heading']
            labels.append(f'{i}. {title}')
            audit.append(f'<h3><a href="#Probability/{i}">{escape(title)}</a></h3>')
            for name in chapters[i-1]['names']:
                a = ', '.join(deps['Probability.'+name]) or 'None'
                audit.append(f'<div class="dep"><code>{name}</code> <small>{a}</small></div>')
            if i in (1,12) or str(i) in figures:
                if i in (1,12):
                    raw = svg('Probability' if i == 1 else 'ProbabilityPanel').encode()
                    desc = (FIGURES if i == 1 else EXTRA)['Probability'][2]
                else:
                    raw = (art/f'{i}.svg').read_bytes()
                    desc = figures[str(i)][1]
                img = b64encode(raw).decode('ascii')
                body.append(f'<figure><img style="width:100%" alt="{escape(title)}" '
                            f'src="data:image/svg+xml;base64,{img}"><figcaption>{escape(desc)}</figcaption></figure>')
        for item in part.split('/-!'):
            doc, _, code = item.partition('-/')
            folding = False
            for para in re.split(r'\n\s*\n',doc.strip()):
                plain = ' '.join(para.split())
                plain = re.sub(r'\\([\\_\[\]{}*])',r'\1',plain)
                label = re.match(r'(Lemma|Example|Theorem|Exercise|Corollary|Workshop|Proof|Solution|Hint|Definition|Scope|Reading note|Reading routes|Conventions|Prerequisites)\. ',plain)
                if label:
                    tag = label[1]
                    if folding:
                        body.append('</details>')
                        folding = False
                    if tag in ('Hint','Solution','Proof'):
                        body.append(f'<details><summary>{tag}</summary>')
                        folding = True
                    else:
                        body.append(f'<b>{tag}</b>')
                    plain = plain[label.end():]
                if plain:
                    body.append('<p>'+escape(plain)+'</p>')
            if folding:
                body.append('</details>')
            if code.strip():
                body.append('<details><summary>Lean 4</summary><pre><code>'+escape(code.strip())+'</code></pre></details>')
        blocks.append(''.join(body))
    assert len(labels) == len(chapters)+1
    return dict(m='Probability', title='Probability and Measure', sem=1,
                names=labels+['Verification'], html=blocks+[''.join(audit)])


def refresh(report):
    books = inventory()
    chapters = books['Probability']['chapters']
    names = [name for c in chapters for name in c['names']]
    src = (ROOT / FILE).read_text(encoding='utf-8')
    route = json.loads((ROOT/'tools/print-map/Probability.json').read_text())
    assert sha256(src.encode()).hexdigest() == route['source']
    assert set(names) == set(route['results'])
    assert report['books'] == books
    deps = {n.removeprefix('MathBooks.'): a for n,a in report['axioms'].items()}
    assert set(deps) == {m+'.'+n for m,b in books.items() for c in b['chapters'] for n in c['names']}
    count = sum(len(b['chapters']) for b in books.values())
    texts = [(ROOT/f'MathBooks/{m}.lean').read_text(encoding='utf-8') for m in books]
    def activities(key):
        return sum(len(re.findall('^'+key+r'\. ',s,re.M)) for s in texts)
    def numbers(s):
        s = re.sub(r'\d+ chapters and [\d,]+ named Lean proofs',f'{count} chapters and {len(deps)} named Lean proofs',s)
        s = re.sub(r'(?<=Each of the )\d+ exercises and \d+ workshops',f'{activities("Exercise")} exercises and {activities("Workshop")} workshops',s)
        s = re.sub(r'\d+ chapters, [\d,]+ named Lean results, \d+ exercises and \d+ workshops',f'{count} chapters, {len(deps)} named Lean results, {activities("Exercise")} exercises and {activities("Workshop")} workshops',s)
        s = re.sub(r'The \d+ chapters include [\d,]+ named results',f'The {count} chapters include {len(deps)} named results',s)
        s = re.sub(r'(MathBooks/Probability/\) — )\d+ chapters',rf'\g<1>{len(chapters)} chapters',s)
        s = re.sub(r'((?:MathBooks/Probability/\)|MathBooks/Probability.lean\)) \| )\d+ \| \d+ \|',rf'\g<1>{len(chapters)} | {len(names)} |',s)
        return re.sub(r'\[\d+ pages\](?=\((?:Semester%201/)?Probability.pdf\))',f'[{route["pages"]} pages]',s)

    for p in (ROOT/'MathBooks.lean', ROOT/'README.md', YEAR/'README.md',YEAR/'Semester 1/README.md'):
        s = numbers(p.read_text(encoding='utf-8'))
        if p.parent.name == 'Semester 1':
            rows = []
            for j,c in enumerate(chapters,1):
                pg = route['chapters'][j-1]
                rows.append(f'{j}. [{c["heading"]}]({SITE}MathBooks/Probability/?chapter={j}) · '
                            f'[PDF p. {pg}](Probability.pdf#page={pg}) · '
                            f'[{len(c["names"])} results]({SITE}verification/#Probability-{j})')
            s = re.sub(r'(?<=## Probability and Measure\n\n).*?(?=\n\n## )','\n'.join(rows),s,flags=re.S)
        p.write_text(s,encoding='utf-8')
    with ZipFile(ARCHIVE) as old:
        files = {path:old.read(path) for path in old.namelist()}
    def get(f):
        return files['Year3/'+f].decode('utf-8').replace('\r\n','\n')
    def set_text(f,text):
        files['Year3/'+f] = text.encode('utf-8')
    html = get('Year3_Study.html')
    a, rest = html.split('const data=',1)
    data, end = json.JSONDecoder().raw_decode(rest)
    index = next(i for i,b in enumerate(data) if b['m']=='Probability')
    data[index] = study(src,chapters,deps)
    js = json.dumps(data,ensure_ascii=False,separators=(',',':')).replace('</',r'<\/')
    set_text('Year3_Study.html',a+'const data='+js+rest[end:])
    set_text(FILE,src)
    set_text('axioms.json',json.dumps(deps,ensure_ascii=False,indent=2)+'\n')
    set_text('MathBooks.lean',numbers(get('MathBooks.lean')))
    set_text('README.md',numbers(get('README.md')))
    md = get('Verification.md')
    md = re.sub(r'comprises [\d,]+ named results',f'comprises {len(deps)} named results',md)
    md = re.sub(r'checked \d+ named results',f'checked {len(deps)} named results',md)
    md = re.sub(r'no axioms for \d+ results',f'no axioms for {sum(not a for a in deps.values())} results',md)
    rows = ['## Probability and Measure','',f'Source digest · `{route["source"]}`','']
    lines = {m[1]:src.count('\n',0,m.start())+1 for m in re.finditer(r'^(?:theorem|lemma) (\w+)',src,re.M)}
    for j,c in enumerate(chapters,1):
        rows += [f'### [{j}. {c["heading"]}]({SITE}MathBooks/Probability/?chapter={j})','',
                 '| Lean result | Axioms |','| --- | --- |']
        for n in c['names']:
            ax = ', '.join(deps['Probability.'+n]) or 'None'
            rows.append(f'| [`{n}`]({FILE}#L{lines[n]}) | {ax} |')
        rows.append('')
    set_text('Verification.md',md[:md.index('## Probability and Measure')]+'\n'.join(rows)+'\n'+md[md.index('## General Topology'):])
    with ZipFile(ARCHIVE,'w') as new:
        for name, body in files.items():
            new.writestr(ZipInfo(name,(2026,1,1,0,0,0)),body,compress_type=ZIP_DEFLATED,compresslevel=9)
    print(f'{len(chapters)} chapters, {len(names)} results. Year 3 has {len(deps)} results.')


if __name__ == '__main__':
    refresh(json.loads((ROOT/'.lake/build/third-year.json').read_text(encoding='utf-8')))
