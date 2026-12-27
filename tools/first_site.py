"""Publish the first-year diagrams, downloadable sources and proof registers."""
from html import escape
import re
import shutil
from first_courses import DIR, info, source, manuscript


def stage(out, m):
    report = info(m)
    text, names = manuscript(m)
    folder = out/'verification'/m
    folder.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(DIR/(m+'.json'),folder/'verification.json')
    shutil.copyfile(source(m),folder/(m+'.lean'))
    page = ['<!doctype html><html lang="en"><meta charset="utf-8">',
            '<meta name="viewport" content="width=device-width, initial-scale=1">',
            '<link rel="stylesheet" href="../../books.css">',
            f'<title>Proof index · {m}</title><main class="proof-index">',
            f'<a href="../../read/{m.lower()}/">← Contents</a>',
            '<h1>Proof index</h1>',
            f'<p>{report["toolchain"]} · {sum(d["category"]=="theorem" for d in names.values())} named proofs, '
            f'including {report["items"]["Exercise"]} exercise solutions. The table links each precise statement '
            'to the mathematical discussion and the complete printed proof. The last column lists transitive '
            'axioms. An empty list means the declaration needs none. Definitions introduce notation or data.</p>',
            f'<p><a href="{m}.lean" download>Download the complete Lean source</a> · '
            '<a href="verification.json">Verification report and checksums</a> · '
            f'<a href="../../books/{m}.pdf#page={report["verification"]}">Reproduce the checks</a></p>']
    for i, ch in enumerate(text[1:],1):
        page += [f'<h2 id="chapter-{i}"><a href="../../read/{m.lower()}/{i}/">{i}. {escape(ch["title"])}</a></h2>',
                 f'<p>{escape(ch["scope"])}</p>',
                 '<table><thead><tr><th>Item</th><th>Lean statement</th><th>Text</th>'
                 '<th>Listing</th><th>Axioms</th></tr></thead><tbody>']
        for name,d in report['declarations'].items():
            if d['chapter']!=i:
                continue
            url=f'https://github.com/AItoBit/math-books/blob/main/MathBooks/{m}.lean#L{d["line"]}'
            row = [d['role']+' '+d['item'],f'<a href="{url}"><code>{name}</code></a>']
            row += [f'<a href="../../books/{m}.pdf#page={d[k]}">{d[k]}</a>' for k in ('page','listing')]
            row += [', '.join(d['axioms']) or 'None']
            page.append('<tr>'+''.join('<td>'+s+'</td>' for s in row)+'</tr>')
        page.append('</tbody></table>')
    page.append('</main></html>')
    (folder/'index.html').write_text('\n'.join(page),encoding='utf-8')
    path = out/'MathBooks'/m/'index.html'
    html = re.sub('<!-- first:start -->.*?<!-- first:end -->','',path.read_text(encoding='utf-8'),flags=re.S)

    def prepend(match):
        i=match[1]
        f=f'{m}-{i}.svg'
        shutil.copyfile(DIR/f,out/'books'/f)
        caption=escape(report['figures'][i])
        return (match[0]+'<!-- first:start -->'
                f'<nav class="study-nav"><a href="verification/{m}/#chapter-{i}">Proof index</a>'
                f'<a href="read/{m.lower()}/{i}/">Practice with hints</a></nav>'
                f'<figure class="study-figure"><img src="books/{f}" alt="{caption}">'
                f'<figcaption>Figure {i}. {caption}</figcaption></figure><!-- first:end -->')
    html, count = re.subn(r'<h2\b[^>]*>(\d+)\. [^<]+</h2>',prepend,html)
    if count!=len(report['chapters']):
        raise ValueError(f'Check {m} chapter headings ({count})')
    path.write_text(html,encoding='utf-8')


def check_reader(m, chapters):
    report=info(m)
    for i,html in enumerate(chapters,1):
        records=[d for d in report['declarations'].values() if d['chapter']==i]
        count=sum(d['role']=='Exercise' for d in records)
        for tag in ('exercise','hint'):
            if html.count(f'class="{tag}"') != count:
                raise ValueError(f'{m} {i} has missing {tag} blocks')
        if html.count('class="solution"') != count+sum(d['role']=='Example' for d in records):
            raise ValueError(f'Check {m} {i} solutions')
        if html.count('theorem ') < sum(d['category']=='theorem' for d in records):
            raise ValueError(f'Check {m} {i} proofs')
        if f'books/{m}-{i}.svg' not in html:
            raise ValueError(f'{m} {i} has no figure')
