"""Synchronize the Probability chapter links and rebuild the Year 3 study archive."""
from hashlib import sha256
import json
import re

from third_year import ROOT, inventory
from year3_download import SOURCE, package

YEAR = ROOT / 'Year 3'
FILE = 'MathBooks/Probability.lean'
SITE = 'https://aitobit.github.io/math-books/'


def refresh():
    books = inventory()
    chapters = books['Probability']['chapters']
    names = [name for c in chapters for name in c['names']]
    src = (ROOT / FILE).read_text(encoding='utf-8')
    route = json.loads((ROOT/'tools/print-map/Probability.json').read_text())
    assert sha256(src.encode()).hexdigest() == route['source']
    assert set(names) == set(route['declarations'])
    total = sum(len(c['names']) for b in books.values() for c in b['chapters'])
    count = sum(len(b['chapters']) for b in books.values())
    texts = [(ROOT/f'MathBooks/{m}.lean').read_text(encoding='utf-8') for m in books]
    def activities(key):
        return sum(len(re.findall('^'+key+r'\. ',s,re.M)) for s in texts)
    def numbers(s):
        s = re.sub(r'\d+ chapters and [\d,]+ named Lean proofs',f'{count} chapters and {total} named Lean proofs',s)
        s = re.sub(r'(?<=Each of the )\d+ exercises and \d+ workshops',f'{activities("Exercise")} exercises and {activities("Workshop")} workshops',s)
        s = re.sub(r'\d+ chapters, [\d,]+ named Lean results, \d+ exercises and \d+ workshops',f'{count} chapters, {total} named Lean results, {activities("Exercise")} exercises and {activities("Workshop")} workshops',s)
        s = re.sub(r'The \d+ chapters include [\d,]+ named results',f'The {count} chapters include {total} named results',s)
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
    updated = SOURCE.with_suffix(".new")
    package(updated)
    updated.replace(SOURCE)
    print(f'{len(chapters)} chapters, {len(names)} results. Year 3 has {total} results.')


if __name__ == '__main__':
    refresh()
