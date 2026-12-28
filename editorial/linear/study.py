"""Build the A1 study PDF without modifying the existing manuscript or its edition."""
from pathlib import Path
import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import unicodedata

import pymupdf as pdf
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from linear_figures import D, draw

SOURCE = ROOT / 'MathBooks/LinearAlgebra.lean'
RECORD = ROOT / 'Year 1/Semester 1/linear-algebra'
CHAPTER = re.compile(r'^## (\d+)\. (.+)$', re.M)
NAMED = re.compile(r'^theorem ([^\s]+)', re.M)
LABEL = re.compile(r'^((?:Example|Theorem|Exercise|Lemma) \d+\.\d+|Scope|Reading note|Definition|Calculation|Prerequisites|Proof|Hint|Solution)\. ')
FONTS = {**dict.fromkeys('∅⋀⋯⟪⟫⧸⨅⨆⪯𝕂𝕜', 'mathtext'), **dict.fromkeys('ℓ★', 'sffamily'),
         'ᗮ': 'orth', '⬝': 'extra'}
ESC = {ch: '\\' + ch for ch in '&$%#_{}'}
ESC.update({'~': r'\textasciitilde{}', '^': r'\textasciicircum{}', '\\': r'\textbackslash{}'})
ESC.update({ch: '{\\' + face + ' ' + ch + '}' for ch, face in FONTS.items()})
HEADER = r'''
How can five measurements constrain eight unknowns? Follow the question through
\hyperlink{ch4}{\textcolor{teal}{row reduction}}, \hyperlink{ch16}{\textcolor{teal}{fibers}}
and \hyperlink{ch17}{\textcolor{teal}{rank and nullity}}. At each stop, ask what
changes when the equations have no common solution.

\subhead{Three ways through the book}
\lead{teal}{First course.}Start with \hyperlink{ch0}{\textcolor{teal}{Chapter 0}}.
In Chapters 1–40, work each example on paper before comparing it with the Lean declaration.
Try covering the hint and the solution until you can state precisely what you need to prove.

\lead{teal}{Models.}For least squares, read Chapters 31, 33 and 35.
For a path from numerical error to modern computation, follow Chapters 61, 70 and
116–120. Write down the field, the norm and any rounding assumptions before applying a bound.

\lead{teal}{Formal reading.}Look for the vertical rule beside each Lean listing.
Compare its conclusion with the prose before reading the proof.
An argument may build more structure than the statement records.
For instance, a construction can describe a straight line while its type
only guarantees an injection. Chapter 17 flags this distinction.

\subhead{What this edition contains}
This working edition reflows the English manuscript and places the Lean code
beside the mathematics. The imports appear at the end. Its pagination is independent
of the original edition. The chapter links and the contents below use these new pages.

The code comes from the existing AItoBit manuscript. ChatGPT prepared this layout
and the scope notes for Chapter 17. The accompanying build checks the source against
the recorded hashes and compares the printed listings with the source.
Checking the Lean terms requires a separate build. Neither check proves that
every English assertion matches a formal statement.

\par\medskip\tagline{ONLINE RESOURCES}
\href{https://github.com/AItoBit/math-books/blob/main/MathBooks/LinearAlgebra.lean}{\textcolor{teal}{Source on GitHub}}\hfill
\href{https://aitobit.github.io/math-books/read/linear-algebra/}{\textcolor{teal}{Online reader}}\hfill
\href{https://aitobit.github.io/math-books/verification/LinearAlgebra/}{\textcolor{teal}{Original proof index}}
'''

def tex(s):
    return ''.join(ESC.get(ch, ch) for ch in s)


def text(s):
    # A long equality or tuple can otherwise protrude through the margin.
    t = re.sub(r'(=|,|\+|\\_)(?=\S)', lambda m: m[1]+r'\allowbreak{}', tex(s))
    t = re.sub(r'\b(Chapter|Figure) (\d+)\b',
               lambda m: r'\hyperlink{' + ('ch' if m[1] == 'Chapter' else 'fig')
               + m[2] + r'}{\textcolor{teal}{' + m[0] + '}}', t)
    return t


def listing(src):
    lines = src.strip('\n').splitlines()
    if not lines:
        return ''
    display = [r'\code{%d}' % (min(7, len(lines)) * 12 + 7)]
    for i, line in enumerate(lines):
        if not line.strip():
            display.append(r'\vskip 4pt')
            continue
        if len(line) > 91 or '\t' in line:
            raise ValueError(f'Review the line width of {line}')
        if i and line.startswith('theorem '):
            display.append(r'\Needspace{34pt}')
        spaces = len(line) - len(line.lstrip())
        display.append(r'\lineofcode{\hspace*{%.3fpt}%s}' % (spaces*5.115, tex(line.lstrip())))
        if i in (0, len(lines)-2) or line.startswith('theorem '):
            display.append(r'\nopagebreak')
    return '\n'.join(display + [r'\finishcode'])


def plates(folder, captions):
    path = subprocess.check_output(['fc-match', '-f', '%{file}', 'DejaVu Sans:style=Bold'], text=True)
    pdfmetrics.registerFont(TTFont('SansB', path))
    if captions != {str(num): value[0] for num, value in D.items()}:
        raise ValueError('Figure captions have changed. Review the diagrams.')
    for number in D:
        canvas = Canvas(str(folder / f'fig-{number}.pdf'), pagesize=(472, 210), invariant=1, initialFontName='SansB')
        draw(canvas, number, None)
        canvas.save()


def chapter_start(n, title, parts):
    part = (n - 1) // 10 + 1
    group = (part - 1) // 3 + 1
    start = [(r'\clearpage' if n % 10 == 1 else
              r'\par\Needspace{325pt}\vskip 18pt{\color{mist}\hrule}\vskip 13pt'), r'\renewcommand{\toclink}{toc%d}' % group,
             r'\renewcommand{\running}{%s}' % tex(parts[part]),
             r'\hypertarget{ch%d}{}\label{ch%d}' % (n,n)]
    if n % 10 == 1:
        start.append(r'\bookmark[dest=ch%d,level=0]{%s}' % (n, tex(parts[part])))
    start.extend([r'\bookmark[dest=ch%d,level=1]{%d. %s}' % (n,n,tex(title)),
                  r'\tagline{CHAPTER %02d \quad / \quad PART %02d}' % (n,part),
                  r'\bigtitle{%s}' % tex(title)])
    return start


def contents(titles, parts):
    out = [HEADER]
    for k in range(4):
        out.extend([r'\clearpage\hypertarget{toc%d}{}\bookmark[dest=toc%d,level=0]{Contents %d–%d}' %
                    (k+1, k+1, k*30+1, k*30+30),
                    r'\begingroup\fontsize{9.65}{13.3}\selectfont\parskip=2.25pt',
                    r'\tagline{CONTENTS \quad / \quad %d OF 4}' % (k+1)])
        for j in range(3*k+1, 3*k+4):
            out.append(r'\subhead{%s}' % tex(parts[j]))
            for n in range(10*j-9,10*j+1):
                out.append(r'\entry{%d}{%s}' % (n,tex(titles[n])))
        out.append(r'\vfill\color{teal}\sffamily '
                   +r'\hfill '.join(r'\hyperlink{toc%d}{%d–%d}' % (i+1, i*30+1,i*30+30) for i in range(4))
                   +r'\hfill\hyperlink{imports}{Lean imports}\par\endgroup')
    return out


def body(source):
    titles = {int(n): t for n, t in CHAPTER.findall(source)}
    parts = {int(n): t for t,n in re.findall(r'^(Part (\d+) · [^.]+)\.', source, re.M)}
    if list(titles) != list(range(1,121)) or list(parts) != list(range(1,13)):
        raise ValueError('Unexpected chapter or part list')
    blocks = re.split(r'(/-!.*?-/)', source, flags=re.S)
    out = contents(titles, parts)
    out.extend([r'\clearpage\hypertarget{ch0}{}\label{ch0}\bookmark[dest=ch0,level=0]{Foundations}',
                r'\renewcommand{\running}{Foundations}', r'\tagline{FOUNDATIONS}'])
    used = set()
    n = 0
    for segment in blocks[1:]:
        if not segment.startswith('/-!'):
            out.append(listing(segment))
            continue
        for para in re.split(r'\n\n+',segment[3:-2].strip()):
            s = ' '.join(para.split()).replace('\\', '')
            if not s or s == '# Linear Algebra' or s.startswith('[') and '(books/LinearAlgebra.pdf#' in s:
                continue
            if h := CHAPTER.match(s):
                n = int(h[1])
                out.extend(chapter_start(n,h[2],parts))
                continue
            if s.startswith('## Chapter 0'):
                out.append(r'\bigtitle{Chapter 0 · Logic, sets and notation}')
                continue
            if s.startswith('##'):
                out.append(r'\subhead{%s}' % tex(s.lstrip('# ')))
                continue
            if s.startswith('Try each exercise before opening'):
                s = ('Try each exercise before reading the hint that follows it. Scope notes specify the hypotheses. '
                     'Appendices A, B and C below cover analysis, probability and Lean.')
            if n == 17:
                s = s.replace('A proper subspace has strictly smaller dimension',
                              'In a finite-dimensional space, a proper subspace has strictly smaller dimension')
                if s.startswith('Solution. The input dimension is 8. Rank'):
                    s += (' The declaration f17FiveByEight proves the nullity computation. '
                          'For a consistent system, fiveByEightFiber in Theorem 17.2 gives the parametrization.')
                if s.startswith('Exercise 17.4.'):
                    s = s.replace('a linear endomorphism', 'a real linear endomorphism')
                if s.startswith('Proof. If T were injective, the images of eight'):
                    s += (' The type of lineOfSolutions asserts an injection into the fiber. '
                          'The affine formula for the line occurs in the witness constructed by the proof.')
            # Keep the closing application, transfer exercise and scope together
            # at three part boundaries where a page would otherwise end mid-task.
            if s.startswith(('Reading note. Every real trace-zero two-by-two matrix',
                             'Reading note. For a real diagonal matrix D, its trace norm',
                             'Reading note. For attention scores s, let')):
                out.append(r'\Needspace{330pt}')
            if m := LABEL.match(s):
                label, s = m[1], s[m.end():]
                if label == 'Prerequisites':
                    s = re.sub(r'\b(\d+)(?= · )', r'@ch\1@', s)
                color = 'rust' if label.startswith(('Exercise', 'Example', 'Hint')) else 'teal'
                t = re.sub(r'@ch(\d+)@', lambda a: r'\hyperlink{ch%s}{\textcolor{teal}{%s}}' % (a[1],a[1]), text(s))
                out.append(r'\lead{%s}{%s.}%s\par' % (color,label,t))
                if label.startswith('Example ') and n in D and n not in used:
                    used.add(n)
                    out.append(r'\fig{%d}{%s}' % (n, tex(D[n][0])))
            else:
                out.append(text(s) + r'\par')
    if used != set(D):
        raise ValueError('Some figures appeared in the wrong chapter')
    out.extend([r'\clearpage\hypertarget{imports}{}\bookmark[dest=imports,level=0]{Lean imports}',
                r'\renewcommand{\running}{Lean imports}\tagline{SOURCE GUIDE}',
                r'\bigtitle{Lean imports and namespace}',
                r'The file begins with these declarations. Read them before the listings in Chapter 1. '
                r'The closing commands appear at the end of Chapter 120.\par',
                listing('\n'.join(blocks[0].splitlines()[:36])),
                r'\clearpage\bigtitle{From imports to declarations}',
                r'The remaining imports bring in matrix constructions, multilinear algebra, polynomials and '
                r'proof tactics. The commands following them set the scope of the declarations. '
                r'For example, opening a namespace lets a declaration refer to a name without its full prefix. '
                r'Opening a scoped notation changes which symbols Lean reads in this file.\par',
                listing('\n'.join(blocks[0].splitlines()[36:])),
                r'\subhead{Replaying the source}',
                r'In the repository root, run \texttt{lake build MathBooks.LinearAlgebra}, then '
                r'\texttt{python tools/check\_linear.py}. The second command audits the canonical edition, '
                r'whose page numbers differ from those of this study copy.\par'])
    return '\n'.join(out) + '\n'


def prepare(folder):
    folder.mkdir(parents=True, exist_ok=True)
    source = SOURCE.read_text(encoding='utf-8')
    record = json.loads((RECORD / 'verification.json').read_text(encoding='utf-8'))
    for path in (SOURCE, RECORD / 'edition.json'):
        raw = path.read_bytes().replace(b'\r\n', b'\n')
        if hashlib.sha256(raw).hexdigest() != record['sha256'][path.name]:
            raise ValueError(f'Outdated verification record for {path.name}')
    if NAMED.findall(source) != list(record['declarations']):
        raise ValueError('The declaration index and Lean source disagree')
    edition = json.loads((RECORD / 'edition.json').read_text(encoding='utf-8'))
    plates(folder, edition['figures'])
    shutil.copyfile(HERE / 'study.tex', folder / 'study.tex')
    (folder/'course.tex').write_text(body(source), encoding='utf-8')


def compact(s):
    return re.sub(r'\s+', '', unicodedata.normalize('NFC', s))


def audit(path):
    """Read the finished PDF rather than counting items in the input alone."""
    source = SOURCE.read_text(encoding='utf-8')
    with (ROOT / 'curriculum/04-undergraduate/volumes.csv').open(encoding='utf-8', newline='') as f:
        target, = [int(row['pages']) for row in csv.DictReader(f) if row['code'] == 'A1']
    edition = json.loads((RECORD / 'edition.json').read_text(encoding='utf-8'))
    texts, linked, internal = [], set(), 0
    with pdf.open(path) as book:
        if len(book) != target:
            raise ValueError(f'Got {len(book)} pages, expected {target}. Check fonts and review the reflow.')
        destinations = book.resolve_names()
        for page in book:
            rect = page.rect
            lines = []
            for x0, y0, x1, y1, s, *_ in page.get_text('blocks'):
                if x0 < 36 or x1 > rect.width - 36 or y0 < 8 or y1 > rect.height - 8:
                    raise ValueError(f'Check text outside margins on page {page.number + 1}')
                if y0 > 44 and y1 < rect.height - 42:
                    lines.append(s)
            if not lines:
                raise ValueError(f'Empty page {page.number + 1}')
            texts.append(compact(''.join(lines)))
            for link in page.get_links():
                if link['kind'] == pdf.LINK_URI:
                    continue
                if not 0 <= link.get('page', -1) < len(book):
                    raise ValueError(f'Broken link on page {page.number + 1}')
                internal += 1
                if page.number in range(2, 6):
                    linked.add(link.get('nameddest'))
        chapters = {}
        toc = ''.join(texts[2:6])
        for num, title in CHAPTER.findall(source):
            dest = 'ch' + num
            n = destinations[dest]['page']
            if dest not in linked or compact(title) not in texts[n] or compact(title) + str(n+1) not in toc:
                raise ValueError(f'Check contents, heading and link for chapter {num}')
            chapters[num] = n+1
        for k in D:
            if f'Figure{k}.' not in texts[destinations[f'fig{k}']['page']]:
                raise ValueError(f'Incorrect figure anchor for chapter {k}')
    printed = ''.join(texts)
    for label in edition['statements']:
        if compact(label)+'.' not in printed:
            raise ValueError(f'Missing {label}')
    for label in ('Hint.', 'Solution.'):
        if printed.count(label) != edition['exercises']:
            raise ValueError(f'Wrong number of {label} paragraphs')
    # Ignore whitespace, NFC-normalize accents, and retain all other characters.
    # The original preamble is deliberately split between the two end pages.
    head, *blocks = re.split(r'/-!.*?-/', source, flags=re.S)
    blocks.extend(['\n'.join(head.splitlines()[:36]), '\n'.join(head.splitlines()[36:])])
    offset = 0
    for block in blocks:
        needle = compact(block)
        position = printed.find(needle, offset)
        if position == -1:
            raise ValueError('Missing or altered Lean block: ' + block[:120])
        offset = position + len(needle)
    return dict(pages=target, chapters=len(chapters), figures=len(D), exercises=printed.count('Solution.'),
                declarations=len(NAMED.findall(source)), internal_links=internal, chapter_pages=chapters,
                source_sha256=hashlib.sha256(source.encode()).hexdigest(),
                pdf_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                lean_build='Separate from this print audit')


def build(folder, output):
    prepare(folder)
    command = ['xelatex', '-no-shell-escape', '-halt-on-error', '-interaction=nonstopmode']
    env = {**os.environ, 'SOURCE_DATE_EPOCH': '1798416000', 'FORCE_SOURCE_DATE': '1'}
    for attempt in (1, 2, 3):
        path = folder / f'pass-{attempt}.log'
        with path.open('wb') as log:
            subprocess.run(command + (['-no-pdf'] if attempt == 1 else []) + ['study.tex'],
                           cwd=folder, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        if attempt > 1:
            warnings = (folder / 'study.log').read_text(encoding='utf-8', errors='replace')
            if re.search(r'Overfull|Missing character:', warnings):
                raise ValueError(f'Check line widths and font coverage in {folder}/study.log')
            if 'Rerun to get' not in warnings and 'undefined references' not in warnings:
                break
    else:
        raise ValueError('Cross-references did not settle after three passes')
    result = audit(folder / 'study.pdf')
    output.mkdir(parents=True, exist_ok=True)
    report = json.dumps(result, indent=2) + '\n'
    (folder / 'audit.json').write_text(report, encoding='utf-8')
    shutil.copyfile(folder / 'study.pdf', output / 'A1-Linear-Algebra.pdf')
    print(report)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build-dir', type=Path, default=ROOT / '.lake/build/a1-study')
    parser.add_argument('--output', type=Path, default=ROOT / '.lake/build/a1-study')
    args = parser.parse_args()
    build(args.build_dir.resolve(), args.output.resolve())
