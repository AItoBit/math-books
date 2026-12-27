"""Paginate the Probability Verso source. Requires ReportLab and PyMuPDF."""
from collections import defaultdict
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import json
import math
import re
import textwrap

import fitz
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import ImageReader
from reportlab.pdfgen.canvas import Canvas

from third_year import ROOT
from third_year_figures import svg, FIGURES, EXTRA, INK, RUST, SEA, GRID

ART = ROOT / 'web/probability'
DEST = ROOT / 'Year 3/Semester 1/Probability.pdf'
PAPER = '#fcfbf7'
PALE = '#edf5f3'
MUTED = '#44616b'
W, H = 612, 864
L, R = 50, 562
B = 'Bold'
S = 'Sans'
M = 'Mono'
T = 'Title'
F = 'Body'


def render(info, typography):
    runs, width, wrap = typography
    src = (ROOT / 'MathBooks/Probability.lean').read_text(encoding='utf-8')
    chapters = info['chapters']
    art = json.loads((ART / 'figures.json').read_text())
    topics = json.loads((ART / 'topics.json').read_text())
    parts = re.split(r'^/-!\s*## \d+\. ', src, flags=re.M)
    intro = parts.pop(0).split('# Probability and measure')[1].split('-/')[0].strip()
    assert len(parts) == len(chapters)
    pages, starts, names, workshops, subjects = [], [], {}, [], defaultdict(set)
    limits = {}
    ch, title, y = 0, 'Contents', 0

    def page(section='', bookmark=False):
        nonlocal y
        pages.append((ch, section or title, [], bookmark))
        y = 79
        return len(pages)

    def put(*args):
        pages[-1][2].append(args)

    def line(x, dy, s, font=S, size=10, color=INK):
        if x + width(s, font, size) > R + 1:
            raise ValueError((len(pages), x, dy, s))
        put('text', x, dy, s, font, size, color)

    def fit(s, f, z, w):
        return min(z, w / max(width(s, f, 1), 0.1))

    def para(p, lead=15.3, size=11.6):
        nonlocal y
        p = re.sub(r'\\([\\_\[\]{}*])',r'\1',' '.join(p.split()))
        mat = re.match(r'(Definition|Scope|Hint|Proof|Solution|Reading note|Reading routes|Prerequisites|Conventions)\. ', p)
        if mat:
            tag = mat[1]
            p = p[mat.end():]
            line(L, y, tag.upper(), B, 9.7, RUST if tag == 'Hint' else SEA)
            y += 15
        for s in wrap(p, F, size, R-L-2):
            line(L, y, s, F, size)
            y += lead
        y += 9

    def listing(code):
        nonlocal y
        lines = []
        for s in code.splitlines():
            if s.startswith(('end ', 'namespace ', 'open ', '--')) or s == 'end':
                continue
            lines += textwrap.wrap(s, width=100, subsequent_indent='    ',
                                    break_on_hyphens=False, break_long_words=False) or ['']
        while lines and not lines[-1]:
            lines.pop()
        if not lines:
            return
        y += 4
        put('box', L-5, y-12, R-L+10, len(lines)*11.8+12, PALE)
        for s in lines:
            line(L+3, y+1, s, M, 8.25, SEA if s.startswith(('theorem ', 'lemma ')) else INK)
            y += 11.8
        y += 17

    def picture(num):
        nonlocal y
        if num in [1,12]:
            tag = 'Probability' if num == 1 else 'ProbabilityPanel'
            data = svg(tag).encode()
            caption = (FIGURES if num == 1 else EXTRA)['Probability'][2]
        elif str(num) in art:
            data = (ART / f'{num}.svg').read_bytes()
            caption = art[str(num)][1]
        else:
            return
        doc = fitz.open(stream=data, filetype='svg')
        pix = doc[0].get_pixmap(matrix=fitz.Matrix(3,3))
        h = 432 * pix.height / pix.width
        put('picture', 90, y-8, 432, h, pix.tobytes('png'))
        y += h + 8
        for s in wrap(f'Figure {num}    /    '+caption, S, 10.3, R-L):
            line(L, y, s, S, 10.3, MUTED)
            y += 13
        y += 12

    def result(doc, code, num, name):
        nonlocal y
        kind, body = doc.split('. ', 1)
        is_practice = kind in ('Workshop','Exercise')
        if y > 85:
            put('box', L, y-6, R-L, 0.6, GRID)
            y += 15
        line(L, y, f'{kind.upper()}    {ch}.{num}', B, 10.4, RUST if is_practice else SEA)
        line(192, y, name, M, fit(name,M,9.3,R-192), MUTED)
        y += 21
        for p in re.split(r'\n\s*\n', body.strip()):
            para(p)
        listing(code)
        return is_practice

    # Store typeset blocks before drawing to keep a proof together if possible.
    for heading in ['Probability and Measure','Theory and inference','Models and applications','Reading routes']:
        page(heading, True)
    line(L, 92, 'Choose a route', T, 26)
    y = 132
    for p in re.split(r'\n\s*\n', intro):
        para(p)
    assert y <= 795
    for ch, section in enumerate(parts, 1):
        title = chapters[ch-1]['heading']
        starts.append(page(bookmark=True))
        first, *blocks = section.split('/-!')
        head, context = first.split('-/',1)
        notes = re.split(r'\n\s*\n',head.strip())[1:]
        scope = next(' '.join(t.split())[7:] for t in notes if t.startswith('Scope.'))
        limits[ch] = re.sub(r'\\([\\_\[\]{}*])',r'\1',scope)
        line(L,y, f'CHAPTER   /   {ch:02}',B,11,RUST)
        y += 36
        line(L,y,title,T,fit(title,T,23,R-L))
        y += 36
        picture(ch)
        for p in notes:
            if y+len(list(wrap(p,F,11.6,R-L-2)))*15.3+26>785:
                page()
            para(p)
        context = context.strip()
        if context:
            if y + 13*len(context.splitlines())+30 > 785:
                page()
            listing(context)
        n = 0
        for block in blocks:
            doc, code = [x.strip() for x in block.split('-/',1)]
            match = re.search(r'^(?:theorem|lemma)\s+(\w+)',code,re.M)
            if not match:
                for p in doc.split('\n\n'):
                    para(p)
                listing(code)
                continue
            n += 1
            name = match[1]
            assert name == chapters[ch-1]['names'][n-1], (ch, n, name)
            save_y, ops = y, len(pages[-1][2])
            y = 79
            result(doc,code,n,name)
            delta = y-79
            generated = pages[-1][2][ops:]
            del pages[-1][2][ops:]
            y = save_y
            if y+delta+22 > 790:
                page()
            start_of_result = len(pages)
            if delta <= 711:
                result(doc,code,n,name)
            else:
                # Break immediately before the Lean block for exceptionally long proofs.
                for op in generated:
                    if op[0] == 'box':
                        break
                    if op[2] > 783:
                        raise ValueError(('oversize prose',name))
                    put(*op)
                page()
                line(L,y,'LEAN PROOF    /    '+name,B,11,SEA)
                y += 24
                listing(code)
                if y > 790:
                    raise ValueError(('oversize code',name))
            names[name] = len(pages)
            if doc.startswith('Workshop.'):
                workshops.append((ch, name, start_of_result))
            for term in topics.get(name, []):
                subjects[term].add(len(pages))
        assert n == len(chapters[ch-1]['names'])

    ch = 0

    def directory(label, entries, rows=34):
        first = len(pages)+1
        for j,(s,dest) in enumerate(entries):
            k = j % (2*rows)
            if k == 0:
                page(label, not j)
                line(L,94,label,T,23)
                line(L,121,'Select an entry to open its proof. The number gives the printed page.',S,11,MUTED)
            x,dy = L+262*(k//rows),155+18*(k%rows)
            font = M if label == 'Declaration index' else S
            line(x,dy,s,font,fit(s,font,8.8 if font == M else 11,214),SEA)
            line(x+220,dy,str(dest),B,10)
            put('link',x,dy-12,247,16,dest)
        return first

    work = directory('Workshops', [(f'{i:02}   {chapters[i-1]["heading"]}',p) for i,_,p in workshops],24)
    sub = directory('Subject index', [(k,min(v)) for k,v in sorted(subjects.items(), key=lambda x:x[0].lower())])
    idx = directory('Declaration index', sorted(names.items(),key=lambda x:x[0].lower()))
    ver = page('Verification',True)
    line(L,98,'What Lean checks',T,26)
    y = 142
    para(f'This edition pairs {len(names)} named mathematical results with Lean declarations. The code includes the proofs for examples and practice questions. The subject index leads to the first treatment of each topic. The declaration index covers every named result.')
    para('Read the hypotheses before comparing the conclusions. For example, the strong law in Chapter 16 accepts pairwise independence. The central limit theorem in Chapter 17 uses independence of every finite collection and requires a finite second moment. Its positive variance assumption enters only in the cutoff calculation.')
    para('The formal proofs use Mathlib, including its constructions of integration, the strong law, the central limit theorem and conditional expectation. Lean checks the stated types. Readers must still assess how well a mathematical model represents a particular experiment.')
    line(L,y+10,'REPRODUCE THE AUDIT',B,11,RUST)
    y += 38
    listing('lake exe cache get\nlake build MathBooks.Probability\nlake build\npython3 tools/third_year.py\nlake build :literateHtml')
    para('From the project root these commands fetch dependencies, compile the course and library, inspect transitive axioms and render Verso. Search .lake/build/third-year.json for MathBooks.Probability. The audit accepts only propext, Classical.choice and Quot.sound.')
    para('The namespace is MathBooks.Probability. Each printed block uses the surrounding section variables and earlier definitions. Open the complete source to replay a proof.')
    line(L,y+15,'Lean 4.36.0    /    Mathlib v4.36.0    /    Verso v4.36.0',B,12,SEA)
    assert y < 760
    allpages = pages[:]
    for num, (a,b) in enumerate([(1,19),(20,len(chapters))],2):
        pages = allpages[:num]
        line(L,92,pages[-1][1],T,24)
        line(L,117,'Chapters and page numbers are links.',S,11,MUTED)
        for j, i in enumerate(range(a,b+1)):
            py = 149 + j*(26 if num==2 else 24)
            line(L,py,f'{i:02}',B,11,RUST)
            line(L+33,py,chapters[i-1]['heading'],F,12.5)
            line(R-24,py,str(starts[i-1]),B,11,SEA)
            put('link',L,py-15,R-L,22,starts[i-1])
        if num == 2:
            for j,(s,d) in enumerate([('Models and applications',3),('Reading routes',4),('Workshops',work),('Subject index',sub),('Declaration index',idx),('Verification',ver)]):
                px,py = L+258*(j%2),678+30*(j//2)
                line(px,py,s,B,12,SEA)
                line(px+207,py,str(d),B,11)
                put('link',px,py-14,241,23,d)
    pages = allpages
    out = Canvas(str(DEST), pagesize=(W,H),pageCompression=1,invariant=1)
    out.setTitle('Probability and Measure · Models, limits and inference')
    out.setAuthor('AItoBit')
    def text(x,dy,s,f=S,z=10,color=INK):
        out.setFillColor(HexColor(color))
        for face,t in runs(s,f):
            out.setFont(face,z)
            out.drawString(x,H-dy,t)
            x += width(t,face,z)
    def rect(x,dy,w,h,c):
        out.setFillColor(HexColor(c))
        out.rect(x,H-dy-h,w,h,fill=1,stroke=0)
    def link(x,dy,w,h,d):
        out.linkRect('',f'p{d}',(x,H-dy-h,x+w,H-dy),thickness=0)
    def draw(x,dy,w,h,data):
        out.drawImage(ImageReader(BytesIO(data)),x,H-dy-h,w,h)
    for pg,(i,heading,ops,bookmark) in enumerate(pages,1):
        out.bookmarkPage(f'p{pg}')
        if bookmark:
            out.addOutlineEntry((f'{i}. ' if i else '')+heading, f'p{pg}')
        if pg == 1:
            rect(0,0,W,H,INK)
            text(L,68,'MATHEMATICS     /     YEAR 3     /     SEMESTER 1',B,12,'#8bd6cb')
            text(L,174,'Probability',T,58,PAPER)
            text(L,239,'and Measure',T,58,PAPER)
            text(L,289,'Models, limits and inference in Lean 4',F,20,'#b3e8de')
            for j in range(32):
                for k in range(j+1):
                    prob = math.comb(j,k)*2**(-j)
                    out.setFillColor(HexColor('#f6b68b' if k*2==j else '#7cd2c2'))
                    out.circle(306+(k-j/2)*15.2,H-350-j*10.15,0.6+6.6*math.sqrt(prob),fill=1,stroke=0)
            text(L,710,'A fair walk after 0 to 31 steps   /   Larger dots mark more likely positions.',S,11,PAPER)
            text(L,772,f'{len(chapters)} chapters      ·      {len(names)} formal results      ·      {len(workshops)} workshops',B,15,PAPER)
            for x,s,d in [(L,'Contents',2),(152,'Routes',4),(235,'Workshops',work),(350,'Index',sub),(444,'Verification',ver)]:
                text(x,811,s,B,12,'#8bd6cb')
                link(x,791,82,27,d)
        else:
            text(L,35,(f'{i:02}    /    ' if i else '')+heading,B,10.5)
            text(429,35,'PROBABILITY AND MEASURE',B,9,SEA)
            rect(L,47,R-L,0.7,GRID)
            for key,*args in ops:
                {'text':text,'box':rect,'picture':draw,'link':link}[key](*args)
            if i:
                scope = limits[i].split('. ')[0].rstrip('.') + '.'
                text(L,803,'SCOPE',B,9,RUST)
                text(L+39,803,scope,S,fit(scope,S,9.7,R-L-40),MUTED)
                link(L,791,R-L,16,starts[i-1])
            rect(L,813,R-L,0.7,GRID)
            for x,s,d in [(L,'Theory',2),(103,'Models',3),(158,'Routes',4),(208,'Workshops',work),(284,'Subjects',sub),(349,'Lean index',idx),(420,'Verify',ver)]:
                text(x,834,s,B,10,SEA)
                link(x,820,width(s,B,10)+4,20,d)
            text(510,834,f'{pg} / {ver}',B,10)
        out.showPage()
    out.save()
    route = dict(chapters=starts,index=idx,pages=ver,source=sha256(src.encode()).hexdigest(),
                 pdf=sha256(DEST.read_bytes()).hexdigest(),declarations=names,subjects=sub,workshops=work)
    (ROOT/'tools/print-map/Probability.json').write_text(json.dumps(route,indent=2)+'\n')
    print(f'{len(names)} results, {ver} pages, {len(workshops)} workshops')
