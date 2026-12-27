"""Generate PDF, plate assets and page targets from the same Verso manuscripts.

Run python tools/print_first.py FONT_DIRECTORY, then lake build and
python tools/first_courses.py --update. Fonts match tools/print_year4.py.
"""
from io import BytesIO
from pathlib import Path
import json
import re
import sys
import textwrap

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import discrete_figures
import geometry_figures
from first_courses import COURSES, DIR, manuscript, pdf, source
from print_year4 import (Edition, fonts, flow, W, H, L, R, width,
                         INK, LIGHT, MUTED, TEAL, PAPER, RUST, Plate, CAPTIONS)

SITE = 'https://aitobit.github.io/math-books/'


class First(Edition):
    def __init__(self, module, dest, refs):
        self.module = module
        self.title = 'Geometry' if module == 'Geometry' else 'Discrete Mathematics'
        self.plates = geometry_figures if module=='Geometry' else discrete_figures
        self.book, self.data = manuscript(module)
        self.scopes = {i:c['scope'] for i,c in enumerate(self.book) if i}
        self.c = Canvas(dest, pagesize=(W,H), pageCompression=1, invariant=True)
        self.c.setTitle(self.title+' in Lean 4')
        self.c.setAuthor('AItoBit')
        self.p = self.n = 0
        self.ref = refs
        self.targets = {}
        self.answers = []
        self.chapters = []
        self.figures = {}
        self.units = []

    def mark(self, key):
        assert key not in self.targets,key
        self.targets[key] = self.p
        self.c.bookmarkPage(key, fit='XYZ', left=0, top=self.y+24, zoom=0)

    def goto(self, key, label, y, x=L, sz=10.4):
        s = label + str(self.ref.get(key, '00'))
        self.put(x, y, s, 'SansB', sz, TEAL)
        self.c.linkRect('',key,(x,y-4,x+width(s,'SansB',sz)+4,y+11),thickness=0)

    def page(self, heading='', n=0):
        super().page(heading,n)
        if self.p>1:
            self.put(L+134,33,'Solutions','SansB',10,TEAL)
            self.c.linkRect('', 'answers',(L+130,25,L+186,50),thickness=0)
            self.put(L+201,33,'Sections','SansB',10,TEAL)
            self.c.linkRect('', 'lessons',(L+198,25,L+250,50),thickness=0)
            self.put(L+265,33,'Online edition','SansB',10,TEAL)
            self.c.linkURL(SITE+'read/'+self.module.lower()+'/',(L+261,25,L+338,50),thickness=0)

    def copy(self, s, style='Body', size=12, color=INK, draw=True):
        lines=flow(s,R-L,style,size)
        dh=1.38*size
        if draw:
            self.need(len(lines)*dh+6)
            for line in lines:
                self.put(L,self.y,line,style,size,color)
                self.y-=dh
            self.y-=8
        return len(lines)*dh+8

    def plate(self,n):
        caption = CAPTIONS[self.module] = self.plates.CAP[n]
        self.c.saveState()
        self.c.translate(L,self.y-198)
        plate = Plate(self.c,self.module)
        self.plates.paint(plate,n)
        self.c.restoreState()
        self.y -= 216
        self.copy(f'Figure {n}.  '+caption,'Sans',11.5,MUTED)
        self.y-=10
        path = DIR / f'{self.module}-{n}.svg'
        path.write_text('\n'.join(plate.svg+['</svg>'])+'\n',encoding='utf-8')
        self.figures[n]=caption

    def opening(self):
        self.page()
        self.anchor('front',self.title)
        self.put(L,749,'MATHEMATICS     /     YEAR 1','SansB',12,TEAL)
        self.put(R,749,'SEMESTER '+str(COURSES[self.module][0]),'SansB',12,TEAL,True)
        self.bar(732)
        self.put(L,633,self.title,'Body',45)
        self.put(L,587,'with Lean 4','Sans',24,MUTED)
        self.y=503
        self.plate(1 if self.module=='Geometry' else 10)
        self.bar(134)
        count=sum(d['category']=='theorem' for d in self.data.values())
        self.put(L,97,f"{len(self.book)-1} chapters   /   {count} proofs   /   {COURSES[self.module][-1]} solved exercises",'SansB',14,TEAL)
        self.put(L,68,'AItoBit    ·    English edition    /    Lean 4.36.0','Sans',12,MUTED)
        self.page('Reading guide')
        self.anchor('contents','Contents')
        self.title_line('Contents')
        for n,ch in enumerate(self.book[1:],1):
            self.put(L,self.y,f'{n:02}','SansB',12,RUST)
            self.put(L+34,self.y,ch['title'],'Sans',13)
            key='chapter'+str(n)
            self.put(R,self.y,str(self.ref.get(key,'')),'SansB',12,TEAL,True)
            self.c.linkRect('',key,(L,self.y-6,R,self.y+14),thickness=0)
            self.y-=25
        self.bar(self.y+3)
        self.y-=22
        for key,label in [('lessons','Section index'),('answers','Hints and worked solutions'),
                          ('verify','Verification and proof index'),('code','Lean listings')]:
            self.goto(key,label+'   /   ',self.y,sz=12)
            self.y-=23
        self.y-=8
        self.copy('The numbers beside a problem lead to its hint and solution. The proof reference opens its complete Lean listing. Every listing links back to the mathematical discussion.','Sans',12,MUTED)
        self.page('Reading guide')
        self.anchor('guide','Reading routes and notation')
        self.title_line('How to use this book')
        for t in self.book[0]['text']:
            self.copy(t)
        self.copy('Proofs and examples use the exact hypotheses stated in their listings. Read the scope line at the foot of a chapter page to see where the model applies. The verification section gives the build commands and the online proof index.','Sans',12,TEAL)
        self.page('Contents by section')
        self.mark('lessons')
        self.c.addOutlineEntry('Sections','lessons')
        self.title_line('Section index')
        for n,ch in enumerate(self.book[1:],1):
            self.need(62)
            self.put(L,self.y,f"{n:02}   /   {ch['title']}",'SansB',12,TEAL)
            self.y-=19
            for u in ch['units']:
                self.need(18)
                key='unit'+u['title'].split()[0]
                self.put(L+15,self.y,u['title'],'Sans',11.5)
                self.put(R,self.y,str(self.ref.get(key,'')),'SansB',11,TEAL,True)
                self.c.linkRect('',key,(L,self.y-4,R,self.y+10),thickness=0)
                self.y-=17
            self.y-=11

    def item(self, b):
        kind,num=b['kind'],b['number']
        name,=b['code']
        ans=kind=='Exercise'
        prose=[b['prompt']]+([] if ans else b['paragraphs'])
        h=48+sum(self.copy(s,draw=False) for s in prose)
        self.need(h)
        self.mark('text'+name)
        self.data[name]['page']=self.p
        self.put(L,self.y,kind.upper()+'   '+num,'SansB',11,RUST if ans else TEAL)
        if ans:
            self.goto('sol'+num,'Hint and solution   /   ',self.y,L+164)
            self.answers.append((self.n,b))
        self.goto('lean'+name,'Lean   /   ',self.y,R-65)
        self.y-=20
        for s in prose:
            self.copy(s)
        self.y-=9

    def support(self, name):
        row=self.data[name]
        lines=wrap(row['text'])
        self.need(34+len(lines)*12)
        self.mark('text'+name)
        row['page']=self.p
        self.put(L,self.y,'NOTATION   /   '+name,'SansB',10.5,TEAL)
        self.goto('lean'+name,'Lean   /   ',self.y,R-65)
        self.y-=18
        for s in lines:
            self.put(L,self.y,s,'Mono',9)
            self.y-=12
        self.y-=12

    def body(self):
        for n,ch in enumerate(self.book[1:],1):
            self.page(ch['title'],n)
            self.chapters.append(self.p)
            key='chapter'+str(n)
            self.mark(key)
            self.c.addOutlineEntry(str(n)+'. '+ch['title'],key)
            self.put(L,self.y,f'CHAPTER   /   {n:02}','SansB',12,RUST)
            self.y-=32
            self.title_line(ch['title'])
            self.copy(ch['text'][0],'Sans',11.5,TEAL)
            self.copy(ch['text'][1])
            self.y-=10
            self.plate(n)
            self.copy(ch['text'][2],'SansB',12,TEAL)
            self.page(ch['title'],n)
            if self.module=='Geometry' and n==1:
                self.title_line('The coordinate dictionary')
                self.copy('For A = (1,2) and B = (4,6), subtraction gives B − A = (3,4). The dot product of this vector with itself is 9 + 16 = 25. Its length is the nonnegative square root, 5. Squared distances suffice for comparisons because squaring is strictly increasing on nonnegative numbers.')
                for name in ch['definitions']:
                    self.support(name)
            for u in ch['units']:
                blocks=u['blocks']
                h=70
                if isinstance(blocks[0],str):
                    h+=self.copy(blocks[0],draw=False)
                self.need(h)
                key='unit'+u['title'].split()[0]
                self.mark(key)
                self.units.append((u['title'],self.p))
                self.c.addOutlineEntry(u['title'],key,level=1)
                self.copy(u['title'],'SansB',17,TEAL)
                for b in blocks:
                    if isinstance(b,str):
                        if b.startswith('Reading note.'):
                            self.copy(b,'Sans',11.7,MUTED)
                        else:
                            self.copy(b)
                    elif 'declaration' in b:
                        self.support(b['declaration'])
                    else:
                        self.item(b)
                self.y-=11

    def solutions(self):
        self.page('Hints and solutions')
        self.mark('answers')
        self.c.addOutlineEntry('Hints and solutions','answers')
        self.title_line('Hints and solutions')
        last=None
        for n,b in self.answers:
            num=b['number']
            hint,ans=b['paragraphs']
            h=44+self.copy(hint,'Sans',11.7,draw=False)+self.copy(ans,draw=False)
            self.need(h+(39 if last!=n else 0))
            if last!=n:
                self.copy(f"{n}   /   "+self.book[n]['title'],'SansB',15,TEAL)
                last=n
            name,=b['code']
            self.mark('sol'+num)
            self.put(L,self.y,'EXERCISE   '+num,'SansB',11,RUST)
            self.goto('text'+name,'Problem   /   ',self.y,L+203)
            self.goto('lean'+name,'Lean   /   ',self.y,R-65)
            self.y-=19
            self.copy(hint,'Sans',11.7,TEAL)
            self.copy(ans)
            self.y-=9

    def appendix(self):
        self.page('Verification and proof index')
        self.mark('verify')
        self.c.addOutlineEntry('Verification and proof index','verify')
        self.title_line('Verification and proof index')
        self.copy(f"Each entry links to its explanation and to the first line of the corresponding formal listing. The complete file MathBooks/{self.module}.lean includes the imports and namespaces. Use that file when checking a proof with its prerequisites.")
        self.copy('From the repository root, with the pinned Lean toolchain and dependencies installed, build the books and audit their declarations.','Sans',11.7,MUTED)
        for t in ('lake build MathBooks.Discrete MathBooks.Geometry','python3 tools/first_courses.py'):
            self.copy(t,'Mono',10)
        self.copy('The audit queries each type and its transitive axioms. The permitted foundations are propext, Classical.choice and Quot.sound. Definitions introduce notation or data. Only named proofs establish claims. Reading the English argument against the formal statement remains a separate mathematical check.')
        self.copy('Open the online proof index and source links','SansB',12,TEAL)
        self.c.linkURL(SITE+'verification/'+self.module+'/',(L,self.y,L+260,self.y+23),thickness=0)
        self.y-=12
        for name,d in self.data.items():
            self.need(18)
            self.put(L,self.y,d['role']+' '+d['item'],'Sans',10,MUTED)
            self.put(L+105,self.y,name,'Mono',9)
            self.goto('text'+name,'Text ',self.y,L+335)
            self.goto('lean'+name,'Lean ',self.y,L+410)
            self.y-=16
        self.page('Lean listings')
        self.mark('code')
        self.c.addOutlineEntry('Lean listings','code')
        self.title_line('Lean listings')
        for name,d in self.data.items():
            lines=wrap(d['text'])
            self.need(45+12*len(lines))
            self.mark('lean'+name)
            d['listing']=self.p
            self.put(L,self.y,name,'SansB',11,TEAL)
            self.goto('text'+name,'Text   /   ',self.y,R-64)
            self.y-=18
            self.c.setFillColor(HexColor(PAPER))
            self.c.rect(L-5,self.y-12*len(lines)+1,R-L+10,len(lines)*12+12,stroke=0,fill=1)
            for line in lines:
                self.put(L+4,self.y,line,'Mono',9.2)
                self.y-=12
            self.y-=19

    def run(self):
        self.opening()
        self.body()
        self.solutions()
        self.appendix()
        self.c.save()
        return dict(pages=self.p,chapters=self.chapters,verification=self.targets['verify'],
                    sections=self.units,figures=self.figures,
                    declarations={name:{k:d[k] for k in ('page','listing')} for name,d in self.data.items()})


def wrap(text):
    return [s for line in text.splitlines() for s in
            (textwrap.wrap(line,width=81,break_on_hyphens=False,subsequent_indent=' '*(4+len(line)-len(line.lstrip()))) or [''])]


if __name__=='__main__':
    fonts(Path(sys.argv[1]))
    DIR.mkdir(exist_ok=True)
    for m in sys.argv[2:] or COURSES:
        draft=First(m,BytesIO(),{})
        data=draft.run()
        out=BytesIO()
        final=First(m,out,draft.targets)
        assert data==final.run() and draft.targets==final.targets
        print(m,data['pages'],data['chapters'],flush=True)
        pdf(m).write_bytes(out.getvalue())
        (DIR/(m+'.json')).write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        text=source(m).read_text(encoding='utf-8')
        target=iter([1,*data['chapters']])
        text=re.sub(r'(?<=#page=)\d+',lambda _:str(next(target)),text)
        source(m).write_text(text,encoding='utf-8')
