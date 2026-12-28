"""Rebuild the textbook and its location map. Pass the directory of the four print_year4 fonts."""
import argparse
import discrete_diagrams
import discrete_figures
from figures import Plate, CAPTIONS
import re
import json
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from print_year4 import fonts, width, runs, flow, pdfmetrics
from discrete_book import stream, PDF, SOURCE, TABLES, SITE, MAP, figure_id

W, H, L, R = 612, 842, 49, 563
INK, TEAL, CLAY, MUTED = "#122e42", "#00665e", "#963f28", "#425d6c"
TINT, MIST, RULE, WHITE = "#edf6f2", "#f2f5f7", "#c5d6d3", "#ffffff"
GLOSSARY = {
    "Balanced parentheses, exact test":"13.1", "Binary search":"3.R", "Cuts, reachable vertices":"10.4",
    "Euler invariant":"10.7", "Formal power series":"8.4", "Generating function, tilings":"8.R",
    "Handshake lemma":"10.R", "Inclusion and exclusion":"8.5", "Null event, nonempty":"7.2",
    "Pigeonhole principle, compression":"E.4", "Positive allocations":"6.5", "Product automaton":"13.4",
    "Tape update":"13.5", "Transducer":"13.2", "Walk, closed-set criterion":"10.4",
    "XOR, selector":"12.2", "XOR, NAND implementation":"12.3", "Zero prefixes":"13.R",
    "Asymptotic upper bounds":"3.2", "Basis columns":"2.6", "Bijection · definition":"2.3", "Bijection · trays":"6.5", "Binary length":"B",
    "Boolean matrices":"9.3", "Candidate interval":"3.R", "Cantor’s theorem":"2.5", "Cancellation":"A",
    "Collision of prefix states":"E.6", "Combinations":"6.3", "Compiler correctness":"5.R",
    "Complement, probability":"7.1", "Component order":"9.R", "Contradiction":"1.6", "Covariance":"7.R",
    "Decision tree":"11.2", "Diagonalization":"2.5", "Division algorithm":"4.1", "Empty domain":"1.4",
    "Euler trail":"10.5", "Exclusive or":"1.R", "Finite-state lower bound":"E.6", "Function extensionality":"2.1",
    "Functional dependency":"9.2", "Greatest common divisor":"4.3", "Hamilton path":"10.5",
    "Independence":"7.2", "Induction on lists":"3.1", "Injective map":"2.3", "Interval, half-open":"1.8",
    "Inverse, left and right":"2.3", "Join of requests":"9.6", "Karnaugh map":"12.4",
    "Kraft equality":"11.R", "Left inverse":"2.3", "Matrix composition":"2.6", "Memory banks":"4.5",
    "Minimum spanning tree, triangle":"11.5", "NAND":"12.3", "Nonnegative event weights":"7.2",
    "Pigeonhole principle":"6.2", "Pigeonhole principle on Fin":"E.4", "Plane counting model":"10.7",
    "Preimage and image":"2.2", "Prefix code":"11.R", "Quotient and remainder":"4.1",
    "Reversal of words":"E.5", "Shannon expansion":"12.2", "Shortest paths":"10.6",
    "Strong induction":"5.2", "Surjective map":"2.3", "Truncated subtraction":"A",
    "Truth table":"1.1", "Variance":"7.4", "Witness, existential":"1.4"
}


class Print:
    def __init__(self):
        self.c = Canvas(str(PDF), pagesize=(W,H), invariant=True, pageCompression=1)
        self.c.setTitle("Discrete Mathematics with Lean 4 · Fourth edition")
        self.c.setAuthor("AItoBit")
        self.c.setSubject("A first course in proof, counting, graphs and computation")
        self.n = 0
        self.title, self.scope = "", ""
        self.items = list(stream())
        self.titles = {i:p for k,p,i,_,_ in self.items if k=="chapter"}
        self.scopes = {i:p for k,p,i,tag,_ in self.items if k=="scope" and not tag}
        self.notes = {tag:p[7:] for k,p,_,tag,_ in self.items if k=="scope" and tag}
        self.page_notes = []
        self.items = [item for item in self.items if item[0]!="scope"]
        self.loc = dict(chapters={}, lessons={}, declarations={}, practice={}, exercises={}, answers={}, figures={})
        self.index = dict(GLOSSARY)
        self.index.update({
            "Binary search · guaranteed cut":"@S3_R.correct",
            "Balanced parentheses · grammar":"13.1",
            "Balanced parentheses · exact test":"@S13_1.exactScan",
            "Bit order · three implementations":"E.5",
            "Boolean circuit synthesis":"@S12_3.nandComplete",
            "Hamilton path · certificate":"@S10_5.hamilton",
            "NAND · universal gate":"@S12_3.nandComplete",
            "Pigeonhole principle · load bound":"@S6_2.overflow",
            "Pigeonhole principle · finite labels":"@SE_4.finite",
            "Pigeonhole principle · prefix states":"@SE_6.repeatState",
            "Short counterexamples · two cases":"@SE_6.shortError",
            "Short counterexamples · lengths":"@SE_6.witnessLengths",
            "Tape head · local write":"@S13_5.locality",
            "Variance · fair bits":"7.R",
            "Prime · no upper bound":"@SE_1.unbounded",
            "Empty input · reversed register":"@SE_5.emptyAdapter",
            "Pascal · sum on the cover":"@SE_2.coverSum",
        })
        for alias in ("Balanced parentheses, exact test", "Hamilton path", "Pigeonhole principle",
                      "Pigeonhole principle on Fin", "Collision of prefix states"):
            self.index.pop(alias)
        self.names = {}
        self.ref = {}

    def put(self,x,y,p,font="Sans",size=11,color=INK,right=False):
        if right:
            x -= width(p,font,size)
        assert x >= 18 and y <= H-18, (self.n,x,y,p)
        self.c.setFillColor(HexColor(color))
        for f,b,z in runs(p,font,size):
            self.c.setFont(f,z)
            self.c.drawString(x,H-y,b)
            x += pdfmetrics.stringWidth(b,f,z)
        if x>R+1:
            raise ValueError((self.n,p,x))
        return x

    def box(self,x,y,w,h,co):
        self.c.setFillColor(HexColor(co))
        self.c.rect(x,H-y-h,w,h,stroke=0,fill=1)

    def link(self,x,y,r,b,where):
        rect = x,H-b,r,H-y
        if where.startswith("https"):
            self.c.linkURL(where,rect,relative=0,thickness=0)
        else:
            self.c.linkRect("",where,rect,relative=0,thickness=0)

    def page(self,heading=None,scope=None):
        if self.n:
            if self.page_notes:
                lines = [line for tag in self.page_notes
                         for line in flow(f"§{tag}    {self.notes[tag]}",R-L,"Sans",9.6)]
            else:
                lines = flow(self.scope,R-L,"Sans",9.6)
            if len(lines)>2:
                raise ValueError((self.n,lines))
            for j,line in enumerate(lines):
                self.put(L,777-12*(len(lines)-1-j),line,"Sans",9.6,MUTED)
            self.page_notes = []
            self.c.showPage()
        self.n += 1
        self.y = 63
        if heading is not None:
            self.title = heading
        if scope is not None:
            self.scope = scope
        if self.n==1:
            return
        self.put(L,33,"DISCRETE MATHEMATICS     /     LEAN 4","SansB",10,TEAL)
        self.link(L,14,251,43,"contents")
        self.put(R,33,self.title,"SansB",10,MUTED,True)
        self.box(L,45,R-L,.65,RULE)
        self.box(L,789,R-L,.65,RULE)
        for x,title,key in [(L,"Contents","contents"),(120,"Subject index","index"),(211,"Proof index",SITE+"verification/Discrete/"),(301,"Lean project",SITE+"verification/Discrete/Discrete.zip")]:
            r=self.put(x,811,title,"SansB",10,TEAL)
            self.link(x,795,r+5,824,key)
        self.put(R,812,str(self.n),"SansB",12,INK,True)
        self.limit=748 if scope or self.scope else 760

    def mark(self,key,title,level=0):
        self.c.bookmarkPage(key,fit="FitH",top=H-min(self.y-33,706))
        self.c.addOutlineEntry(title,key,level=level,closed=True)

    def cover(self,ref):
        self.ref = ref
        self.page()
        self.box(0,0,W,H,INK)
        self.put(L,68,"AItoBit     /     UNDERGRADUATE MATHEMATICS","SansB",12,"#98e2ca")
        self.put(L,170,"Discrete Mathematics","Body",44,WHITE)
        self.put(L,225,"with Lean 4","Body",44,WHITE)
        self.put(L,282,"Proofs, algorithms and finite structures","Sans",21,"#a4e4d7")
        from math import comb
        for n in range(8):
            if n in (0,3,4):
                self.put(L,361+n*38,f"Row {n}","SansB",11,"#98e2ca")
            for k in range(n+1):
                x = W/2 + (k-n/2)*53
                y = 357 + n*38
                if n>0:
                    for side in (-1,1):
                        if (side==1 and k<n) or (side==-1 and k>0):
                            self.c.setStrokeColor(HexColor("#366076"))
                            self.c.line(x,H-y+13,x+side*26.5,H-y+25)
                self.c.setFillColor(HexColor("#98e2ca" if (n,k) in [(3,0),(3,1),(4,1)] else "#f2f4ec"))
                self.c.circle(x,H-y,13,stroke=0,fill=1)
                s=str(comb(n,k))
                self.put(x-width(s,"SansB",12)/2,y+4,s,"SansB",12,INK)
        self.put(422,480,"1 + 3 = 4","SansB",13,"#98e2ca")
        self.put(L,660,"Each interior entry adds its two parents. Predict the total in row 8.","Sans",13,"#98e2ca")
        self.put(L,700,"Why does each row sum to twice the previous one?","Body",16,WHITE)
        self.put(L,726,f"Follow the count in Section 6.4, page {ref.get('lessons',{}).get('6.4',0)}   →","SansB",12,"#98e2ca")
        self.link(L,684,R,736,"s6.4")
        self.put(L,790,"FOURTH EDITION     /     DECEMBER 2026","SansB",11,"#98e2ca")
        self.put(R,790,"Lean 4.36.0   ·   Std","Sans",11,WHITE,True)

    def contents(self,ref):
        self.page("Course map")
        self.mark("contents","Contents")
        self.put(L,96,"Contents","Body",30)
        self.put(L,123,"Choose a starting point or follow Chapters 1–13 in order.","Sans",12,MUTED)
        rows=[("","Reading guide","guide",3),("","The first proof","first",ref.get("first",0)),
              ("","Choose a route","routes",ref.get("routes",0))]
        rows += [(f"{i:02}",t,f"c{i}",ref.get("chapters",{}).get(i,0)) for i,t in self.titles.items()]
        rows += [("","Verification and project files","verify",ref.get("verify",0)),
                 ("","Subject and symbol indexes","index",ref.get("index",0))]
        for j,(num,t,key,p) in enumerate(rows):
            y=151+j*23
            self.put(L,y,num,"SansB",11,TEAL)
            self.put(L+39,y,t,"Body",12.4)
            self.put(R,y,str(p),"SansB",11,TEAL,True)
            self.link(L,y-15,R,y+6,key)
            self.box(L,y+7,R-L,.45,RULE)
        self.put(L,628,"A–C   /   Toolkit                E.1–E.6   /   Extensions","SansB",12,TEAL)
        for j,(tag,title) in enumerate([("A","Order"),("B","Binary length"),("C","Registers"),
                ("E.1","Primes"),("E.2","Binomial sums"),("E.3","Fibonacci"),
                ("E.4","Pigeonholes"),("E.5","Word reversal"),("E.6","Short errors")]):
            x=L+173*(j//3)
            y=653+21*(j%3)
            self.put(x,y,tag+"   "+title,"Sans",11)
            self.link(x,y-14,x+160,y+5,"s"+tag)
        self.put(L,748,"Read online    /    aitobit.github.io/math-books/read/discrete/","SansB",12,TEAL)
        self.link(L,730,R,758,SITE+"read/discrete/")

    def format(self,k,p):
        if k=="table":
            key=figure_id(p)
            if key in discrete_diagrams.DIAGRAMS:
                height,data=discrete_diagrams.height(key),None
            else:
                rows=TABLES[key]["cells"]
                if not rows or any(len(row)!=len(rows[0]) for row in rows):
                    raise ValueError(f"Nonrectangular table {key}")
                widths=[max(width(cell,"SansB",10.8) for cell in col)+18 for col in zip(*rows)]
                # Reserve a minimum for short columns, wrap long explanations.
                n=len(widths)
                floor=min(48,(R-L)/n)
                spans=[max(w,floor) for w in widths]
                if sum(spans)>R-L:
                    scale=(R-L-floor*n)/sum(w-floor for w in spans)
                    spans=[floor+(w-floor)*scale for w in spans]
                else:
                    spans=[w+(R-L-sum(spans))/n for w in spans]
                data=[]
                height=0
                for row in rows:
                    cells=[flow(cell,span-14,"SansB",10.8) for span,cell in zip(spans,row)]
                    row_height=10+14*max(1,max(map(len,cells)))
                    data.append((row_height,list(zip(spans,cells))))
                    height+=row_height
            return height+14*len(flow(p,R-L,"Sans",10.9))+21,data
        if k=="code":
            lines=[]
            for row in p.expandtabs(2).splitlines():
                while len(row)>85:
                    i=row.rfind(" ",0,85)
                    if i<9:
                        i=84
                    lines.append(row[:i])
                    row="    "+row[i:].lstrip()
                lines.append(row)
            return 25+len(lines)*12.6,lines
        f,z,h,col,pad={
            "chapter": ("Body",25,31,INK,16),
            "lesson": ("Body",19.8,25,TEAL,13),
            "guide": ("Body",24,30,INK,14),
            "verify": ("Body",24,30,INK,14),
            "workshop": ("SansB",16,20,TEAL,12),
            "exercise": ("SansB",13,16,CLAY,4),
            "result": ("SansB",13,16,TEAL,4),
            "takeaway": ("SansB",11.6,15,TEAL,15),
            "hint": ("Sans",11.6,15,MUTED,11),
            "scope": ("Sans",11.6,15,MUTED,11),
            "answer": ("Body",11.65,15.5,INK,8)
        }.get(k,("Body",11.65,15.5,INK,9))
        ls=flow(p,R-L-(12 if k=="hint" else 0),f,z)
        return len(ls)*h+pad,(ls,f,z,h,col)

    def draw(self,k,p,n,lesson,name):
        size,data=self.format(k,p)
        y=self.y
        if k=="table":
            key=figure_id(p)
            self.loc["figures"][key]=self.n
            if data is None:
                discrete_diagrams.draw(self.c,L,H-y,key)
                y+=discrete_diagrams.height(key)
            else:
                for i,(row_height,row) in enumerate(data):
                    self.box(L,y,R-L,row_height,INK if i==0 else (TINT if i%2 else MIST))
                    x=L
                    for span,lines in row:
                        for j,cell in enumerate(lines):
                            if width(cell,"SansB",10.8)>span-10:
                                raise ValueError((key,cell,span))
                            self.put(x+7,y+16+j*14,cell,"SansB",10.8,WHITE if i==0 else INK)
                        x+=span
                    y+=row_height
            for j,line in enumerate(flow(p,R-L,"Sans",10.9)):
                self.put(L,y+15+14*j,line,"Sans",10.9,MUTED)
        elif k=="code":
            if name:
                self.loc["declarations"][name]=self.n
                self.c.bookmarkPage("d"+name,fit="FitH",top=H-y+48)
            self.box(L,y+1,R-L,size-11,MIST)
            self.box(L,y+1,2.1,size-11,TEAL)
            for i,t in enumerate(data):
                self.put(L+11,y+14+i*12.6,t,"Mono",9.45,TEAL if t.startswith(("theorem ","def ","inductive ","structure ")) else INK)
        else:
            ls,f,z,h,col=data
            if k=="hint":
                self.box(L,y,2,size-10,RULE)
            for j,line in enumerate(ls):
                self.put(L+(12 if k=="hint" else 0),y+z+j*h,line,f,z,col)
        self.y += size

    def body(self):
        items=self.items
        current_question = ""
        for i,item in enumerate(items):
            k,p,n,lesson,name=item
            if k in ("chapter","guide","verify"):
                self.page(f"{n:02}    /    {p}" if k=="chapter" else p,self.scopes.get(n,"") if k=="chapter" else "")
                key=f"c{n}" if k=="chapter" else k
                if k=="chapter":
                    self.loc["chapters"][n]=self.n
                    p=f"{n}. {p}"
                else:
                    self.loc[k]=self.n
                self.mark(key,p)
            if n==0 and p.startswith("Try the first proof."):
                self.page("First proof and study routes")
                self.loc["first"]=self.n
                self.mark("first","The first proof",1)
                self.draw("guide","A proof you can run",0,"","")
                self.draw("text","On paper, start with the two goals below. To run the proof, extract the Lean project linked in the footer and open Discrete.lean in its folder. Find pack in §1.1.",0,"","")
                self.draw("code",next(t for r,t,_,_,q in items if q=="MathBooks.Discrete.S1_1.pack"),0,"","")
            if n==0 and p.startswith("First course."):
                if self.y>390:
                    self.page("Study routes")
                self.loc["routes"]=self.n
                self.mark("routes","Choose a route",1)
                self.draw("workshop","Choose a route",0,"","")
            if k=="lesson" and lesson in ("13.2","13.4","13.5","13.R","B","C","E.3") and self.y>300:
                self.page()
            # Keep each statement, its English proof and corresponding listing together.
            j=i+1
            if k in ("exercise","result","answer","workshop","lesson","argument","text"):
                until={"exercise":{"text","hint"},"result":{"text","argument","code"},"answer":{"code"},
                       "workshop":{"text","code"},"lesson":{"text"},"argument":{"code"},"text":{"code"}}[k]
                while j<len(items) and items[j][0] in until:
                    j+=1
                    if items[j-1][0] in ("code","hint") or j-i>4:
                        break
                if k=="lesson" and j<len(items) and items[j][0]=="table":
                    j+=1
            if k=="workshop" and j<len(items) and items[j][0]=="result":
                j+=1
                while j<len(items) and items[j][0] in {"text","argument","code"}:
                    j+=1
                    if items[j-1][0]=="code":
                        break
            if k=="answer" and j<len(items):
                while j<len(items) and items[j][0] in ("takeaway","text"):
                    j+=1
            if k=="exercise" and j<len(items) and items[j][0]=="answer":
                last=j+1
                if last<len(items) and items[last][0]=="code":
                    last+=1
                if sum(self.format(a,b)[0] for a,b,*_ in items[i:last])<440:
                    j=last
            if k=="table" and j<len(items) and items[j][0] in ("argument","answer"):
                j+=1
            h=self.format(k,p)[0]
            block=h+sum(self.format(a,b)[0]for a,b,*_ in items[i+1:j])
            gap=15 if k in ("lesson","workshop") else 0
            if self.y+gap+min(block,680)>self.limit and self.y>63:
                self.page()
                gap=0
            self.y+=gap
            if lesson and lesson not in self.page_notes:
                self.page_notes.append(lesson)
            if k=="lesson":
                self.loc["lessons"][lesson]=self.n
                subtitle=p.split(" · ",1)[1]
                # Preserve lesson titles in the outline. Use subject names for lookup.
                self.names[lesson]=subtitle
                if not re.match(r"^(?:A |An |The |How |What |When |Why |Which |Can |Is |Does )",subtitle):
                    if not any(v==lesson and k.casefold() in subtitle.casefold() for k,v in self.index.items()):
                        self.index[subtitle]=lesson
                self.mark("s"+lesson,p,1)
            if k=="exercise":
                current_question=p.split()[1]
                self.loc["practice"].setdefault(lesson,self.n)
                self.loc["exercises"][current_question]=self.n
                self.c.bookmarkPage("q"+current_question,fit="FitH",top=H-self.y+24)
            if k in {"exercise","hint"}:
                self.link(L,self.y,R,self.y+h,"a"+current_question)
            if k=="answer":
                number=p.split()[1].rstrip(".")
                self.loc["answers"][number]=self.n
                self.c.bookmarkPage("a"+number,fit="FitH",top=H-self.y+24)
                self.link(L,self.y,R,self.y+h,"q"+number)
            if n==0 and k=="text":
                for prefix,dest in [("First course.","1.1"),("Computing route.","3.R"),("Proof route.","1.4")]:
                    if p.startswith(prefix):
                        self.link(L,self.y,R,self.y+h,"s"+dest)
            if k=="text" and n==0:
                for prefix,target in [("Two choices","6.4"),("Counting memory","13.R"),("Order of evidence","1.1"),
                                      ("Testing a comparison","12.1"),("Choosing a witness","1.4"),("Checking a result","E.6")]:
                    if p.startswith(prefix):
                        self.link(L,self.y,R,self.y+h,"s"+target)
            self.draw(k,p,n,lesson,name)
            if k=="lesson" and lesson in {"1.7","3.R","4.2","A","B","C","13.R","E.6"}:
                other={"1.7":"A","3.R":"B","4.2":"C","13.R":"E.6"}
                target=(other | {v:u for u,v in other.items()})[lesson]
                page=self.ref.get("lessons",{}).get(target,0)
                self.put(L,self.y+10,f"Related argument    /    §{target}    ·    p. {page}","SansB",10,CLAY)
                self.link(L,self.y-2,L+260,self.y+15,"s"+target)
                self.y+=20
            if k=="chapter":
                caption = CAPTIONS["Discrete"] = discrete_figures.CAP[n]
                self.c.saveState()
                self.c.translate(L+21, H-self.y-210)
                plate = Plate(self.c,"Discrete")
                if n in (2,3,10,14):
                    key={2:"2.R",3:"3.R",10:"10.6",14:"C"}[n]
                    self.link(L,self.y,R,self.y+210,"s"+key)
                if n==15:
                    for row,(ext,_,prior) in enumerate(discrete_figures.PREREQUISITES):
                        top=self.y+13+30*row
                        self.link(L+25,top,L+380,top+28,"s"+ext)
                        self.link(L+381,top,R,top+28,"s"+prior)
                discrete_figures.paint(plate,n)
                self.c.restoreState()
                self.y += 220
                for text in flow(f"Chapter {n}.  "+caption,R-L,"Sans",11.2):
                    self.put(L,self.y+11,text,"Sans",11.2,MUTED)
                    self.y += 15
                self.y += 14
                svg = SOURCE.parents[1] / "web/first-year/Discrete" / f"{n}.svg"
                svg.write_text("\n".join(plate.svg+["</svg>"])+"\n",encoding="utf-8")
            if self.y>self.limit+2:
                raise ValueError((self.n,self.y,p[:35]))

    def finish(self):
        if self.y+271>self.limit:
            self.page()
        self.draw("result","Reproduce the build",0,"","")
        self.draw("code","lake build\nlake env lean Audit.lean\nlake env leanchecker -v Discrete",0,"","")
        self.draw("text","The proof index pairs each English statement with its named Lean declaration. Select an exercise heading to reach its solution and select a solution to return to the question.",0,"","")
        for t,link in [("Full Lean project",SITE+"verification/Discrete/Discrete.zip"),("Declaration index and assumptions",SITE+"verification/Discrete/"),("Read and practise by chapter",SITE+"read/discrete/"),("Verso edition",SITE+"MathBooks/Discrete/")]:
            self.put(L,self.y+19,t+"   ↗","SansB",12,TEAL)
            self.link(L,self.y,R,self.y+28,link)
            self.y+=30
        assert self.y<self.limit
        for j,(title,lesson) in enumerate(sorted(self.index.items(),key=lambda x:x[0].lower())):
            if j%64==0:
                self.page("Subject index","")
                if j==0:
                    self.mark("index","Subject index")
                    self.loc['index']=self.n
                self.put(L,91,"Subject index","Body",25)
                self.put(L,121,"Select a term to open its lesson.","Sans",11.6,MUTED)
                self.put(R,121,"Verification and downloads   →","SansB",11.6,TEAL,True)
                self.link(R-180,105,R,128,"verify")
            x=L+265*((j%64)//32)
            y=153+19*(j%32)
            z=min(10.65,215/width(title,"Sans",1))
            self.put(x,y,title,"Sans",z)
            if lesson.startswith("@"):
                name="MathBooks.Discrete."+lesson[1:]
                pg,anchor=self.loc["declarations"][name],"d"+name
            else:
                pg,anchor=self.loc["lessons"][lesson],"s"+lesson
            self.put(x+246,y,str(pg),"SansB",10.6,TEAL,True)
            self.link(x,y-12,x+247,y+5,anchor)
        self.page("Symbols and synthesis","")
        self.mark("symbols","Symbols and synthesis")
        self.loc["symbols"]=self.n
        self.put(L,94,"Symbol index","Body",26)
        for j,(symbol,meaning,lesson) in enumerate([
            ("¬  ∧  ∨","Negation, conjunction and disjunction","1.1"),
            ("→  ↔","Implication and equivalence","1.1"),
            ("∀  ∃","Universal and existential quantifiers","1.4"),
            ("∈  ⊆","Membership and containment","2.1"),
            ("∘","Composition of functions","2.3"),
            ("∣","Divisibility","4.1"),
            ("C(n,k)","Pascal coefficients","6.4"),
            ("P(A | B)","Conditional probability","7.2"),
            ("ε","Empty word","13.1"),
            ("Fin n","Natural labels below n","E.4"),
            ("++","Concatenation","13.3"),
            ("F(n)","Fibonacci term","E.3")]):
            y=136+27*j
            self.put(L,y,symbol,"Mono",12,TEAL)
            self.put(L+98,y,meaning,"Body",12)
            self.put(R,y,f"§{lesson}    /    {self.loc['lessons'][lesson]}","SansB",11,TEAL,True)
            self.link(L,y-17,R,y+6,"s"+lesson)
        self.put(L,504,"From bits to a short counterexample","Body",19)
        for j,lesson in enumerate(("B","11.2","13.R","E.4","E.6")):
            y=540+30*j
            self.put(L,y,lesson,"SansB",11,CLAY)
            self.put(L+46,y,self.names[lesson],"Body",12)
            self.put(R,y,str(self.loc["lessons"][lesson]),"SansB",11,TEAL,True)
            self.link(L,y-17,R,y+6,"s"+lesson)
        self.put(L,713,"Return to the study routes   →","SansB",12,TEAL)
        self.link(L,694,R,724,"routes")
        self.loc["pages"]=self.n
        self.c.save()
        return self.loc


def build(ref):
    edition=Print()
    edition.cover(ref)
    edition.contents(ref)
    edition.body()
    return edition.finish()


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("fonts",type=Path)
    fonts(cli.parse_args().fonts)
    (SOURCE.parents[1] / "web/first-year/Discrete/captions.json").write_text(
        json.dumps(discrete_figures.CAP,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    ref=build({})
    if build(ref)!=ref:
        raise ValueError("Print pagination changed on the second pass")
    MAP.write_text(json.dumps(ref,indent=2)+"\n",encoding="utf-8")
    src=SOURCE.read_text(encoding="utf-8")
    pages=iter([1]+[ref["chapters"][n] if k=="chapter" else ref["lessons"][s] if k=="lesson" else ref["verify"]
                    for k,_,n,s,_ in stream() if k in ("chapter","lesson","verify")])
    src=re.sub(r"books/Discrete\.pdf#page=\d+",lambda m:f"books/Discrete.pdf#page={next(pages)}",src)
    assert next(pages,None) is None
    SOURCE.write_text(src,encoding="utf-8")
    print(ref["pages"],"pages,",len(ref["declarations"]),"formal results")
