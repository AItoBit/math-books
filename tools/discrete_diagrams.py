"""Small vector illustrations, drawn once for print and reflowable reading."""
from html import escape
from reportlab.lib.colors import HexColor
from discrete_book import DIR, TABLES

NAVY, SEA, RUST, PAPER = "#143449", "#006b65", "#9d432e", "#edf5f2"
HEIGHT = {
    "1.5": 100, "1.8": 118, "4.5": 95, "5.2": 110, "5.3": 126,
    "6.5": 81, "7.Ra": 127, "8.3": 135, "9.5d": 96, "9.6d": 133,
    "9.Rd": 92, "10.2": 92, "10.4d": 90, "10.8d": 101, "10.Rd": 96,
    "11.2": 90, "11.5": 112, "11.Rd": 96, "12.3d": 113,
    "13.1": 122, "13.R": 88, "B": 88, "E.3": 114, "E.4": 93,
}
DIAGRAMS = set(HEIGHT)


def height(key):
    """Use actual diagram bounds, independent of the number of data rows."""
    return HEIGHT.get(key, 25*len(TABLES[key]["cells"]))


def draw(c, x0, y0, key):
    h = height(key)
    c.saveState()
    c.translate(x0,y0-h)
    c.setFillColor(HexColor(PAPER))
    c.rect(0,0,514,h,fill=1,stroke=0)
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 514 {h}" role="img">',
           f'<title>{escape(TABLES[key]["caption"])}</title>',
           f'<rect width="514" height="{h}" fill="{PAPER}"/>']

    def line(x,y,r,b,co=NAVY,w=1.6):
        c.setStrokeColor(HexColor(co))
        c.setLineWidth(w)
        c.line(x,h-y,r,h-b)
        out.append(f'<path d="M{x} {y}L{r} {b}" stroke="{co}" stroke-width="{w}"/>')

    def dot(x,y,co=SEA,r=6,empty=False):
        color=PAPER if empty else co
        c.setFillColor(HexColor(color))
        c.setStrokeColor(HexColor(co))
        c.setLineWidth(1.4)
        c.circle(x,h-y,r,fill=1,stroke=1)
        out.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}" stroke="{co}" stroke-width="1.4"/>')

    def text(x,y,t,col=NAVY,z=12):
        c.setFillColor(HexColor(col))
        c.setFont("SansB",z)
        c.drawCentredString(x,h-y,str(t))
        out.append(f'<text x="{x}" y="{y}" text-anchor="middle" fill="{col}" font-size="{z}" '
                   f'font-family="sans-serif" font-weight="600">{escape(str(t))}</text>')

    def arrow(x, y, u, v, col=SEA):
        from math import hypot
        d=hypot(u-x,v-y)
        a,b=(u-x)/d,(v-y)/d
        line(x,y,u,v,col)
        for sign in (-1,1):
            line(u,v,u-6*a+sign*3*b,v-6*b-sign*3*a,col)

    def node(x,y,label,col=SEA,r=12):
        dot(x,y,col,r)
        text(x,y+4,label,"#ffffff",11)

    if key=="1.5":
        for i,t in enumerate(["false","true"]):
            x=239+149*i
            y=46+34*i
            text(x,17,"Column "+t)
            text(52,y+4,"Row "+t)
            arrow(93 if i==0 else 262,y,x-26,y,SEA)
            text(x,y+4,"yes",SEA)
            text(627-x,y+4,"no",RUST)
    if key=="1.8":
        for j in range(9):
            text(45+53*j,109,j)
        for i,col in enumerate((SEA,RUST,NAVY,SEA)):
            x,y=45+106*i,22+21*i
            line(x,y,x+106,y,col,3)
            dot(x,y,col,5)
            dot(x+106,y,col,5,True)
            text(x+53,y-5,f"k = {i}",col,10)
    if key=="5.3":
        for i,t in enumerate(("Before","Once","Twice")):
            x=85+172*i
            d=1 if i!=1 else -1
            text(x,16,t)
            for a in (-1,1):
                line(x,40,x+a*32,73)
                line(x+d*32,73,x+d*32+a*21,110)
                dot(x+d*32+a*21,110)
            dot(x-d*32,73)
            node(x,40,"3,2",NAVY,15)
            node(x+d*32,73,"2,1",NAVY,15)
    if key=="7.Ra":
        line(48,98,315,98)
        line(48,98,48,12)
        line(48,98,300,15,SEA,2.5)
        for x,y,t in [(48,98,"0"),(174,56.5,"1/4"),(300,15,"1/2")]:
            if x>48:
                line(x,y,x,98,NAVY,.6)
                line(48,y,x,y,NAVY,.6)
            dot(x,y,SEA,4)
            text(x,116,t)
        text(28,20,"1")
        text(25,60,"1/2")
        text(406,38,"Fair marginals")
        text(406,63,"Variance = 2j",SEA)
        text(406,100,"Joint weight j")
    if key=="8.3":
        for level,cost in enumerate((7,3,1,0)):
            y=18+34*level
            for j in range(2**level):
                x=16+310*(j+.5)/2**level
                if level<3:
                    for sign in (-1,1):
                        line(x,y,x+sign*310/2**(level+2),y+34)
                if cost:
                    node(x,y,str(cost),SEA,11)
                else:
                    dot(x,y,NAVY,5)
            text(412,y+4,("1 × 7 = 7","2 × 3 = 6","4 × 1 = 4","Total cost 17")[level])
    if key=="9.5d":
        dot(126,48,SEA,45,True)
        for x,t in [(103,"x"),(149,"y"),(126,"z")]:
            dot(x,52,NAVY,4)
            text(x,40,t)
        text(343,36,"One member z in both classes")
        text(343,60,"[x] = [z] = [y]",SEA)
    if key=="9.6d":
        for x in range(6,10):
            for y in range(9,12):
                dot(41+25*x,114-9*y,SEA,2.3)
        line(41,114,295,114)
        line(41,114,41,8)
        for i,j in [(6,4),(2,9),(6,9)]:
            x,y=41+25*i,114-9*j
            line(x,y,41,y,NAVY,.6)
            line(x,y,x,114,NAVY,.6)
            dot(x,y,RUST if i==6 and j==9 else SEA)
            text(x+23,y+15,f"({i},{j})")
        text(394,49,"Dots show common")
        text(394,67,"upper bounds.")
        text(394,96,"Join = (6,9)",RUST)
    if key=="9.Rd":
        for i,j,t,col in [(49,32,"A",NAVY),(133,32,"B",NAVY),(219,32,"C",SEA),
                          (288,32,"u",NAVY),(349,32,"x",NAVY),(411,32,"y",SEA),(472,32,"v",SEA)]:
            node(i,j,t,col)
        for x,y,u,v in [(63,29,119,29),(119,36,63,36),(147,32,205,32),
                        (302,32,335,32),(363,32,397,32),(425,32,458,32)]:
            arrow(x,y,u,v)
        text(132,73,"Two stops share a ticket.")
        text(380,73,"Travel via representatives.")
    if key=="10.4d":
        for x,col,label in [(49,SEA,"y"),(135,NAVY,"x"),(222,NAVY,"z")]:
            node(x,37,label,col)
        arrow(63,37,121,37)
        line(111,58,156,58,RUST,3)
        line(111,68,243,68,NAVY,3)
        text(378,32,"Reachable from x:  x",RUST)
        text(378,57,"Cannot reach y:  x, z")
    if key=="10.8d":
        line(53,77,117,19)
        line(117,19,181,77)
        line(53,77,181,77,RUST,3)
        node(53,77,"0",SEA)
        node(117,19,"1",NAVY)
        node(181,77,"2",SEA)
        text(352,34,"Force opposite slots at 0 and 1.")
        text(352,55,"Vertex 2 then clashes with 0.",RUST)
        text(352,77,"A third slot resolves the clash.")
    if key=="10.Rd":
        dot(55,34,NAVY,20,True)
        for y in (46,57):
            line(55,y,148,y,SEA,2.5)
        for x,t in [(55,"0"),(148,"1"),(230,"2")]:
            node(x,51,t,NAVY)
        text(380,31,"Endpoints   0 0   0 1   0 1")
        text(380,58,"Degrees   4, 2, 0",SEA)
    if key=="11.Rd":
        for j in range(8):
            x=40+62*j
            col=SEA if j<4 else NAVY if j<6 else RUST
            node(x,57,format(j,"03b"),col,17)
            text(x,23,("0" if j<4 else "10" if j<6 else "11"),col)
    if key=="12.3d":
        for x,y,name,co in [(55,27,"x=1",SEA),(55,85,"y=1",SEA),(165,56,"t=0",RUST),
                            (296,27,"u=1",NAVY),(296,85,"v=1",NAVY)]:
            node(x,y,name,co,20)
        for x,y,u,v in [(76,27,144,53),(76,85,144,59),(77,24,274,24),(77,87,274,87),
                        (186,53,274,31),(186,59,274,81),(318,27,386,40),(318,85,386,46)]:
            arrow(x,y,u,v)
        text(440,46,"low = 0")
        text(440,87,"carry = 1",RUST)
        text(165,103,"carry = NAND(t,t)",RUST,10)
    if key=="13.1":
        for i,x in enumerate([119,379]):
            text(x,20,["wrap   (())   4","join   ()()   4"][i])
            for j in ([0] if not i else [-1,1]):
                a=x+57*j
                line(x,27,a,44)
                text(a,60,"wrap   ()   2",SEA)
                line(a,66,a,84)
                text(a,103,"empty   0",RUST)
    if key=="B":
        line(42,44,462,44)
        for i in range(4,17):
            x=42+(i-4)*35
            line(x,40,x,49,RUST if i in (4,8,16) else NAVY)
            if i in (4,7,8,9,16):
                text(x,65,str(i))
        text(104,24,"3 bits")
        text(316,24,"4 bits")
        for i in [7,8,9]:
            dot(42+(i-4)*35,44,SEA,4)
    if key=="E.3":
        for i,tiles in enumerate(((2,1,2,2),(2,2,1,2))):
            y=18+48*i
            left=29
            for k in tiles:
                w=37*k
                color=SEA if k==1 else NAVY
                c.setFillColor(HexColor(color))
                c.rect(left,h-y-22,w-3,22,stroke=0,fill=1)
                out.append(f'<rect x="{left}" y="{y}" width="{w-3}" height="22" fill="{color}"/>')
                left+=w
            text(396,y+15,["3 × 5 = 15","2 × 3 = 6"][i])
        for y in range(4,105,7):
            line(138.5,y,138.5,y+4,RUST,2)
    if key=="4.5":
        for i in range(8):
            x=120+49*i
            text(x,16,i)
            for k,step in enumerate([3,2]):
                val=step*i%8
                dot(x,34+k*26,SEA if k==0 or i<4 else RUST,10)
                text(x,38+k*26,val,"#ffffff")
        for y,s in zip([16,38,64],["Lane","Stride 3","Stride 2"]):
            text(52,y,s)
        for i in range(4):
            x=120+49*i
            text(x,85,f"{i} • {i+4}",RUST,10)
        text(52,85,"Same bank",RUST,10)
    if key=="5.2":
        for i in range(3):
            y=20+30*i
            for j in range(3):
                x=72+184*j
                if j<2:
                    line(x+13,y,x+171,y)
                    text(x+92,y-3,"+3",SEA)
                dot(x,y,SEA if j==0 else NAVY,12)
                text(x,y+4,8+i+3*j,"#ffffff")
    if key=="6.5":
        for i in range(7):
            x=62+i*65
            text(x,17,i+1,NAVY)
            if i in (2,3):
                line(x,22,x,53,RUST,4)
            else:
                dot(x,38,SEA,9)
        for x,t in [(94,"2 tiles"),(224,"0 tiles"),(387,"3 tiles")]:
            text(x,68,t)
    if key=="10.2":
        pts=[(27,44),(77,18),(137,26),(137,61),(77,67)]
        for i,(x,y) in enumerate(pts):
            line(x,y,*pts[(i+1)%5],NAVY if i!=4 else RUST,1.5 if i!=4 else 3.5)
        for i,(x,y) in enumerate(pts):
            dot(x,y,SEA if i%2==0 else NAVY,10)
            text(x,y+4,"ABCDE"[i]+("+" if i%2==0 else "−"),"#ffffff",10)
        text(338,31,"A and E must receive the same color.")
        text(338,52,"The closing edge forbids this.",RUST)
    if key=="11.2":
        for x,y,r,b in [(135,10,75,35),(135,10,195,35),(75,35,45,62),(75,35,105,62),
                        (195,35,165,62),(195,35,225,62)]:
            line(x,y,r,b)
            dot(x,y,SEA,4)
            text((x+r)/2,(y+b)/2-3,"0" if r<x else "1",RUST,10)
        for y,level in [(10,0),(35,1),(62,2)]:
            text(16,y+4,level,SEA,10)
        for j in range(4):
            dot(45+j*60,62,NAVY,9)
            text(45+j*60,66,["00","01","10","11"][j],"#ffffff",10)
        text(377,31,"Two questions give four leaves.")
        text(377,51,"A fifth outcome needs more depth.",RUST)
    if key=="11.5":
        for x,y,a,b,w,name in [(52,80,132,17,7,"b"),(132,17,212,80,7,"c"),(52,80,212,80,3,"a")]:
            line(x,y,a,b,SEA if w==3 else NAVY,3 if w==3 else 1.6)
            dot(x,y)
            text((x+a)/2+(-12 if name=="b" else 12 if name=="c" else 0),(y+b)/2-8,f"{name} = {w}",RUST)
        dot(212,80)
        for x,y,t in ((41,98,"A"),(224,98,"B"),(152,16,"C")):
            text(x,y,t)
        for i,t in enumerate(("first    /    omit a = AB    /    14",
                              "second    /    omit b = AC    /    10",
                              "third    /    omit c = BC    /    10")):
            text(367,29+25*i,t,SEA if i else NAVY)
    if key=="13.R":
        for y,t in [(16,"00"),(60,"000")]:
            text(46,y+4,t)
            line(77,y,168,38)
        dot(168,38,SEA,14)
        text(168,42,"q","#ffffff")
        line(182,38,298,38)
        text(240,29,"Suffix 11")
        dot(300,38,NAVY,10)
        text(409,32,"One final state")
        text(409,51,"Two required decisions",RUST)
    if key=="E.4":
        for j in range(5):
            x=142+78*j
            if j!=2:
                target=142+78*(j if j<2 else j-1)
                line(x,16,target,59)
                dot(target,59,SEA,11)
                text(target,63,j if j<2 else j-1,"#ffffff")
            dot(x,16,RUST if j==2 else NAVY,11)
            text(x,20,j,"#ffffff")
        for d in (-1,1):
            line(284,16-14*d,312,16+14*d,NAVY,1.7)
        text(59,20,"Old label")
        text(59,63,"New label")
    c.restoreState()
    (DIR/f"figure-{key}.svg").write_text("\n".join(out+["</svg>"])+"\n",encoding="utf-8")
