"""Small vector illustrations, drawn once for print and reflowable reading."""
from html import escape
from reportlab.lib.colors import HexColor
from discrete_book import DIR, TABLES

NAVY, SEA, RUST, PAPER = "#143449", "#006b65", "#9d432e", "#edf5f2"
DIAGRAMS = {"1.8","4.5","5.2","6.5","10.2","11.2","11.5","13.R","E.4"}


def height(key):
    """Use actual diagram bounds, independent of the number of data rows."""
    return {"5.2":110,"10.2":88,"11.2":86,"E.4":88,"4.5":95}.get(key,25*len(TABLES[key]["cells"]))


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

    if key=="1.8":
        for j in range(7):
            text(52+68*j,88,j)
        for i,col in enumerate((SEA,RUST,NAVY)):
            x,y=52+136*i,17+22*i
            line(x,y,x+136,y,col,3)
            dot(x,y,col,5)
            dot(x+136,y,col,5,True)
            text(x+68,y-5,f"k = {i}",col,10)
        for i in range(5):
            line(460+10*i,61,465+10*i,61,SEA,2)
        dot(460,61,SEA,5)
        text(485,54,"k = 3",SEA,10)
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
            text(x,y+4,"ABCDE"[i],"#ffffff")
        text(338,31,"A and E must receive the same color.")
        text(338,52,"The closing edge forbids this.",RUST)
    if key=="11.2":
        for x,y,r,b in [(135,10,75,35),(135,10,195,35),(75,35,45,62),(75,35,105,62),
                        (195,35,165,62),(195,35,225,62)]:
            line(x,y,r,b)
            dot(x,y,SEA,4)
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
        text(365,38,"Keep the edge of cost 3.")
        text(365,60,"Either edge of cost 7 completes the tree.")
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
        text(59,20,"Old label")
        text(59,63,"New label")
    c.restoreState()
    (DIR/f"figure-{key}.svg").write_text("\n".join(out+["</svg>"])+"\n",encoding="utf-8")
