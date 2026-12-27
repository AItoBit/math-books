"""Finite Probability. The same vector instructions drive print, Verso and EPUB."""
from html import escape
from fractions import Fraction

NAVY, SEA, RUST, LINE, PAPER = "#143442", "#006D67", "#A44222", "#A6BFBE", "#F1F6F5"
# Horizontal lengths encode the fractions, labels give exact values.
BARS = {
    2: ("Switch probabilities", [("On","1/4"),("Off","3/4")],
        "The more frequent outcome carries the loss. Count its weight three times as heavily."),
    6: ("Distribution of the number of true bits", [("Zero","1/4"),("One","1/2"),("Two","1/4")],
        "Two different pairs give one success. Their weights add in the middle bar."),
    9: ("Proportion defective within each group", [("Alarm","8/17"),("Quiet","2/83"),("All parts","1/10")],
        "The long bar belongs to a small group. Weight the first two bars by 17/100 and 83/100 to recover the third."),
    13: ("Mass still waiting after each trial", [("Start","1"),("One","1/2"),("Two","1/4"),("Three","1/8")],
         "Each failure keeps half of the preceding mass. The drop between adjacent bars is a first-success probability."),
    17: ("How the total variance splits", [("Within","1/4"),("Between","1"),("Total","5/4")],
         "The conditional means differ by two minutes. Their variation accounts for one of the five quarters of total variance."),
    19: ("Number of heads in three fair tosses", [("Zero","1/8"),("One","3/8"),("Two","3/8"),("Three","1/8")],
         "The three records with exactly two heads differ in the position of their single tail.")
}
TABLES = {
    3: ("Inspection of 100 parts", [
        ("Parts","Alarm","Quiet","All"),("Defective","8","2","10"),("Sound","9","81","90"),("All","17","83","100")],
        "Read across for defect status and down for the alarm. The upper left count belongs to both events."),
    5: ("Three tests on two bits", [
        ("Pair","First true","Second true","Equal"),("TT","Yes","Yes","Yes"),("TF","Yes","No","No"),
        ("FT","No","Yes","No"),("FF","No","No","Yes")],
        "Every pair of columns shares one successful row. The same row survives all three tests."),
    8: ("A zero covariance with exact dependence", [
        ("Mass","Offset U","Square V","Product UV"),("1/4","-1","1","-1"),("1/2","0","0","0"),("1/4","1","1","1")],
        "Opposite products cancel in the mean. Knowing the offset still determines its square."),
    12: ("The first two readings", [
        ("Pair","First","Second","Sum"),("TT","1","1","2"),("TF","1","0","1"),("FT","0","1","1"),("FF","0","0","0")],
        "At distance at least one from the mean, the two extreme rows remain. Together they weigh one half."),
    14: ("Transition probabilities", [
        ("Start","To zero","To one","Row sum"),("Zero","1 - a","a","1"),("One","b","1 - b","1")],
        "Multiply the first row by the current mass at zero and the second by the mass at one. Then add down each column."),
    16: ("Predicting delay in minutes", [
        ("Signal","Possible delays","Local mean","Local variance"),("Alarm","0 or 1","1/2","1/4"),
        ("Quiet","2 or 3","5/2","1/4")],
        "Each forecast sits halfway between two equally likely delays. Both squared errors on its block are one quarter.")
}
CAPTIONS = {k:v[2] for k,v in {**BARS, **TABLES}.items()}
CAPTIONS.update({
    4: "Eight defective and nine sound parts reach the alarm column. Condition on these seventeen parts.",
    15: "The blue trajectory starts at zero and alternates. The horizontal line starts at the unique stationary mass."
})


def drawing(k):
    shapes = []
    def label(x,y,s,c=NAVY,pt=12):
        shapes.append(("text",x,y,str(s),c,pt))
    def line(x,y,u,v,c=LINE,w=1):
        shapes.append(("line",x,y,u,v,c,w))
    def rect(x,y,w,h,c):
        shapes.append(("rect",x,y,w,h,c))
    rect(0,0,500,148,PAPER)
    if k in BARS:
        name, rows, _ = BARS[k]
        label(250,21,name,SEA,13)
        mx = max(Fraction(v) for _,v in rows)
        for i,(tag,value) in enumerate(rows):
            y = 33+(i+.5)*105/len(rows)
            label(57,y+4,tag)
            rect(108,y-5,305,10,"#D8E5E4")
            rect(108,y-5,305*float(Fraction(value)/mx),10,SEA if i==0 else "#296589")
            label(450,y+4,value)
    elif k in TABLES:
        name, rows, _ = TABLES[k]
        label(250,20,name,SEA,13)
        for i,row in enumerate(rows):
            y = 28+(i+.5)*112/len(rows)
            if i==1:
                rect(13,y-56/len(rows),474,112/len(rows),"#DBECE8")
            for j,text in enumerate(row):
                label(73+118*j,y+4,text,SEA if i==0 else NAVY,11.5)
    elif k==4:
        for i,(y,v,txt) in enumerate([(39,10,"Defective"),(110,90,"Sound")]):
            line(77,74,201,y,NAVY,1.3)
            for j in range(2):
                yy = y-17+34*j
                line(247,y,368,yy,SEA if j==0 else LINE,2)
                label(417,yy+4,("Alarm" if not j else "Quiet")+"   "+str(((8,2),(9,81))[i][j]),SEA if not j else NAVY)
            label(226,y+4,v)
            label(137,y-(7 if i==0 else -16),txt)
        label(47,78,"100 parts")
    elif k==15:
        for y, t in [(20,"1"),(64,"1/2"),(108,"0")]:
            line(57,y,464,y,RUST if y==64 else LINE,1.4)
            label(31,y+4,t)
        for i in range(7):
            x,y = 62+i*66,108-88*(i%2)
            if i: line(x-66,128-y,x,y,"#23658B",2.5)
            rect(x-3,y-3,6,6,"#23658B")
            label(x,127,i)
        label(260,143,"Number of updates",NAVY,11)
    else:
        raise KeyError(k)
    return shapes


def svg(k):
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 500 148" width="500" height="148" '
           'font-family="sans-serif" text-anchor="middle" role="img">', f'<title>{escape(CAPTIONS[k])}</title>']
    for kind,x,y,*a in drawing(k):
        if kind=="rect":
            w,h,col = a
            out.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{col}"/>')
        if kind=="line":
            u,v,col,w = a
            out.append(f'<line x1="{x}" y1="{y}" x2="{u}" y2="{v}" stroke="{col}" stroke-width="{w}"/>')
        if kind=="text":
            text,col,pt = a
            out.append(f'<text x="{x}" y="{y}" fill="{col}" font-size="{pt}">{escape(text)}</text>')
    return "".join(out)+"</svg>"


def print_figure(c,k,left,top):
    from reportlab.lib.colors import HexColor
    c.saveState()
    for kind,x,y,*a in drawing(k):
        if kind=="rect":
            w,h,col = a
            c.setFillColor(HexColor(col))
            c.rect(left+x,top-y-h,w,h,fill=1,stroke=0)
        if kind=="line":
            u,v,col,w = a
            c.setStrokeColor(HexColor(col))
            c.setLineWidth(w)
            c.line(left+x,top-y,left+u,top-v)
        if kind=="text":
            text,col,pt = a
            c.setFillColor(HexColor(col))
            c.setFont("bold" if col==SEA else "ui",pt)
            c.drawCentredString(left+x,top-y,text)
    c.restoreState()
