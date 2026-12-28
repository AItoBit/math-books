"""Chapter illustrations, shared by the print and electronic editions."""

CAP = {
    1: "A scan and a closed gate challenge the promise. Does an opening without a scan settle it? Match each observation to a row in §1.1.",
    2: "At position n = 2q + r, the remainder r chooses a stream and q its original position. Which reading appears at 5? Check in §2.R.",
    3: "The shaded cells are possible first failures. A ring marks a probe, and no probe has been made yet. Where would you start? See §3.R.",
    4: "Take a positive divisor. On the upper clock, twelve steps make two complete circuits of five and leave a remainder of two. Which marked times coincide?",
    5: "Count the four cells on top, then three down the side. Why is the corner counted once?",
    6: "Follow the branches in generation order. Which part of the path identifies the first choice?",
    7: "The 36 equally weighted outcomes are ordered pairs, each with weight 1/36. Count the marked cells in two ways.",
    8: "The empty strip has one empty tiling. The one-cell strip has one square. Sort the five length-four strips by their first tile.",
    9: "A pair of linked vertices and an isolated point. Which have an incident arrow? The resource comparison in §9.6 uses a different relation.",
    10: "Which directed path costs seven? Which three inequalities for d exclude a cheaper path? Compare the two certificates in §10.6.",
    11: "Two binary decisions give four answers. Read N as 0 and Y as 1. Which two-bit paths disappear if one branch stops at depth one?",
    12: "Each input is a Bool. XOR computes a bit. The assertion that this bit equals the low output is a proposition, tested here in order 00, 01, 10, 11.",
    13: "An opening parenthesis is false (0), a closing one true (1). A rule gives evidence for a word. Can its length alone tell us which rule to use?",
    14: "Preview of Appendix C. Read 101 from the high end, starting at 3. Compare the final register with the run starting at zero.",
    15: "Each row locates an earlier tool and its new use. In the PDF, select the first column for the extension or the last for a prerequisite.",
}

# Name of the relevant result is resolved against the manuscript, not a fixed page.
PREREQUISITES = [
    ("E.1", "A prime beyond a bound", "4.3"),
    ("E.2", "Weighted Pascal sums", "6.4"),
    ("E.3", "The shifted Fibonacci count", "8.1"),
    ("E.4", "Compression and collision", "6.2"),
    ("E.5", "The order of the bits", "5.4"),
    ("E.6", "A short mistaken word", "13.R"),
]


def paint(p, n):
    from figures import TEAL, INK, RUST, LIGHT

    def row(y, words, col=TEAL, w=45):
        for j, word in enumerate(words):
            x = 236 + (j - (len(words)-1)/2)*w
            p.rect(x-w/2+2, y-15, w-4, 30, col)
            p.label((x, y-5), str(word), '#FFFFFF', 14)

    def arrow(a, b, color=INK, gap=17):
        from math import hypot
        dx, dy = b[0]-a[0], b[1]-a[1]
        d = hypot(dx, dy)
        dx, dy = dx/d, dy/d
        x, y = b[0]-gap*dx, b[1]-gap*dy
        p.line(a,(x,y),color,2)
        for side in (-1,1):
            p.line((x,y),(x-9*dx+side*4*dy,y-9*dy-side*4*dx),color,2)

    if n==1:
        p.label((236,176),"OBSERVATION LOG",INK,14)
        for y, cells, color in [(133,["Visit","Ticket","Gate"],INK),
                                 (94,["First","Scanned","Closed"],RUST),
                                 (55,["Second","No scan","Open"],TEAL)]:
            row(y,cells,color,130)
    elif n==12:
        for i, word in enumerate(("x","y","low","carry")):
            p.label((236+(i-1.5)*104,178),word)
        for a in range(4):
            x,y=divmod(a,2)
            row(148-36*a, [x,y,x ^ y,x*y], RUST if a==3 else TEAL,104)
    elif n in (2,14):
        values = 'a0 b0 a1 b1 a2 b2'.split() if n==2 else ['3','7','14','29']
        for i,v in enumerate(values):
            x=236+(i-(len(values)-1)/2)*(64 if n==2 else 110)
            p.dot((x,100),TEAL if i%2==0 else RUST,21)
            p.label((x,95),v,'#FFFFFF',15)
            if n==2:
                p.label((x,141),str(i))
            elif i:
                p.line((x-87,100),(x-23,100))
                p.label((x-55,117),'×2 + '+ '101'[i-1])
        p.label((236,38),'n = 2q + r      /      r = 0 or 1' if n==2 else 'Preview C    /    initial register to final register',INK,14)
    elif n==3:
        p.label((236,164),'The first failure lies between 8 and 15',INK,16)
        row(112,range(8,16),TEAL,53)
        p.rect(78,48,14,14,TEAL)
        p.label((151,50),'Candidate',INK,13)
        p.dot((267,55),RUST,7,False)
        p.label((339,50),'Probe made',INK,13)
    elif n==4:
        for y,period,start in [(139,5,2),(68,7,3)]:
            p.line((29,y),(443,y),LIGHT)
            for x in range(start,35,period):
                p.dot((32+12*x,y),TEAL if period==5 else RUST,5)
                p.label((32+12*x,y+15),str(x))
        p.label((236,22),'Time from 0 to 34    /    periods 5 and 7')
    elif n in (5,7):
        m=4 if n==5 else 6
        step=162/m
        for x in range(m):
            for y in range(m):
                p.rect(155+step*x,24+step*y,step-2,step-2,
                       RUST if x==y==m-1 else TEAL if max(x,y)==m-1 else LIGHT)
                if n==5 and max(x,y)==3:
                    p.label((174+step*x,39+step*y),str(x+1 if y==3 else 7-y),'#FFFFFF',15)
        if n==7:
            for i in range(6):
                p.label((167+step*i,8),str(i+1),INK,12)
                p.label((142,31+step*i),str(i+1),INK,12)
                p.label((167+step*i,31+5*step),'×','#FFFFFF',14)
                if i<5:
                    p.label((167+step*5,31+step*i),'×','#FFFFFF',14)
            p.label((79,118),'Die 1',INK,12)
            p.label((383,118),'Die 2',INK,12)
        p.label((79,90),'3² + 7' if n==5 else 'Rows',INK,16)
        p.label((383,90),'4²' if n==5 else 'Columns',TEAL,16)
    elif n in (6,11):
        for k in (0,1,2):
            for j in range(2**k):
                x,y=236+(j-(2**k-1)/2)*400/(2**k),180-66*k
                if k<2:
                    for side in (-1,1):
                        p.line((x,y),(x+side*100/(2**k),y-66),TEAL if side<0 else RUST,1.8)
                p.dot((x,y),INK,18)
                s=format(j,f'0{k}b') if k else 'root'
                if n==11:s=s.replace('0','N').replace('1','Y')
                p.label((x,y-4),s,'#FFFFFF',13 if k else 11)
                if k==2:
                    p.label((x,10),f'Output {j+1}' if n==6 else format(j,'02b'),TEAL,12)
            if n==11:
                p.label((42,176-66*k),f'Depth {k}',INK,11)
    elif n==8:
        p.label((93,182),'Length 0    /    empty',INK,12)
        p.label((311,182),'Length 1',INK,12)
        p.rect(353,178,26,17,TEAL)
        for i, pieces in enumerate(['1111','112','121','211','22']):
            x=84
            for v in pieces:
                p.rect(x,141-i*31,76*int(v)-3,23,TEAL if v=='1' else RUST)
                x+=76*int(v)
    elif n==9:
        arrow((77,109),(231,109),TEAL,20)
        arrow((231,109),(77,109),TEAL,20)
        for j,x in enumerate((77,231,385)):
            p.dot((x,109),INK if j<2 else RUST,19)
            p.label((x,104),'abc'[j],'#FFFFFF',15)
        p.label((236,47),'Which vertices are active?',INK,16)
    elif n==10:
        a,b,c=(77,66),(236,157),(395,66)
        for u,v,t,col in [(a,b,3,TEAL),(b,c,4,TEAL),(a,c,9,RUST)]:
            arrow(u,v,col)
            p.label(((u[0]+v[0])/2,(u[1]+v[1])/2+12),str(t),col,16)
        for j,pt in enumerate((a,b,c)):
            p.dot(pt,INK,16)
            p.label((pt[0],pt[1]-5),str(j),'#FFFFFF',14)
            p.label((pt[0],pt[1]+29 if j==1 else pt[1]-39),'d = '+str([0,3,7][j]))
        p.label((236,21),'d = lower bound from 0',INK,12)
    elif n==13:
        for y,text,code in [(160,'Opening  (','false   /   0'),(115,'Closing  )','true    /   1')]:
            p.label((140,y),text,INK,17)
            p.label((322,y),code,TEAL,17)
        p.label((236,51),'(())    and    ()()    /    same length, different trees',RUST,16)
    elif n==15:
        for i,(label,topic,lesson) in enumerate(PREREQUISITES):
            y=178-30*i
            p.label((56,y),label,TEAL,14)
            p.label((235,y),topic,INK,13)
            p.label((412,y),'§'+lesson,RUST,13)
