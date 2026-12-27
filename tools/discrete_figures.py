"""Small worked diagrams for the first-semester discrete course."""

CAP = {
    1: "A false premise never breaks the promise. In the highlighted row the premise holds and the conclusion fails.",
    2: "Interleaving keeps the relative order of both inputs. Even positions recover the first stream and odd positions recover the second.",
    3: "A test succeeds below 13. Probing 11, 13 and 12 in that order leaves 13 as the only possible first failure.",
    4: "In one period, the clock with residue 2 modulo 5 and the clock with residue 3 modulo 7 agree once, at 17.",
    5: "Adding an L-shaped border of seven cells changes a three-by-three square into a four-by-four square. Count the corner once.",
    6: "Choose the first bit and then the second. Every path produces a different mask and every two-bit mask has a path.",
    7: "Two independent fair dice give 36 ordered pairs. Row six and column six meet at one outcome. Both 36 − 25 and 6 + 6 − 1 give eleven hits.",
    8: "A strip of length four has five tilings by units and dominoes. Three begin with a unit and two begin with a domino.",
    9: "The requests (6,4) and (2,9) are incomparable. Their least common upper bound takes the larger entry in each coordinate.",
    10: "A direct road costs nine. The two legs through station 1 cost seven together. Labels d give lower bounds measured from station 0.",
    11: "Two binary decisions allow four leaves. Each extra level doubles the number of available answer strings.",
    12: "A half adder records the sum modulo two in the low output. Only the last row sends a carry to the next position.",
    13: "Two distinct zero prefixes followed by the same two ones need different decisions. They cannot reach the same state before the suffix.",
    14: "Read 101 from the left with initial value 3. Each step doubles the register and adds the incoming bit.",
    15: "The strip counts start at Fibonacci index one. The equal initial values and the common recursion explain every subsequent match.",
}


def paint(p, n):
    from figures import TEAL, INK, RUST, LIGHT
    def row(y, words, col=TEAL, w=45):
        for j, word in enumerate(words):
            x = 236 + (j - (len(words)-1)/2)*w
            p.rect(x-w/2+2, y-15, w-4, 30, col)
            p.label((x, y-5), str(word), '#FFFFFF', 14)

    if n in (1, 12):
        labels = ('P', 'Q', 'P implies Q') if n == 1 else ('x', 'y', 'low', 'carry')
        for i in range(len(labels)):
            p.label((236+(i-(len(labels)-1)/2)*104, 178), labels[i])
        for a in range(4):
            x, y = divmod(a, 2)
            v = [x, y, int(x <= y)] if n == 1 else [x, y, x ^ y, x*y]
            row(148-36*a, v, RUST if a == (2 if n==1 else 3) else TEAL, 104)
    elif n in (2, 14):
        values = 'a0 b0 a1 b1 a2 b2'.split() if n==2 else ['3','7','14','29']
        for i, v in enumerate(values):
            x = 236 + (i-(len(values)-1)/2)*(64 if n==2 else 110)
            col = TEAL if i%2==0 else RUST
            p.dot((x,100), col, 21)
            p.label((x,95),v,'#FFFFFF',15)
            if n==2:
                p.label((x,141),str(i))
            elif i:
                p.line((x-87,100),(x-23,100))
                p.label((x-55,117),'×2 + '+ '101'[i-1])
        p.label((236,38),'Even and odd positions' if n==2 else 'Initial register → final register',INK,14)
    elif n==3:
        for i,(lo,hi,mid) in enumerate([(8,15,11),(12,15,13),(12,13,12),(13,13,None)]):
            for j in range(8,16):
                x,y=54+52*(j-8),153-39*i
                p.rect(x-22,y,44,31,RUST if j==mid else TEAL if lo<=j<=hi else LIGHT)
                p.label((x,y+10),str(j),'#FFFFFF' if lo<=j<=hi else INK)
    elif n==4:
        for y,period,start in [(139,5,2),(68,7,3)]:
            p.line((29,y),(443,y),LIGHT)
            for x in range(start,35,period):
                p.dot((32+12*x,y),RUST if x==17 else TEAL,5)
                p.label((32+12*x,y+15),str(x))
        p.line((236,98),(236,131),RUST,2)
    elif n in (5,7):
        m = 4 if n==5 else 6
        step = 162/m
        for x in range(m):
            for y in range(m):
                p.rect(155+step*x,24+step*y,step-2,step-2,
                       RUST if x==y==m-1 else TEAL if max(x,y)==m-1 else LIGHT)
        if n==7:
            for i in range(6):
                p.label((167+step*i,8),str(i+1),INK,12)
                p.label((142,31+step*i),str(i+1),INK,12)
                p.label((167+step*i,31+5*step),'×','#FFFFFF',14)
                if i<5:
                    p.label((167+step*5,31+step*i),'×','#FFFFFF',14)
            p.label((86,127),'Die 1',INK,12)
            p.label((384,75),'Die 2 →',INK,12)
        p.label((86,100),'3² + 7' if n==5 else '25 misses',INK,16)
        p.label((384,100),'4²' if n==5 else '11 hits',TEAL,16)
    elif n in (6,11):
        for k in (0,1,2):
            for j in range(2**k):
                x,y=236+(j-(2**k-1)/2)*400/(2**k),175-70*k
                if k<2:
                    for side in (-1,1):
                        p.line((x,y),(x+side*100/(2**k),y-70),TEAL if side<0 else RUST,1.8)
                p.dot((x,y),INK,18)
                s=format(j,f'0{k}b') if k else 'root'
                if n==11:s=s.replace('0','N').replace('1','Y')
                p.label((x,y-4),s,'#FFFFFF',13 if k else 11)
    elif n==8:
        for i, pieces in enumerate(['1111','112','121','211','22']):
            x=84
            for v in pieces:
                p.rect(x,162-i*35,76*int(v)-3,26,TEAL if v=='1' else RUST)
                x+=76*int(v)
    elif n==9:
        p.line((90,24),(394,24))
        p.line((90,24),(90,188))
        for x,y in [(2,9),(6,4),(6,9)]:
            a,b=(90+42*x,24+16*y)
            p.line((90,b),(a,b),LIGHT)
            p.line((a,24),(a,b),LIGHT)
            p.dot((a,b),RUST if (x,y)==(6,9) else TEAL)
            p.label((a+24,b+10),f'({x},{y})')
    elif n==10:
        a,b,c=(77,57),(236,163),(395,57)
        for u,v,t,col in [(a,b,3,TEAL),(b,c,4,TEAL),(a,c,9,RUST)]:
            p.line(u,v,col,2)
            p.label(((u[0]+v[0])/2,(u[1]+v[1])/2+10),str(t),col,16)
        for j,pt in enumerate([a,b,c]):
            p.dot(pt,INK,16)
            p.label((pt[0],pt[1]-5),str(j),'#FFFFFF',14)
            p.label((pt[0],pt[1]-35),'d = '+str([0,3,7][j]))
    elif n==13:
        for i,word in enumerate(('0011','00011')):
            for j,x in enumerate(word):
                p.dot((68+49*j,140-75*i),TEAL if x=='0' else RUST,18)
                p.label((68+49*j,135-75*i),x,'#FFFFFF',14)
            p.label((376,135-75*i),['Accept','Reject'][i],INK,17)
    else:
        p.label((236,165),'Strip length n',INK,14)
        row(133,range(8),INK)
        row(75,[1,1,2,3,5,8,13,21])
        p.label((236,30),'Tilings · F(n + 1)',TEAL,14)
