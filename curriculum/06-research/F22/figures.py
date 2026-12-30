from html import escape as esc
subtitle="From existence to computable bounds"
ink, sea, terra, gold, cream = '#142544', '#006961', '#943C24', '#E6AD5B', '#F9F6ED'
mat = ['#F3F6F7', '#DFEAE8', '#95B6B2']
def figure(n):
    w,h = (504,768) if n==0 else (570,196)
    rows=[]
    add=rows.append
    def rect(x,y,a,b,c):
        add(f'<rect x="{x}" y="{y}" width="{a}" height="{b}" fill="{c}"/>')
    def line(x,y,X,Y,c=ink,t=1.6):
        add(f'<line x1="{x}" y1="{y}" x2="{X}" y2="{Y}" stroke="{c}" stroke-width="{t}"/>')
    def circle(x,y,r,c=ink,bg='white',t=2):
        add(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{bg}" stroke="{c}" stroke-width="{t}"/>')
    def txt(x,y,s,c=ink,k=16,align='middle',fam='sans-serif'):
        add(f'<text x="{x}" y="{y}" text-anchor="{align}" font-size="{k}" font-family="{fam}" fill="{c}">{esc(str(s))}</text>')
    def arrow(x,y,X,c=sea):
        d=1 if X>x else -1
        line(x,y,X,y,c,2.5)
        for i in [-1,1]:line(X-9*d,y+6*i,X,y,c,2.5)
    def bar(x,X,y,s,c=sea):
        line(x,y,X,y,c,3)
        for i in [x,X]:line(i,y-8,i,y+8,c,2)
        txt((x+X)/2,y-14,s,c,18)
    if n==0:
        rect(0,0,w,h,ink)
        txt(36,53,'AItoBit    /    RESEARCH MATHEMATICS',cream,12,'start')
        txt(462,53,'F22',gold,18,'end')
        line(36,75,466,75,'#668394',1)
        txt(30,181,'Proof',cream,81,'start','serif')
        txt(30,265,'Mining',cream,81,'start','serif')
        txt(36,321,subtitle,gold,22,'start')
        for j in range(9):
            for i in range(17):
                x,y=43+i*26,392+34*j
                a=i in [0,1,3,7,15] and (i,j) in [(0,0),(1,1),(3,3),(7,7),(15,7)]
                if j==min(7,i) and i<16:
                    line(x,y,x+26,y,'#86C6BE',2)
                    if i<7:line(x+26,y,x+26,y+34,'#86C6BE',2)
                circle(x,y,6 if a else 1.8,ink,gold if a else '#608595',0)
        for i,j in [(0,1),(1,3),(3,7),(7,15)]:
            bar(43+26*i,43+26*j,672,'',gold)
        txt(35,732,'LEAN 4     /     WORKING EDITION 2',cream,13,'start')
        txt(465,732,'2026',gold,14,'end')
    elif n==1:
        for y,s in [(52,'Constant'),(121,'Delayed')]:
            txt(7,y+6,s,ink,18,'start')
            for i in range(10):
                X=134+45*i
                Y=y+(32 if i>6 and y>100 else 0)
                if i:line(X-45,old,X,Y,sea if i<=6 else terra,2)
                old=Y
                circle(X,Y,6,sea if i<=6 else terra,sea if i<=6 else 'white')
                if y==121:txt(X,187,i)
        line(426,9,426,163,ink,1.2)
        txt(411,18,'Day 6',ink,15,'end')
    elif n in (2,6):
        dates=[0,1,3,7,15]
        data=[max(5-i,0) if n==2 else sum(i<=j for j in dates[:4]) for i in range(16)]
        for a,b in zip(dates,dates[1:]):bar(37+33*a,37+33*b,44,str(b-a),sea if a<7 else terra)
        for i,val in enumerate(data):
            x=37+33*i
            y=155-val*17
            if i:line(x-33,last,x,y,sea,2)
            last=y
            circle(x,y,6 if i in dates else 3,ink,terra if i in dates else 'white',1)
            if i in dates:
                txt(x,188,i)
                txt(x,y-12,val,terra,16)
    elif n==3:
        for i in range(12):
            x=21+i*44
            rect(x,69,43,44,mat[(i//4)%3])
            txt(x+21,98,i,ink,19)
        for i in [0,1,2]:txt(108+176*i,150,'Bin '+str(i),sea,19)
        arrow(394,48,350,terra)
        txt(370,28,'Drop of one',terra,18)
    elif n==4:
        for i,t in enumerate(['First','Middle','Last']):
            x=54+230*i
            txt(x,28,t,ink,18)
            for y,s in [(73,'w'),(148,'q')]:
                circle(x,y,21,sea if y<100 else terra)
                txt(x,y+6,s+str(i),ink,18)
            if i<2:
                arrow(x+28,73,x+203)
                arrow(x+203,148,x+28,terra)
                txt(x+115,61,'Witness',sea)
                txt(x+115,137,'Challenge',terra)
        line(285,94,204,147,ink,1.5)
    elif n==5:
        for x,s in [(60,'0'),(190,'1'),(320,'2'),(520,'101')]:
            line(x,29,x,149,mat[2],1)
            txt(x,180,s,ink,20)
        for x,X,y,s,c in [(60,190,51,1,sea),(190,520,51,100,sea),(60,320,124,2,terra)]:
            arrow(x,y,X,c)
            txt((x+X)/2,y-14,s,c,19)
            circle(x,y,5,c,c)
        circle(320,124,11,terra)
        txt(388,130,'then 0',terra,17)
        for i in [423,431]:line(i,163,i-6,180,ink,2)
    elif n==7:
        bar(43,192,50,'Failure 1')
        bar(348,512,50,'Failure 2')
        for j,(x,y,s) in enumerate([(43,79,4),(192,104,3),(348,129,2),(512,154,1)]):
            if j:line(a,b,x,y,terra if j==2 else sea,3)
            a,b=x,y
            circle(x,y,6,ink,ink)
            txt(x,y+28,s,ink,18)
        txt(270,94,'Gap',terra,18)
    elif n==8:
        bar(66,514,53,'Supplier    /    7 units')
        bar(258,514,126,'After warm-up    /    4',terra)
        for x,s in [(66,2),(258,5),(514,9)]:
            line(x,65,x,94 if x==258 else 143,mat[2])
            txt(x,177,s,ink,19)
    elif n==9:
        bar(45,529,49,'First guarantee')
        bar(45,345,111,'Second start can lie here',terra)
        line(171,120,171,153,ink)
        arrow(171,147,356,sea)
        for x,t in [(45,'n'),(171,'m'),(345,'b'),(529,'end')]:
            txt(x,180,t,ink,19)
        txt(459,153,'duration at m',sea)
    elif n==10:
        for j in range(4):
            x=40+132*j
            txt(x+40,32,'Level '+str(j),sea,18)
            for i in range(2):
                y=79+i*72
                circle(x+40,y,21,sea if j<3 else terra)
                txt(x+40,y+7,str(1+3*i+j),ink,20)
                if j<3:arrow(x+65,y,x+146)
    elif n==11:
        for y,arr,label in [(48,[3,0,3,2,1],'Original'),(150,[1,0,1,2],'Folded')]:
            txt(8,y+7,label,ink,19,'start')
            for i,v in enumerate(arr):
                x=150+88*i
                circle(x,y,27,ink,gold if i in [0,2] else mat[0])
                txt(x,y+7,v,ink,20)
                if y>100:line(x,77,x,120,sea,2)
        txt(502,149,'Removed',terra,17)
    elif n==12:
        line(24,135,540,135,ink)
        bar(60,231,98,'Test window')
        for i,x in enumerate([60,311,503]):
            circle(x,135,8,ink,gold if i!=1 else 'white')
            txt(x,172,['Earlier','Middle','Later'][i],ink,18)
        for x in [60,125,218]:
            line(x,122,423,41,sea if x==60 else mat[2],1.5)
        line(503,125,423,41,terra,2)
        circle(423,41,6,terra,terra)
        txt(419,24,'Center',terra,17)
    elif n==13:
        for y,t,x in [(59,'5 digits',160),(133,'3 digits',324)]:
            txt(10,y+5,t,ink,19,'start')
            bar(x,525,y,'',sea)
            txt(x,y+27,'Entry',ink,17)
        line(450,41,450,152,terra,2)
        txt(450,26,'Common date',terra,17)
    elif n==14:
        for j,t in enumerate(['Orbit','Candidate']):
            y=36+93*j
            txt(9,y+7,t,ink,18,'start')
            for i in range(5):
                x=130+99*i
                if not j:line(x,y+8,x,y+85,mat[2],2)
                circle(x,y,6,sea if not j else terra,sea if not j else terra)
                if i<4:arrow(x+11,y,x+88,sea if not j else terra)
        line(130,146,526,146,terra,2)
        txt(330,178,'Total drift of the candidate',terra,18)
    elif n==15:
        for j in range(4):
            y=28+47*j
            txt(14,y+5,'k + '+str(3-j) if j<3 else 'k',ink,17,'start')
            for i in range(8>>j):
                x=83+58*i*2**j
                X=x+58*2**j
                line(x+3,y,X-3,y,terra if j==3 else sea,3)
                circle(x,y,4,ink,ink)
                circle(X,y,4,ink,ink)
                if j<3:line((x+X)/2,y+6,x+(0 if i%2 else 58*2**j),y+41,mat[2],1.5)
    elif n==16:
        rect(285,40,80,147,mat[1])
        for j in range(3):
            txt(198+127*j,27,'Date '+str(j),ink,17)
        for i in range(4):
            y=60+35*i
            txt(25,y+5,'Row '+str(i),ink,17,'start')
            for j in range(3):
                marked=max(i-1,0)==j
                circle(198+127*j,y,10,terra if marked else mat[2],terra if marked else 'white')
    elif n==17:
        for a,b,x,y,s in [(220,32,100,105,'false'),(260,32,379,98,'true'),(373,100,298,167,'false'),(391,100,486,167,'true')]:
            line(a,b,x,y,sea,2.5)
            txt((a+x)/2+(-20 if x<a else 21),(b+y)/2-5,s,ink,16)
        for x,y,s,c in [(240,30,'Read 2',mat[1]),(100,105,'7',gold),(380,96,'Read 9',mat[1]),(298,168,'1',gold),(486,168,'4',gold)]:
            rect(x-43,y-18,86,36,c)
            txt(x,y+6,s,ink,18)
    elif n==18:
        for i,e in [(0,10),(1,2),(2,3)]:
            y=34+53*i
            x=40+49*i
            X=40+49*e
            line(x,y,X,y,sea if i==1 else ink,3)
            circle(x,y,6,ink,ink)
            circle(X,y,7,terra,gold if i==1 else 'white')
            txt(x,y-12,'Start '+str(i),ink,15)
            txt(X,y+25,'End '+str(e),terra,16)
        txt(397,104,'Smallest endpoint',sea,18)
        arrow(281,98,163,sea)
    else:
        raise ValueError(n)
    return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">'+''.join(rows)+'</svg>').encode()
