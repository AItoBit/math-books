"""Diagrams for five investigations in the garden club."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

def artD():
    ink,leaf,sea,clay,gold='#173D42','#0C7161','#25799C','#AE4023','#FFC658'
    mint,paper,white,gray='#D1EADF','#F3F8F3','#FFFFFF','#C4D4D5'
    def tile(x,y,w,h,color,r=2):
        c.setFillColor(HexColor(color))
        c.roundRect(x,y,w,h,r,fill=1,stroke=0)
    def line(x,y,u,v,col=ink,w=1):
        c.setLineWidth(w)
        c.setStrokeColor(HexColor(col))
        c.line(x,y,u,v)
    def label(x,y,msg,size=11,col=ink,font='Helvetica-Bold'):
        c.setFont(font,size)
        c.setFillColor(HexColor(col))
        c.drawCentredString(x,y,str(msg))
    def dot(x,y,r,color):
        c.setFillColor(HexColor(color))
        c.circle(x,y,r,stroke=0,fill=1)
    def plant(x,y,col):
        line(x,y,x,y+7,col,1)
        for t in [-1,1]:
            c.saveState()
            c.translate(x,y+5)
            c.rotate(30*t)
            c.setFillColor(HexColor(col))
            c.ellipse(min(0,t*6),-1.6,max(0,t*6),1.6,stroke=0,fill=1)
            c.restoreState()
    for i in range(16,21):
        name='fig'+str(i)
        c=Canvas(name+'.pdf',pagesize=(300,158),invariant=True)
        tile(0,0,300,158,paper,7)
        if i==16:
            label(150,138,'One box stands for five plants',11)
            for y,n,r in [(90,4,'25%'),(38,8,'12.5%')]:
                for j in range(n+1):
                    x=13+j*25
                    tile(x,y,22,22,leaf if j<n else gold)
                    label(x+11,y+7,5,11,white if j<n else ink)
                label(264,y+6,'+'+r,11,clay)
                line(13,y-5,13+25*n-3,y-5,leaf)
                label(13+(25*n-3)/2,y-18,str(n*5)+' at first',9,leaf)
            label(150,6,'The gold box is the increase.',9,ink)
        if i==17:
            label(150,137,'One price, two rounding rules',12)
            tile(18,107,264,22,ink)
            label(150,114,'235 cents at 10% off',11,white)
            for j,(what,raw,rounding,result) in enumerate([
                    ('Round the saving','23.5 cents','Take off 24','Pay 211'),
                    ('Round the price','211.5 cents','Keep 212 as due','Pay 212')]):
                x=79+142*j
                tile(x-63,12,126,87,white,5)
                label(x,82,what,10,leaf)
                label(x,65,raw,11)
                label(x,47,rounding,10,ink,'Helvetica')
                tile(x-50,18,100,21,[mint,gold][j],4)
                label(x,24,result,12)
        if i==18:
            label(150,139,'Add 20%, then take 20% away',12)
            for x,h,col,t in [(20,10,leaf,'10 L'),(118,12,sea,'12 L'),(216,9.6,leaf,'9.6 L')]:
                tile(x,33,64,92,white,0)
                tile(x+1,34,62,h*7,col,0)
                line(x,125,x,33,ink,1.3)
                line(x,33,x+64,33,ink,1.3)
                line(x+64,33,x+64,125,ink,1.3)
                for k in range(1,13):
                    line(x+1,34+k*7,x+(9 if k%5==0 else 5),34+k*7,ink,.7)
                label(x+32,15,t,12)
            for x in range(12,287,8):
                line(x,104,x+5,104,clay,1.6)
            label(101,85,'+2',10,leaf)
            label(101,72,'L',9)
            label(199,85,'-2.4',10,clay)
            label(199,72,'L',9)
        if i==19:
            for r in range(10):
                for j in range(10):
                    x=16+j*13
                    y=134-13*r-(4 if r else 0)
                    if r==0:col=leaf if j<8 else mint
                    else:col=sea if j<5 else '#D6E4EC'
                    tile(x,y,11,11,col,1)
                    if col in (leaf,sea):dot(x+5.5,y+5.5,2,white)
            label(221,132,'Tray A',11,leaf)
            label(221,116,'8 of 10 sprouted',10)
            label(221,91,'Tray B',11,sea)
            label(221,75,'45 of 90 sprouted',10)
            tile(157,15,128,45,ink,4)
            label(221,42,'Both trays',10,white)
            label(221,25,'53 of 100',13,gold)
        if i==20:
            label(150,138,'Ten seeds in each row',12)
            for j,(x,n,k,title,col) in enumerate([(14,5,9,'Sun',leaf),(158,3,7,'Shade',sea)]):
                tile(x,15,128,111,white,5)
                label(x+64,111,title,11,col)
                for r in range(n):
                    for z in range(10):
                        a,b=x+10+12*z,92-15*r
                        if z<k:plant(a,b,col)
                        else:dot(a,b+4,2.8,'#BB8967')
                label(x+64,20,['45 sprouts','21 sprouts'][j],10,col)
        c.showPage()
        c.save()
        with pymupdf.open(name+'.pdf') as doc:
            doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3)).save(name+'.png')
if __name__=='__main__':
    artD()
