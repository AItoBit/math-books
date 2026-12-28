"""Draw the family of stereographic rays used in Laboratory 20."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import pi,sin,cos
from reportlab.lib.units import mm
w,h=158*mm,232*mm
c=Canvas('cover.pdf',pagesize=(w,h),invariant=1)
def text(x,y,t,f='Helvetica',s=11,r='#E6F0ED'):
    c.setFillColor(HexColor(r));c.setFont(f,s);c.drawString(x,y,t)
def line(x,y,u,v,color,stroke=1):
    c.setStrokeColor(HexColor(color));c.setLineWidth(stroke);c.line(x,y,u,v)
c.setFillColor(HexColor('#102B3B'));c.rect(0,0,w,h,fill=1,stroke=0)
mint='#75DFC9';cream='#FCF4DF';gold='#F9B782'
text(36,h-42,'F15    /    FOUNDATIONS', 'Helvetica-Bold',10,mint)
text(w-146,h-42,'RESEARCH SERIES','Helvetica',10,mint)
line(36,h-55,w-36,h-55,'#609189',.6)
text(34,h-114,'History of','Times-Italic',44,cream)
text(34,h-167,'Modern','Times-Roman',55,cream)
text(34,h-219,'Mathematics','Times-Roman',55,cream)
text(37,h-251,'A historical sourcebook with Lean 4','Helvetica',15,mint)
x,y,R=235,233,123
line(36,y,w-36,y,'#508C90',.55);line(x,y-R-18,x,y+R+18,'#508C90',.55)
for j in range(-16,17):
    a=j*pi/18
    u,v=x+R*cos(a),y+R*sin(a)
    line(x-R,y,u,v,'#3E8886',.62)
    c.setFillColor(HexColor(mint));c.circle(u,v,1.45,fill=1,stroke=0)
c.setLineWidth(1);c.setStrokeColor(HexColor(mint));c.circle(x,y,R)
u,v=x+R*.6,y+R*.8
line(x-R,y,u,v,gold,1.7);line(u,y,u,v,gold,.6)
for a,b in [(u,v),(x-R,y)]:
    c.setFillColor(HexColor(gold));c.circle(a,b,3.6,fill=1,stroke=0)
text(u+8,v+5,'(3/5, 4/5)','Times-Italic',12,gold)
text(x-R-41,y-16,'(-1, 0)','Times-Italic',12,gold)
line(36,73,w-36,73,'#609189',.6)
text(36,49,'Cajori   /   Smith   /   Poincaré   /   Hilbert','Times-Roman',14,cream)
text(36,29,'33 ANNOTATED READINGS      +      33 PROOF LABORATORIES','Helvetica',9,mint)
c.save()
