"""Mathematical illustrations for the three reading editions."""
import math
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

C = '#553356'
G = '#05675e'
A = '#9b492d'
captions = {
  1: ('A monotone observation path', 'Two shaded time intervals record visits. Once time 8 is past, the sample remains outside.'),
  3: ('Height and the square cutoff', 'The count includes both endpoints at height 1. New denominator rows arrive at squares, with a jump of two at height 16.'),
  9: ('Four intersections, two survivors', 'Only the interval from 1 to 5 in B meets A. Dots mark included endpoints.'),
  13: ('The fold over zero', 'For the equation y² = x the vertical fibers at x equal to −1, 0 and 1 have zero, one and two points.'),
  15: ('Opening a Farey gap', 'The mediant is the first new parameter between 1/3 and 1/2. Its position is not the midpoint of the gap.'),
  17: ('The unit lift', 'Three successive parameters give an integral determinant of one. The right panel magnifies the difference between the chord and the parabola.'),
  19: ('The cost of using more monomials', 'The covering exponent decreases with degree, while the required number of columns grows quadratically. The markers show degree 78.'),
  22: ('Two reduced quadratic parameters', 'The shaded portion belongs to the standard modular domain. The points of discriminant −23 have different real parts and heights in the half-plane.'),
}
captions.update({
  6: ('One height and several degrees', 'At height 64 the cutoff remains two for degrees four, five and six. Each step up the vertical scale doubles the denominator.'),
  12: ('Eliminating the vertical coordinate', 'On the left the integer one works at three quarters, while no integer works at one. On the right the highlighted root satisfies both conditions. Its projection omits both endpoints.'),
  14: ('A common cell decomposition', 'The two vertical cuts isolate the crossings at zero and one. The shaded region between the graphs has three open bands.'),
  23: ('Pointwise versus uniform growth', 'Every fixed parameter eventually gives a constant count. Allowing the parameter to follow the height produces the rising diagonal.'),
})
def render(dest):
    plt.rcParams.update({'font.family':'DejaVu Sans', 'font.size':9.0, 'axes.spines.top':False,
      'axes.spines.right':False,'axes.edgecolor':'#82969b','axes.linewidth':.65,'xtick.color':'#223849',
      'ytick.color':'#223849','text.color':'#192d3d','pdf.fonttype':42})
    def finish(fig,n):
        for ext in ('pdf','png'):
            fig.savefig(dest/f'fig{n}.{ext}',dpi=170,bbox_inches='tight',pad_inches=.09,
                        metadata={'CreationDate':None} if ext=='pdf' else None)
        plt.close(fig)
    def axes(h=2):
        return plt.subplots(figsize=(6.15,h))
    fig,ax=axes(1.35)
    t=np.arange(13)
    y=((t>=2)&(t<=4))|((t>=7)&(t<=8))
    for l,r in [(2,4),(7,8)]:
        ax.axvspan(l,r,color='#e6eeed')
    ax.vlines(t,0,y,color=G,linewidth=1)
    ax.scatter(t,y,color=G,s=27,zorder=5)
    ax.set(xticks=t,yticks=[0,1],yticklabels=['absent','present'],ylim=(-.16,1.19),xlabel='Observation time')
    finish(fig,1)
    fig,ax=axes()
    xs=np.arange(38)
    ys=[sum(math.gcd(p,q)==1 for q in range(1,math.isqrt(int(x))+1) for p in range(q+1)) for x in xs]
    ax.step(xs,ys,where='post',color=G,lw=1.8)
    x=[1,4,9,16,25,36]
    ax.scatter(x,[ys[i] for i in x],color=C,zorder=4)
    ax.set(xlabel='Height bound T',ylabel='Points on the arc',xticks=x,yticks=[0,2,3,5,7,11,13])
    finish(fig,3)
    fig,ax=axes(1.28)
    for y,intervals,color in [(2,[(0,2),(4,6)],C),(1,[(1,5),(7,8)],A),(0,[(1,2),(4,5)],G)]:
        for a,b in intervals:
            ax.plot([a,b],[y,y],'-o',lw=2.3,c=color,ms=5)
    ax.set(yticks=[2,1,0],yticklabels=['A','B','A ∩ B'],ylim=(-.45,2.45),xticks=range(9))
    ax.grid(axis='x',alpha=.2)
    finish(fig,9)
    fig,ax=axes(2.12)
    y=np.linspace(-1.6,1.6,401)
    ax.plot(y*y,y,color=G,lw=2)
    for i in [-1,0,1]:
        ax.axvline(i,c=C,ls='--',lw=.8)
    ax.axhline(0,c='#9aa9af',lw=.7)
    ax.scatter([0,1,1],[0,-1,1],color=C,zorder=4)
    ax.set(xlim=(-1.4,2.6),xticks=[-1,0,1,2],yticks=[-1,0,1],xlabel='Base coordinate x',ylabel='y')
    finish(fig,13)
    fig,ax=axes(1.36)
    for i,q in enumerate((3,4,5)):
        ax.hlines(i,1/3,1/2,color='#85999e',lw=.9)
        ax.scatter([1/3,.5],[i,i],color=C,zorder=3)
    ax.scatter([.4],[2],marker='D',color=G,zorder=3,s=47)
    ax.set(yticks=[0,1,2],yticklabels=['q ≤ 3','q ≤ 4','q ≤ 5'],xticks=[1/3,.4,.5],xticklabels=['1/3','2/5','1/2'],ylim=(-.3,2.4),xlim=(.315,.52))
    finish(fig,15)
    fig,(ax,ay)=plt.subplots(1,2,figsize=(6.15,2.05),gridspec_kw={'wspace':.37})
    u=np.linspace(1/3,1/2,201)
    v=(5/6)*u-1/6
    a=np.array([1/3,2/5,1/2])
    ax.plot(u,u*u,c=G);ax.plot(u,v,c=C,ls='--')
    ax.scatter(a,a*a,color=G,s=22,zorder=4);ax.set_ylabel('Ordinate')
    ay.plot(u,v-u*u,c=C);ay.scatter([.4],[1/150],c=A,s=24,zorder=4)
    ay.set_title('Chord minus curve',fontsize=9)
    for p in (ax,ay):
        p.set(xticks=a,xticklabels=['1/3','2/5','1/2'])
    finish(fig,17)
    fig,(ax,ay)=plt.subplots(1,2,figsize=(6.1,1.9),gridspec_kw={'wspace':.38})
    x=np.arange(1,85)
    for a,y,l in [(ax,8/(x+3),'Covering exponent'),(ay,(x+1)*(x+2)/2,'Matrix columns')]:
        a.plot(x,y,color=G);a.scatter([78],[y[77]],c=A,s=25,zorder=4)
        a.set(xlabel='Degree',xticks=[1,20,40,60,78]);a.set_title(l,fontsize=9)
    finish(fig,19)
    fig,ax=axes(2.5)
    x=np.linspace(-.5,.5,151)
    ax.fill_between(x,np.sqrt(1-x*x),2.7,color='#e0ece9')
    ax.plot(x,np.sqrt(1-x*x),c=G)
    ax.vlines([-.5,.5],math.sqrt(.75),2.7,linestyle='--',color=G,lw=.9)
    for a in [1,2]:
        xx,yy=-1/(2*a),math.sqrt(23)/(2*a)
        ax.scatter([xx],[yy],c=C,s=34,zorder=3)
        ax.annotate(f'a = {a}',(xx,yy),xytext=(8,2),textcoords='offset points')
    ax.set(xlim=(-.83,.83),ylim=(.68,2.68),xticks=[-.5,-.25,0,.5],xlabel='Real part',ylabel='Imaginary part')
    finish(fig,22)
    fig,ax=axes(2.82)
    x=np.linspace(0,1,400)
    ax.plot(x,x*x,color='#f5d19e',lw=1.1)
    for q in range(12,0,-1):
        a=np.array([p/q for p in range(q+1) if math.gcd(p,q)==1])
        ax.vlines(a,0,a*a,colors='#98c4bc',alpha=.48,lw=.55)
        ax.scatter(a,a*a,s=78/q + 6,facecolors='#fff7eb',edgecolors='#ffe4aa',lw=.45)
    ax.set_axis_off();fig.patch.set_facecolor('#203847')
    fig.savefig(dest/'arc.pdf',bbox_inches='tight',pad_inches=0,transparent=True,metadata={'CreationDate':None})
    plt.close(fig)

    fig,ax=axes(1.95)
    degree=np.arange(1,10)
    limits=np.array([max(k for k in range(1,65) if k**int(d)<=64) for d in degree])
    ax.bar(degree,limits,color=[A,G,G,G,G,G,C,C,C],width=.58)
    for j,q in zip(degree,limits):
        ax.text(j,q*1.12,str(q),fontsize=9,ha='center')
    ax.set_yscale('log',base=2)
    ax.set(xticks=degree,xlabel='Degree',ylim=(.65,120),yticks=[1,2,4,8,16,32,64],
           yticklabels=['1','2','4','8','16','32','64'],ylabel='Last denominator')
    finish(fig,6)
    fig,(ax,ay)=plt.subplots(1,2,figsize=(6.15,2.35),gridspec_kw={'wspace':.33})
    x=np.linspace(0,2,250)
    ax.fill_between(x,x**2,2*x,color='#d2e9e6')
    ax.plot(x,x**2,color=G);ax.plot(x,2*x,color=C)
    for X in (.75,1.):
        ax.vlines(X,0,2*X,color=A,lw=1,ls='--')
    ax.scatter([.75],[1],s=29,c=A,zorder=5)
    ax.scatter([0,2,1,1],[0,4,1,2],s=29,edgecolors=A,facecolors='white',zorder=4)
    ax.text(1.54,2,'x²',color=G);ax.text(.36,1.45,'2x',color=C)
    ax.set(xlim=(-.12,2.15),ylim=(-.14,4.23),xticks=[0,.75,1,2],xticklabels=['0','¾','1','2'])
    ax.set_title('An open strip',fontsize=9)
    x=np.linspace(-.6,1.8,250)
    ay.plot(x,x,color=C); ay.plot(x*x,x,color=G)
    ay.plot([0,1],[0,0],color=A,lw=2.4)
    ay.scatter([0,1],[0,0],s=25,facecolors='white',edgecolors=A,zorder=4)
    ay.scatter([0,1],[0,1],s=28,facecolors='white',edgecolors=G,zorder=4)
    y=np.linspace(0,1,151)
    ay.plot(y*y,y,color=A,lw=2.6,zorder=3)
    ay.set(xlim=(-.35,1.9),ylim=(-.5,1.8),xticks=[0,.5,1,1.5])
    ay.set_title('A shared witness',fontsize=9)
    for a in (ax,ay):a.set_xlabel('x');a.set_ylabel('y',rotation=0)
    finish(fig,12)
    fig,ax=axes(2.62)
    for x in [np.linspace(-.7,0,91),np.linspace(0,1,91),np.linspace(1,1.61,91)]:
        ax.fill_between(x,x,x*x,color='#d8ebe7')
        ax.plot(x,x,color=C,lw=1.8)
        ax.plot(x,x*x,color=G,lw=1.8)
    ax.vlines([0,1],-.77,2.65,color='#778790',ls='--',lw=1)
    ax.scatter([0,1],[0,1],color=A,s=30,zorder=5)
    ax.text(-.49,.52,'y = x²',color=G)
    ax.text(1.18,.79,'y = x',color=C)
    ax.set(xlim=(-.7,1.61),ylim=(-.77,2.65),xticks=[-.5,0,.5,1,1.5],xlabel='Base coordinate',ylabel='Fiber coordinate')
    finish(fig,14)
    fig,(ax,ay)=plt.subplots(1,2,figsize=(6.1,2.15),gridspec_kw={'wspace':.28})
    t=np.arange(1,21)
    for i,c in ((3,'#97633b'),(7,C),(12,G)):
        ax.plot(t,np.minimum(t,i),color=c,label=f'i = {i}',lw=1.5)
    ax.legend(fontsize=8,frameon=False,loc='upper left')
    ax.set_title('Fixed parameters',fontsize=9)
    ay.plot(t,t,color=A,lw=2)
    for i in (3,7,12):
        ay.plot(t,np.minimum(t,i),color='#788a98',lw=.85,ls='--')
    ay.set_title('A parameter chosen at each height',fontsize=9)
    for a in (ax,ay):a.set(xlim=(1,20),ylim=(0,21),xticks=[1,5,10,15,20],xlabel='Height')
    ax.set_ylabel('Count')
    finish(fig,23)
