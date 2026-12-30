"""Exact binary partitions and finite examples for Algorithmic Randomness."""
from math import comb, floor, sqrt
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import numpy as np

captions = {
1:("One redundant cylinder","At depth three, 00 accounts for two outcomes already covered by 0. The bottom row counts each accepted outcome just once."),
2:("A forecast of 1010","Each correct prediction halves the surviving set of possible histories. Among sixteen histories only one survives all four comparisons."),
3:("Betting the entire fortune","Of eight three-bit histories one reaches eight units of capital. The others have already lost the stake or lose on the final bet."),
5:("One union at four stages","The first two words are 010 and 01. Repeating 010 adds nothing. Adjoining 1 extends the union to six of the eight cells."),
7:("A lower approximation","The listing 00, 001, 111, 01, 110 has a flat step. After five reports the accepted mass is three quarters. Silence alone cannot certify a final value."),
8:("Subdividing one test level","Program e receives fraction 1 divided by 2^(e+1) of the available mass. After four reservations one sixteenth remains for the other programs."),
9:("Counting incidences","Four visits to the first cylinder and two to the second give six hits in total. The shaded threshold counts each position with at least two hits just once."),
10:("The signed walk after ten steps","Probabilities are binomial masses at even displacements. The highlighted columns show the event that the absolute sum is at least six."),
11:("The three starting offsets","For blocks of length three the rows use disjoint windows within each row. Reading the rows together recovers every complete window."),
13:("A request of length three","Splitting down the zero branch reserves 000. The free siblings 001, 01 and 1 have pairwise different lengths."),
15:("Reading deficiency","For this illustrative profile, a point strictly above the horizontal line witnesses failure at allowance three. Equality is harmless. These are schematic values, not computed universal complexities."),
16:("Strict thresholds for one output","For mass 5/16, the largest crossed dyadic threshold is 1/4. Every smaller threshold is crossed too. Together they sum to 1/2."),
17:("The uncertainty in four bits","The prefix 1011 localizes a real to a half-open interval of length 1/16. An approximation inside this interval leaves less than 1/16 to enumerate."),
21:("A finite product event","Five of sixteen equal rectangles are marked. Two first-coordinate words have sections of relative size at least one half."),
22:("Three attempts at a visit","For the class beginning with 1, a failure consumes one zero. Missing three times in succession costs one eighth of the total mass."),
23:("A two-to-one transformation","On length-three inputs the map to two adjacent differences pairs complementary words. Each output receives the same number of inputs."),
24:("The cost of the square positions","At length n the missing fraction is the integer part of the square root of n divided by n. Every square creates a jump. The upper envelope tends to zero."),
25:("Two incompatible laws","For twelve tosses the expected counts of ones under the fair and three-quarter laws are six and nine. The two distributions still overlap at every count."),
26:("A code for the length","The steps give twice the binary length of n+1 plus one. The straight line gives n. The increasing gap defeats any fixed additive allowance.")
}
anchor={1:"issue is overlap",2:"Suppose a forecaster",3:"The forecaster in Chapter",5:"An instrument reports",7:"An open event can",8:"The definition of Martin-Löf randomness",9:"A weather station",10:"The phrase almost",11:"A claim of frequency",13:"A stream of requests",15:"We can now ask",16:"A shortest program",17:"The probability that a universal",21:"Let X and Y both",22:"A closed set can",23:"A computable map",24:"Incompressibility has",25:"The Bernoulli law",26:"Length is itself"}
ink, blue, copper, pale, light="#162748","#0B658D","#B45621","#D5EBF1","#F7D6A4"

def render(dest):
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":9.8,
        "axes.spines.right":False,"axes.spines.top":False,"axes.linewidth":.65,
        "axes.edgecolor":"#7A95A1","text.color":ink,"pdf.fonttype":42})
    fig,ax=plt.subplots(figsize=(5,3.25))
    fig.subplots_adjust(0,0,1,1)
    ax.set(xlim=(-.01,1.01),ylim=(-.72,6.26))
    ax.axis("off")
    path="101101"
    for k in range(7):
        for i in range(2**k):
            x=(i+.5)/2**k
            lit=i==int(path[:k] or "0",2)
            color="#ffca81" if lit else "#58bcd1"
            if k:
                p=(i//2+.5)/2**(k-1)
                ax.plot([p,x],[7-k,6-k],lw=2.2 if lit else .85,color=color,alpha=1 if lit else .66,zorder=2 if lit else 1)
            ax.scatter([x],[6-k],s=(58 if lit else 32)*(.73**k),color=color,zorder=4)
            if lit and k:
                ax.text(x+(.018 if path[k-1]=="1" else -.025),6-k+.26,path[k-1],color="#ffca81",size=10,ha="center")
    for i in range(64):
        ax.add_patch(Rectangle((i/64,-.58),.012,.22,fc="#ffca81" if i==45 else "#589eb9",lw=0))
    fig.savefig(dest/"arc.pdf",transparent=True)
    plt.close(fig)
    for n in captions:
        fig,ax=plt.subplots(figsize=(4.55,2.48))
        fig.subplots_adjust(.15,.225,.975,.94)
        def row(y,a,b,label="",c=blue):
            ax.add_patch(Rectangle((a,y-.36),b-a,.72,facecolor=c,edgecolor="white",lw=1))
            if label:ax.text((a+b)/2,y,label,ha="center",va="center",color=ink if c in (pale,light) else "white",fontsize=9)
        def plain(x0,x1,y0,y1):
            fig.subplots_adjust(.025,.025,.975,.975)
            ax.set(xlim=(x0,x1),ylim=(y0,y1))
            ax.axis("off")
        if n in (1,5):
            plain(-1.5,8.2,-.7,4.9)
            labels,sets=(["0","00","11","union"],[range(4),range(2),[6,7],[0,1,2,3,6,7]]) if n==1 else (["010","01","010","1"],[[2],[2,3],[2,3],range(2,8)])
            for j in range(8):
                ax.text(j+.5,4,format(j,"03b"),size=9,ha="center")
            for k,(label,S) in enumerate(zip(labels,sets)):
                ax.text(-.16,3-k,label,ha="right",va="center",weight="bold")
                for j in range(8):row(3-k,j,j+1,c=(blue if k!=1 else copper) if j in S else pale)
        elif n in (2,8,13,22):
            plain(-.23,1,-.66,4.8)
            for k in range(5):
                label={2:"1010"[:k],8:str(k),13:"0"*k,22:"0"*k}.get(n)
                ax.text(-.03,4-k,(label or "start") if n!=8 else f"{k} used",ha="right",va="center")
                if n==13 and k==4:ax.text(.5,0,"reserved         free words",ha="center",va="center");continue
                row(4-k,0,1,c=pale)
                if n in (2,22):
                    left=int(label or "0",2)/2**k
                    row(4-k,left,left+2**(-k),c=blue)
                elif n==8:
                    for j in range(k):row(4-k,1-2**(-j),1-2**(-j-1),str(j),c=[blue,copper][j%2])
                else:
                    for j in range(k):row(4-k,2**(-j-1),2**(-j),"0"*j+"1",c=[blue,ink][j%2])
                    row(4-k,0,2**(-k),"000" if k==3 else "",c=copper if k==3 else pale)
        elif n==3:
            plain(-.03,1.03,-.6,3.5)
            for k in range(4):
                for i in range(2**k):
                    x=(i+.5)/2**k
                    if k:ax.plot([(i//2+.5)/2**(k-1),x],[4-k,3-k],color="#8eb6c7",lw=1.5)
                    ax.text(x,3-k,str(2**k if i==0 else 0),color="white",ha="center",va="center",bbox=dict(boxstyle="circle",fc=copper if i==0 else blue,ec="white"))
        elif n==7:
            vals=[0,.25,.25,.375,.625,.75]
            ax.step(range(6),vals,where="post",color=blue)
            ax.scatter(range(6),vals,color=copper,s=16,zorder=3)
            ax.set(xlabel="Reports received",ylabel="Mass",xticks=range(6),yticks=[0,.25,.5,.75,1])
        elif n==9:
            ax.bar(["00","01","10","11"],[4,2,0,0],color=[blue,copper,blue,blue])
            ax.axhline(2,color=ink,ls="--")
            ax.axvspan(-.5,1.5,color=light,zorder=-2)
            ax.set(xlabel="Prefix",ylabel="Visits",ylim=(0,4.4),yticks=[0,2,4])
        elif n in (10,25):
            if n==10:
                x=np.arange(-10,11,2)
                ax.bar(x,[comb(10,j)/1024 for j in range(11)],width=1.58,color=[copper if abs(j)>=6 else blue for j in x])
                ax.set(xticks=range(-10,11,4),xlabel="Signed sum")
            else:
                x=np.arange(13)
                for p,c,d in [(.5,blue,-.19),(.75,copper,.19)]:
                    ax.bar(x+d,[comb(12,j)*p**j*(1-p)**(12-j) for j in range(13)],width=.37,color=c,label=f"p = {p}")
                ax.legend(frameon=False,loc="upper left",fontsize=8.7)
                ax.set(xticks=range(0,13,2),xlabel="Ones")
            ax.set_ylabel("Probability")
        elif n==11:
            plain(-1.45,11.1,-.6,3.65)
            for i,b in enumerate("10110011001"):ax.text(i+.5,3,b,ha="center",va="center")
            for i in range(3):
                ax.text(-.15,2-i,f"+{i}",ha="right",va="center")
                for j in range(i,9,3):row(2-i,j,j+3,"10110011001"[j:j+3],[blue,copper][(j//3)%2])
        elif n==15:
            vals=[0,1,2,3,2,3,4,5,2,3,3,4]
            ax.step(range(1,13),vals,where="mid",color=blue)
            ax.axhline(3,ls="--",color=copper)
            ax.scatter(range(1,13),vals,color=ink,s=15)
            ax.set(xlabel="Prefix length",ylabel="Deficiency",yticks=[0,1,2,3,4,5])
        elif n==16:
            ax.bar(range(1,8),[2**(-j) for j in range(1,8)],color=[copper]+[blue]*6)
            ax.axhline(5/16,ls="--",color=ink)
            ax.set(xlabel="Threshold index",ylabel="Mass",yticks=[0,.125,.25,.3125,.5],yticklabels=["0","1/8","1/4","5/16","1/2"])
        elif n==17:
            plain(9.4,13.6,-.65,1.5)
            for j in range(10,13):row(.62,j,j+1,format(j,"04b"),blue if j==11 else pale)
            for j in range(10,14):ax.text(j,-.1,str(j)+"/16",ha="center")
            ax.plot([11.34],[.97],marker="v",ms=10,color=copper)
            ax.text(11.34,1.15,"lower estimate",ha="center")
        elif n==21:
            fig.subplots_adjust(.15,.23,.96,.96)
            grid=np.array([[1,1,0,0],[1,0,1,0],[0,1,0,0],[0,0,0,0]])
            assert grid.sum()==5 and (grid.sum(axis=0)>=2).sum()==2
            for i in range(4):
                for j in range(4):row(j,i,i+1,c=blue if grid[j,i] else pale)
            labels=["00","01","10","11"]
            ax.set(xlim=(0,4),ylim=(-.5,3.5),xticks=[.5,1.5,2.5,3.5],yticks=range(4),xticklabels=labels,yticklabels=labels,xlabel="First word",ylabel="Second word")
        elif n==23:
            plain(-.3,4.3,-.6,2.6)
            for i,w in enumerate(["00","01","10","11"]):
                a,b=map(int,w)
                row(2,i,i+1,w,c=ink)
                for seed in (0,1):
                    row(1-seed,i,i+1,f"{seed}{seed^a}{seed^a^b}",c=(blue,light)[seed])
        elif n==24:
            x=np.arange(1,101)
            ax.plot(x,1/np.sqrt(x),ls="--",color=copper)
            ax.plot(x,np.floor(np.sqrt(x))/x,color=blue)
            ax.set(xlabel="Prefix length",ylabel="Lost fraction",xlim=(0,100))
        elif n==26:
            x=np.arange(1,33)
            ax.plot(x,x,color=copper)
            ax.step(x,[2*int(k+1).bit_length()+1 for k in x],where="post",color=blue)
            ax.set(xlabel="Length n",ylabel="Bits",xlim=(1,32))
        else:raise ValueError(n)
        fig.savefig(dest/f"fig{n}.pdf")
        fig.savefig(dest/f"fig{n}.png",dpi=145)
        plt.close(fig)
