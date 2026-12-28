"""Independent checks on finite examples. Run with Python 3.11+."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import isqrt

def words(n):
    return [''.join(u) for u in product('01', repeat=n)]

def covered(code, depth):
    return {v for v in words(depth) if any(v.startswith(u) for u in code)}

def prefix_free(code):
    return all(i == j or not a.startswith(b)
               for i,a in enumerate(code) for j,b in enumerate(code))

def charge(code):
    return sum(F(1, 2**len(u)) for u in code)

def prefixes():
    for code,free in [(['00','010','011','10'],{'110','111'}),
                      (['00','010','110','10'],{'011','111'})]:
        assert prefix_free(code) and charge(code)==F(3,4)
        assert set(words(3))-covered(code,3)==free
        assert len(covered(code,5))==24
    assert len(covered(['0','00','11'],4))==12
    predictions=['0'*20]*2+['01'*10]*3+['1'*20,'10'*10,'0011'*5]
    assert len(set(predictions))==5
    proposals=['0110','010','01','0110','110']
    assert [len(covered(proposals[:n],4)) for n in range(1,6)]==[1,3,4,4,6]
    assert covered(['01','110'],4)==covered(['0110','010','0111','110'],4)
    for h in range(1,9):
        assert len(covered(['0'*i+'1' for i in range(h)],h))==2**h-1
    for i in range(12):
        w=F(1,4**(i+1))
        assert sum(F(1,4**(j+1)) for j in range(i+1,i+100)) < w/3
        assert w/3+w/6 < 2*w/3 < w-w/6
    accepted=[]
    costs=[]
    for u in ['00000','0000','00001','10','0001']:
        if len(covered(accepted+[u],5))<=4:
            accepted.append(u)
        costs.append(len(covered(accepted,5)))
    assert costs==[1,2,2,2,4]
    for visits in product(range(5),repeat=4):
        for k in range(6):
            assert k*sum(v>=k for v in visits)<=sum(visits)

def games():
    for m in range(1,8):
        final=Counter()
        for v in words(2*m):
            c=1
            for b in v:
                if 0<c<3:c+=1 if b=='1' else -1
            final[c]+=1
        assert F(final[3],4**m)==(1-F(1,4**m))/3
        assert final[1]==1 and 3*final[3]+final[1]==4**m
    for pattern,value in [('01',4),('00',3)]:
        row=[8*int(pattern in w) for w in words(3)]
        for _ in range(3):
            row=[F(x+y,2) for x,y in zip(row[::2],row[1::2])]
        assert row==[value]
    for h in range(13):
        histories=words(h)
        assert sum((2*w.count('1')-h)**4 for w in histories)==(3*h*h-2*h)*2**h
        assert sum(w.index('1') if '1' in w else h+1 for w in histories)==2**h
    assert F(7,8)**6<F(1,2)<F(7,8)**5
    for pattern in ['00','01','10','11']:
        s='0011'*4
        assert sum(s.startswith(pattern,i) for i in range(4))==1

def coding():
    free=['']
    out=[]
    for k in [3,3,2,4,4,3]:
        u=max((v for v in free if len(v)<=k),key=len)
        free.remove(u)
        while len(u)<k:
            free.append(u+'1')
            u+='0'
        out.append(u)
        assert len({len(v) for v in free})==len(free)
        assert prefix_free(out+free) and charge(out+free)==1
    assert out==['000','001','01','1000','1001','101'] and free==['11']
    assert 100+2*((101).bit_length()-1)+1==113
    assert charge(['001010','001011'])==F(1,32)
    assert F(12,64)+F(1,8)==F(5,16)
    assert 43+4<48<=44+4
    for s in range(10):
        assert F(1,2**s)/F(1,2**(2*s))==2**s
    assert F(320-77-240,128)<F(1,32)
    assert sum(w[2 if w[0]=='0' else 10]=='1' for w in words(11))==1024

def pairs():
    event={(0,0),(0,1),(1,0),(1,2),(2,1)}
    columns=Counter(x for x,y in event)
    assert len(event)==5 and sum(v>=2 for v in columns.values())==2
    assert F(3,4)**10<F(1,16)<F(3,4)**9
    for n in range(1,7):
        code=[''.join(w) for w in product(('0','11'),repeat=n)]
        assert prefix_free(code) and charge(code)==F(3,4)**n
    for n in range(10):
        counts=Counter()
        for w in words(n+1):
            diff=''.join(str(int(a!=b)) for a,b in zip(w,w[1:]))
            counts[diff]+=1
            if diff=='11010':assert w in ('010011','101100')
        assert len(counts)==2**n and set(counts.values())=={2}
    for n in range(1,256):
        q,r=divmod(n,5)
        assert sum(i%5 in (0,3) for i in range(n))==2*q+(r>=1)+(r==4)
        assert sum(isqrt(k)**2==k for k in range(1,n+1))==isqrt(n)
    for n in range(9):
        for p in [F(1,2),F(3,4),F(1,4)]:
            masses=[p**v.count('1')*(1-p)**v.count('0') for v in words(n)]
            assert sum(masses)==1
            assert sum(w.count('1')*m for w,m in zip(words(n),masses))==p*n
    assert F(3,2)**3*F(1,2)==F(27,16)
    assert 3**3>2**4 and 3<2**2

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    for group in (prefixes,games,coding,pairs):
        group()
        print("F21 finite examples passed",group.__name__)
