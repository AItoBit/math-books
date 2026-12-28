"""Independent checks for finite examples in F18. This is not a proof of general claims."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm, isqrt

def height(x):
    return max(abs(x.numerator),x.denominator)

def row(q):
    return [Q(p,q) for p in range(q+1) if gcd(p,q)==1]

def graph(n,d):
    return {Q(p,q) for q in range(1,n+1) for p in range(q+1)
            if max(height(Q(p,q)),height(Q(p,q)**d))<=n}

def det(a,b,c):
    return ((b-a)*(c*c-a*a)-(c-a)*(b*b-a*a))

def check():
    assert graph(0,2)==set()
    assert graph(15,2)=={Q(0),Q(1),Q(1,2),Q(1,3),Q(2,3)}
    assert graph(16,2)-graph(15,2)=={Q(1,4),Q(3,4)}
    assert graph(27,3)==graph(15,2)
    assert graph(8,2)==graph(8,3) and graph(9,2)-graph(9,3)=={Q(1,3),Q(2,3)}
    for t in range(41):
        for d in range(1,6):
            expected={x for q in range(1,t+1) if q**d<=t for x in row(q)}
            assert graph(t,d)==expected
    assert all(3**5<=t<4**5 for t in range(243,779))
    assert graph(25,2)-graph(24,2)==set(row(5))
    xs=sorted({x for q in range(1,14) for x in row(q)})
    neighbors=0
    for a,c in combinations(xs,2):
        b,d=a.denominator,c.denominator
        if (c-a)*b*d==1:
            neighbors+=1
            m=Q(a.numerator+c.numerator,b+d)
            assert a<m<c and m.denominator==b+d
            assert all(x.denominator>=b+d for x in xs if a<x<c)
    for a,b,c in combinations(xs,3):
        area=det(a,b,c)
        assert area==(b-a)*(c-a)*(c-b)>0 and area==-det(a,c,b)
        assert (area*(a.denominator*b.denominator*c.denominator)**2).denominator==1
    assert det(Q(1,3),Q(2,5),Q(1,2))==Q(1,900)
    assert min(d for d in range(1,81) if Q(8,d+3)<Q(1,10))==78
    assert sum(range(1,80))==3160
    assert lcm(2,3)==6
    forms=0
    for a,u,c in product(range(1,31),range(31),range(1,31)):
        if u<=a<=c:
            forms+=1
            D=4*a*c-u*u
            assert D>=3*a*c>=3*c>=3*u
    for a,c in [(1,6),(2,3)]:
        assert 4*a*c-1==23 and Q(1+23,4*a*a)==Q(c,a)
    for n in range(1,50):
        assert sum(len(row(q)) for q in range(1,isqrt(n)+1))<=n+1
    print(f'Passed 205 complete height searches, {neighbors} neighbor intervals, '
          f'{len(xs)*(len(xs)-1)*(len(xs)-2)//6} determinants and {forms} reduced-form inequalities.')

def check_studies():
    # Census and gaps in the same height window, using exact rational arithmetic.
    counts=[len(row(q)) for q in range(1,13)]
    assert counts==[2,1,2,2,4,2,6,4,6,4,10,4] and sum(counts)==47
    assert sum(size*(12//q) for q,size in enumerate(counts,1))==90
    xs=sorted(x for x in graph(144,2) if Q(1,3)<=x<=Q(1,2))
    assert [a.denominator for a in xs]==[3,11,8,5,12,7,9,11,2]
    assert [a.denominator+b.denominator for a,b in zip(xs,xs[1:])]==[14,19,13,17,19,16,20,13]
    assert [b-a for a,b in zip(xs,xs[1:])]==[Q(1,d) for d in [33,88,40,60,84,63,99,22]]
    assert sum((b-a for a,b in zip(xs,xs[1:])),Q(0))==Q(1,6)
    assert [len(graph(64,d)) for d in range(2,10)]==[23,7,3,3,3,2,2,2]
    assert det(*xs[:3])==Q(1,69696)
    assert det(xs[0],xs[2],xs[3])==Q(1,14400)
    assert det(xs[0],xs[2],xs[-1])==Q(1,1152)
    # The two interval presentations cover five indices with ten occurrences.
    intervals=[set(range(a,b+1))&set(range(c,d+1))
               for a,b in [(0,5),(4,8)] for c,d in [(2,4),(3,6)]]
    assert sum(map(len,intervals))==10 and set.union(*intervals)==set(range(2,7))
    # Degree versus covering exponent and the cubic interpolation identity.
    assert next(d for d in range(1,20) if Q(8,d+3)<1)==6
    for h,a in product([Q(1,20),Q(1,3),Q(1,2)],[0,1,2,3]):
        b,c=a+h,a+2*h
        assert (b-a)*(c**3-a**3)-(c-a)*(b**3-a**3)==6*a*h**3+6*h**4
    # Counting after exchanging sign and reciprocal, and the square bound.
    assert len({Q(p,q) for p in range(-3,4) for q in range(1,4)})==15
    assert [len(graph(t,3)) for t in (0,1,7,8,26,27)]==[0,2,2,3,3,5]
    assert sum(len(row(q)) for q in range(1,37))==397
    for n in range(1,81):
        assert 8*sum(len(row(q)) for q in range(1,n+1))>=n*n
        assert 4*sum((n//d)**2 for d in range(2,n+1))<=3*n*n
    assert [n for n in range(50) if Q(3,5)<Q(n,n+1)<Q(4,5)]==[2,3]
    assert det(100,102,105)==30 and det(0,4,10)==240
    assert 6**5==7776 and 7**5==16807 and 6**5<=10000<7**5
    assert 14**3<=3000<15**3 and 144**3<=3000000<145**3
    # Fundamental representatives and the change of basis.
    x,y=Q(5,12),Q(7,18)
    assert (x+50,y-20)==(Q(605,12),Q(-353,18))
    assert x+y==Q(29,36) and lcm(x.denominator,y.denominator)==36
    assert [(n*y)%1 for n in (0,12,24)]==[0,Q(2,3),Q(1,3)]
    triples=[(a,b,c) for a in range(1,24) for b in range(-a,a+1)
             for c in range(a,24) if 4*a*c-b*b==23]
    assert triples==[(1,-1,6),(1,1,6),(2,-1,3),(2,1,3)]
    # Product constants at depth two and the integer complexity example.
    assert 5**6<=9*4096<6**6 and 2**12<=5*4096<3**12
    assert 9+5+2**12==4110 and 256**3<4110*4096
    assert 3**3*35==945 and 12**3*35==60480
    feasible=[n for n in range(1,946) if any(
        n<=3*m*m and m**6<=35*n*n for m in range(1,1+isqrt(315)))]
    assert max(feasible)==867
    print('Passed the census, gap, area, projection, coefficient and complexity checks.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with Python assertions enabled')
    check()
    check_studies()
