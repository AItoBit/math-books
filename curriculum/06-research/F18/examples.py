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

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with Python assertions enabled')
    check()
