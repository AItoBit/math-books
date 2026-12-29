"""Companion calculations for P15 Chapter 32, Python 3.12 and NumPy 2.6.
Run without arguments to print the results. Pass --check to test a fresh run.
"""
import json
from math import erfc, sqrt
from pathlib import Path
import sys
import numpy as np

B = 2000
Z = 1.959963984540054

def generator(seed):
    return np.random.Generator(np.random.PCG64(seed))

def summary(x):
    a = np.asarray(x, dtype=float)
    return {'mean':float(a.mean()),'se':float(a.std(ddof=1)/sqrt(a.size))}

def winner():
    g = generator(1501)
    p = 50
    values = np.sort(np.abs(g.standard_normal((B,p))),axis=1)
    m,l = values[:,-1],values[:,-2]
    survival = np.vectorize(lambda t: erfc(t/sqrt(2)))
    pivot = survival(m)/survival(l)
    assert np.all((pivot>=0)&(pivot<=1))
    return dict(naive=summary(m<=Z),exact_naive=.95**p,
                bonferroni=summary(survival(m)>=.05/p),
                exact_bonferroni=(1-.05/p)**p,
                conditional=summary((pivot>=.025)&(pivot<=.975)),
                split=summary(np.abs(g.standard_normal(B))<=Z))

def bh(x,q):
    p=x.shape[1]
    ranks=np.arange(1,p+1)
    return np.max(np.where(np.sort(x,axis=1)<=q*ranks/p,ranks,0),axis=1)

def testing():
    g=generator(1502)
    p,q=20,.10
    k=np.arange(1,p+1)
    harmonic=float(np.sum(1/k))
    probs=np.r_[1-q*harmonic,q/k]
    sizes=g.choice(p+1,size=B,p=probs)
    u=g.random((B,p))
    order=np.argsort(np.argsort(u,axis=1),axis=1)
    # Match the arithmetic order in bh on the equality boundary.
    x=np.where(order<sizes[:,None],q*sizes[:,None]/p,1.)
    raw=bh(x,q)
    assert np.array_equal(raw,sizes)
    corrected=bh(x,q/harmonic)
    assert np.all(corrected==0)
    return dict(independent=summary(bh(g.random((B,p)),q)>0),
                dependent=summary(raw>0),theory=q*harmonic,
                corrected=summary(corrected>0),null_at_first_grid=summary(x[:,0]<=q/p))

def nuisance():
    g=generator(1503)
    result=[]
    for n in [64,256,1024,4096]:
        oracle=[];edge=[];fast=[]
        # theta = J = Omega = 1. Work in true residual coordinates.
        for _ in range(B//40):
            v=g.standard_normal((40,n))
            u=g.standard_normal((40,n))
            for error,out in [(0.,oracle),(n**(-.25),edge),(n**(-1/3),fast)]:
                d=v-error
                slope=(d*(v+u)).sum(axis=1)/(d*d).sum(axis=1)
                out.extend(sqrt(n)*(slope-1))
        def report(x):
            return dict(displacement=summary(x),coverage=summary(np.abs(x)<=Z))
        result.append(dict(n=n,oracle=report(oracle),edge=report(edge),fast=report(fast)))
    return result

def coverage():
    g=generator(1504)
    m=199
    groups=g.random((B,m))<.10
    scores=abs(g.standard_normal((B,m)))*np.where(groups,6.,1.)
    k=180
    pooled=np.partition(scores,k-1,axis=1)[:,k-1]
    marginal=[];stratified=[]
    for group,scale in [(False,1.),(True,6.)]:
        target=abs(g.standard_normal(B))*scale
        marginal.append(summary(target<=pooled))
        radii=[]
        for row,labels in zip(scores,groups):
            s=row[labels==group]
            # ceiling of 9*(len(s)+1)/10 by integer arithmetic
            rank=(9*(len(s)+1)+9)//10
            radii.append(np.sort(np.r_[s,np.inf])[rank-1])
        stratified.append(dict(coverage=summary(target<=radii),
                               unbounded=summary(np.isinf(radii))))
    return dict(pooled=marginal,stratified=stratified,
                overall=.9*marginal[0]['mean']+.1*marginal[1]['mean'],
                median_radius=float(np.median(pooled)))

def powered():
    g=generator(1505)
    n,N=100,900
    x=g.standard_normal((B,n))
    y=.8*x+.6*g.standard_normal((B,n))
    delta=g.standard_normal((B,N)).mean(axis=1)-x.mean(axis=1)
    baseline=y.mean(axis=1)
    records=[]
    for sign,t in [(1,0.),(1,1.),(1,.72),(-1,1.),(-1,-.72)]:
        values=baseline+t*sign*delta
        records.append(dict(sign=sign,weight=t,risk=summary(n*values**2),
                       theory=1-2*.8*sign*t+(1+n/N)*t*t))
    return records

def run():
    return dict(replicates=B,numpy=np.__version__,winner=winner(),
                testing=testing(),nuisance=nuisance(),coverage=coverage(),powered=powered())

def compare(a,b):
    if isinstance(b,dict):
        assert set(a)==set(b)
        for k in b:
            if k!='numpy':
                compare(a[k],b[k])
    elif isinstance(b,list):
        for x,y in zip(a,b,strict=True):
            compare(x,y)
    else:
        np.testing.assert_allclose(a,b,rtol=1e-9,atol=1e-11)

if __name__=='__main__':
    fresh=run()
    if '--check' in sys.argv:
        ref=json.loads(Path(__file__).with_name('results.json').read_text())
        compare(fresh,ref)
        print('Five experiments agree with the recorded results.')
    else:
        print(json.dumps(fresh,indent=2,allow_nan=False))
