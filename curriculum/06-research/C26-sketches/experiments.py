"""Numerical experiments for Chapter 24. Python 3.12 and NumPy 2.6.0.
Run python experiments.py to print a fresh report. Use --check to verify
the reference results up to floating point and QR sign conventions.
"""
import json
import os
from pathlib import Path
import sys
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np

N, S, TRIALS = 64, 10, 512

def rng(seed):
    return np.random.Generator(np.random.PCG64(seed))

def signs(g, k):
    return 2.0*g.integers(0, 2, size=(N, k))-1.0

def basis(y):
    return np.linalg.qr(y, mode='reduced')[0]

def hadamard():
    h = np.ones((1, 1))
    while h.shape[0] < N:
        h = np.block([[h, h], [h, -h]])
    return h/np.sqrt(N)

def trace_trial(A):
    g = rng(2601)
    exact = float(np.trace(A))
    estimates = []
    for _ in range(TRIALS):
        z = signs(g, 3*S)
        h = np.sum(z*(A@z))/(3*S)
        Q = basis(A@g.standard_normal((N, S)))
        y = signs(g, S)
        u = y-Q@(Q.T@y)
        hp = np.sum(Q*(A@Q))+np.sum(u*(A@u))/S
        estimates.append([h,hp])
    err = np.array(estimates)/exact-1
    off = A-np.diag(np.diag(A))
    theory = np.sqrt(2/(3*S))*np.linalg.norm(off, 'fro')/exact
    return dict(exact=exact, theory_h=float(theory),
                bias=err.mean(axis=0).tolist(),
                rmse=np.sqrt(np.mean(err**2, axis=0)).tolist(),
                se=(err.std(axis=0, ddof=1)/np.sqrt(TRIALS)).tolist(),
                abs95=np.quantile(abs(err), 0.95, axis=0).tolist())

def holdout(A):
    g = rng(2602)
    vals = []
    for _ in range(TRIALS):
        R = g.standard_normal((N, S))
        Q = basis(A@R)
        B = A-Q@(Q.T@A)
        scale = np.linalg.norm(B, 2)
        def peak(X):
            return np.linalg.norm(B@X, axis=0).max()/scale
        vals.append([scale, peak(R), peak(g.standard_normal((N, S)))])
    vals = np.asarray(vals)
    return {"median":np.median(vals, axis=0).tolist(),
            "max_reused":float(vals[:,1].max()),
            "min_fresh":float(vals[:,2].min()),
            "failures_c2":(2*vals[:,1:] < 1).sum(axis=0).tolist()}

def log_trial():
    # Store the basis to check orthogonality and reorthogonalize twice.
    d = np.geomspace(1.0, 64.0, N)
    v = signs(rng(2603),1).ravel()/np.sqrt(N)
    exact = np.log(d).mean()
    V = np.empty((N,0))
    T = np.zeros((32,32))
    errs = {}
    for j in range(32):
        V = np.column_stack((V,v))
        r = d*v
        T[j,j] = v@r
        r -= T[j,j]*v
        if j > 0:
            r -= T[j-1,j]*V[:,j-1]
        for _ in range(2):
            r -= V@(V.T@r)
        if j+1 in [1,2,4,8,12,16,24,32]:
            x,U = np.linalg.eigh(T[:j+1,:j+1])
            assert x.min() >= 1-1e-12 and x.max() <= 64+1e-12
            errs[str(j+1)] = float(U[0]**2@np.log(x)-exact)
        if j < 31:
            b = np.linalg.norm(r)
            T[j+1,j] = T[j,j+1] = b
            v = r/b
    return dict(mean_log=float(exact), error=errs,
                orthogonality=float(np.linalg.norm(V.T@V-np.eye(32),2)))

def least_squares():
    # The first two Hadamard columns are orthonormal, with dyadic entries.
    h = hadamard()
    u,w = h[:,0],h[:,1]
    data = []
    S0 = rng(2604).standard_normal((16,N))/4
    for p in [8,16,24,28,32,40]:
        eta = 2.0**(-p)
        A = np.column_stack([u, u+eta*w])
        b = eta*w
        true = np.array([-1.,1.])
        def error(x):
            return float(np.linalg.norm(x-true)/np.sqrt(2))
        try:
            normal = error(np.linalg.solve(A.T@A, A.T@b))
        except np.linalg.LinAlgError:
            normal = None
        R = np.linalg.qr(S0@A, mode='r')
        C = np.linalg.solve(R.T, A.T).T
        y = np.linalg.lstsq(C,b,rcond=None)[0]
        data.append(dict(p=p, cond=float(np.linalg.cond(A)), normal=normal,
                         qr=error(np.linalg.lstsq(A,b,rcond=None)[0]),
                         pc_cond=float(np.linalg.cond(C)),
                         pc=error(np.linalg.solve(R,y))))
    return data

def run():
    h = hadamard()
    assert np.allclose(h.T@h,np.eye(N))
    diag = np.diag(np.arange(1.,N+1)**-1.75)
    rot = h@diag@h.T
    return dict(numpy=np.__version__, n=N, width=S, trials=TRIALS,
                diagonal=trace_trial(diag), mixed=trace_trial(rot),
                validation=holdout(diag), slq=log_trial(), fit=least_squares())

def check(r):
    ref = json.loads(Path(__file__).with_name("results.json").read_text())
    for key in ['diagonal','mixed','validation']:
        for name in r[key]:
            np.testing.assert_allclose(r[key][name],ref[key][name],rtol=1e-7,atol=1e-10)
    for j,e in r['slq']['error'].items():
        assert abs(e-ref['slq']['error'][j]) < 1e-11
    assert r['slq']['orthogonality'] < 1e-11
    for a,b in zip(r['fit'], ref['fit'], strict=True):
        assert a['p']==b['p'] and a['pc_cond'] < 5
        assert abs(a['cond']/b['cond']-1) < .01
        assert max(a['qr'],a['pc']) < 0.01
    print("Passed. Compare the rounding-sensitive normal-equations column separately.")

if __name__=='__main__':
    result = run()
    if '--check' in sys.argv:
        check(result)
    else:
        print(json.dumps(result,indent=2,allow_nan=False))
