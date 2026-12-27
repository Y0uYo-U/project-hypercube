"""Exact dynamic programming plus a different, five-number analytic proof.
The Lean kernel checks the analytic potential independently on all faces."""
from functools import cache
from fractions import Fraction as Q
from itertools import product
from collections import Counter

def answer(x):
    if x[0] == x[1] == x[2]:
        return x[0], (0,1,2)
    i, = [j for j in range(3) if x[j] > x[(j+1)%3]]
    return x[3+i], (i,(i+1)%3,3+i)

P = list(product((0,1), repeat=6))
sign = {x:2*answer(x)[0]-1 for x in P}
assert sum(sign.values()) == 0
for x in P:
    a,S = answer(x)
    assert len(set(S)) == 3
    for y in P:
        if all(x[i] == y[i] for i in S):
            assert (a,S) == answer(y)

@cache
def dp(r):
    sub = [x for x in P if all(i<0 or i==j for i,j in zip(r,x))]
    m = Q(sum(sign[x] for x in sub),len(sub))
    if abs(m) == 1:
        return m, 1, 0
    best, value = abs(m), Q(7)
    for j,t in enumerate(r):
        if t >= 0:
            continue
        z0,z1 = [dp(r[:j]+(b,)+r[j+1:]) for b in (0,1)]
        best = max(best, (z0[1]+z1[1])*Q(1,2)-Q(4,13))
        value = min(value, 1+(z0[2]+z1[2])*Q(1,2))
    return m,best,value


def formula(r):
    u = [1 if t<0 else 2*t for t in r]
    p8 = u[0]*u[1]*u[2]+sum(u[i]*(2-u[(i+1)%3])*u[3+i] for i in range(3))
    assert 0 <= p8 <= 8
    return Q(p8,4)-1

V = (16,28,24,13,0)
def residual(r):
    k = 6-r.count(-1)
    return 52 if not k else 36 if k==1 else V[int(4*abs(formula(r)))]

def upper(x):
    if x[0]:
        if not x[1]: return x[3],3
        return (1,3) if x[2] else (x[4],4)
    if x[2]: return x[5],3
    return (x[4],4) if x[1] else (0,3)

def check():
    assert dp((-1,)*6) == (0,0,Q(13,4))
    assert all(answer(x)[0]==upper(x)[0] for x in P)
    assert sum(upper(x)[1] for x in P)==64*Q(13,4)
    nodes=edges=0
    cells = {(tuple(sorted(answer(x)[1])),tuple(x[i] for i in sorted(answer(x)[1]))) for x in P}
    assert len(cells)==8
    groups=Counter()
    for r in product((-1,0,1),repeat=6):
        m,p,a = dp(r)
        assert formula(r)==m
        k=6-r.count(-1)
        assert k>=3 or abs(m)<1
        assert k!=1 or abs(m)==Q(1,4)
        assert 0<=residual(r)<=52*(1-abs(m))
        assert p <= 1-Q(residual(r),52)
        nodes+=1
        for i,t in enumerate(r):
            if t != -1: continue
            u,v = [r[:i]+(b,)+r[i+1:] for b in (0,1)]
            assert formula(u)+formula(v)==2*m
            assert residual(u)+residual(v)>=2*(residual(r)-16)
            edges+=1
            if k==1:
                groups[tuple(sorted([abs(formula(u)),abs(formula(v))]))]+=1
    assert (nodes,edges)==(729,1458)
    for s,t in product(range(-4,5),repeat=2):
        if (s+t)%2==0:
            assert V[abs((s+t)//2)] <= 16+Q(V[abs(s)]+V[abs(t)],2)
    assert 13**14 > 3**15*4**14
    print("PASS 64 inputs. Balance, 8 cells, minimum certificate 3, width 3.")
    print("PASS exact dynamic optimum and explicit upper tree:",dp((-1,)*6)[2])
    print("PASS analytic residual, independent DP, 729 faces and 1458 splits.")
    print("Two queries, absolute child means and number of splits:")
    for pair,n in sorted(groups.items()):
        print(" ",tuple(map(str,pair)),n)
    print("PASS (13/4)^14 > 3^15.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check()
