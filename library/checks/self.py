"""Finite criteria for KSS Question 8.1. No floating-point arithmetic.
4-bit canonical representatives are checked for coverage separately in four.py.
The negative tests are not claimed exhaustive in general.
"""
from fractions import Fraction as Q
from itertools import product
from functools import cache
from collections import Counter
import json
from pathlib import Path

def replace(r,i,b):
    return r[:i]+(b,)+r[i+1:]

def classify(points,n):
    root=(2,)*n
    colors={tuple(int(x) for x in format(i,"0%db"%n)) for i in points}
    @cache
    def core(r):
        if 2 not in r: return r in colors
        i=r.index(2)
        a,b=[core(replace(r,i,t)) for t in (0,1)]
        return a if a==b else None
    def forks(r,i):
        return [replace(r,i,t) for t in (0,1)]
    @cache
    def dp(r):
        if core(r)!=None: return 0,()
        costs={i:1+Q(sum(dp(s)[0] for s in forks(r,i)),2) for i,x in enumerate(r) if x==2}
        v=min(costs.values())
        return v,tuple(i for i,a in costs.items() if a==v)
    c=dp(root)[0]
    @cache
    def optional(r):
        if core(r)!=None:return 0
        return min([c]+[1+Q(sum(optional(s) for s in forks(r,i)),2) for i,x in enumerate(r) if x==2])
    if optional(root)==c: return c,'C'
    reached=set()
    def go(r):
        if r in reached:return
        reached.add(r)
        for i in dp(r)[1]:
            for s in forks(r,i): go(s)
    go(root)
    @cache
    def compulsory(r,i):
        if core(r)!=None:return False
        return all(j==i or all(compulsory(s,i) for s in forks(r,j)) for j in dp(r)[1])
    @cache
    def front(r):
        # Initial fixed list of queries with an optimal continuation.
        A=dp(r)[1]
        out={0}
        for i in A:
            a,b=[front(s) for s in forks(r,i)]
            out.update(t|(1<<i) for t in a&b)
        return out
    expensive=max(dp(r)[0] for r in reached)
    ready=max(t.bit_count() for r in reached for t in front(r))
    tied=any(not compulsory(r,i) for r in reached for i in dp(r)[1])
    reason = 'tie' if tied and expensive>c else 'batch' if ready>c else 'remaining'
    return c,reason,expensive,ready,tied,optional(root)

def each4():
    data=json.loads(Path(__file__).with_name("four.json").read_text(encoding="ascii"))
    for row in data[:-1]:
        yield row["where"]

def main():
    hist=Counter()
    for points in each4():
        out=classify(points,4)
        if out[1]!="C":
            c,reason,e,r,t,v=out
            print(f"support={points} a={c} penalty-opt={v} R={e} d={r} tie={t} fail={reason}")
        hist[out[1]]+=1
    assert hist=={"C":213,"batch":1,"tie":8} and sum(hist.values())==222
    print("PASS all 222 four-bit NPN classes",dict(hist))
    small=[classify([x for x in range(8) if mask>>x&1],3) for mask in range(256)]
    assert all(z[1]=='C' for z in small)
    print("PASS all 256 functions on three bits including dummy coordinates")
    for pts in ([28,11,25,12,13,29],[7,11,30,18],[2,9,3,12,10,13,11,4]):
        a,r,b,d,t,v=classify(pts,5)
        assert r=='remaining'
        print(f"Outside three tests on 5 bits {sorted(pts)} a={a} R={b} d={d} tie={t} penalty-opt={v}")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertions enabled.")
    main()
