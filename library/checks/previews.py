"""Two independent computations for KSS Sect.7, with exact rational scores.
Enumerate all 222 symmetry classes on four bits. A Bellman test for the
ordinary optimal trees is compared with the five-state preview process.
"""
from itertools import product
from functools import cache
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
import json

n=4
root=(2,)*n
points=list(product((0,1),repeat=n))
faces=list(product((0,1,2),repeat=n))
support={r:sum(1<<i for i,x in enumerate(points) if all(a==2 or a==b for a,b in zip(r,x))) for r in faces}

def setbit(r,i,b):
    return r[:i]+(b,)+r[i+1:]

def analyze(mask,lam):
    @cache
    def done(r):
        s=support[r]
        return mask&s in (0,s)
    reached=set()
    @cache
    def ordinary(r):
        if done(r): return 0,()
        costs={i:1+Q(sum(ordinary(setbit(r,i,b))[0] for b in (0,1)),2)
               for i,x in enumerate(r) if x==2}
        v=min(costs.values())
        return v,tuple(i for i,a in costs.items() if a==v)
    def explore(r):
        if r in reached: return
        reached.add(r)
        for i in ordinary(r)[1]:
            for b in (0,1): explore(setbit(r,i,b))
    explore(root)
    @cache
    def joint(r,i,b):
        # 0 impossible. 1 joint optimality. 2 also skips i on some input.
        if done(r): return 2
        now=ordinary(r)[1]
        then=ordinary(setbit(r,i,b))[1]
        best=int(i in now)
        for j in now:
            if j not in then: continue
            a,c=[joint(setbit(r,j,v),i,b) for v in (0,1)]
            if min(a,c)>0: best=max(best,a,c)
        return best
    endpoint=any(joint(r,i,b)==2 for r in reached for i in ordinary(r)[1] for b in (0,1))
    p=(1+lam)/2
    @cache
    def five(r):
        # minimum total terminal cost and possible unused preview on a minimizer
        if done(tuple(min(a,2) for a in r)):
            return sum(v<2 for v in r)+lam*sum(v>2 for v in r), max(r)>2
        trials=[]
        for i,v in enumerate(r):
            if v<2: continue
            a,b=[five(setbit(r,i,t)) for t in (0,1)]
            prob=Q(1,2) if v==2 else p if v==4 else 1-p
            trials.append(((1-prob)*a[0]+prob*b[0], a[1] or b[1]))
            if v==2:
                a,b=[five(setbit(r,i,t)) for t in (3,4)]
                trials.append((Q(a[0]+b[0],2),a[1] or b[1]))
        v=min(t[0] for t in trials)
        return v,any(y for x,y in trials if x==v)
    assert five(root)==(ordinary(root)[0],endpoint)
    # At zero price simultaneous preview of every bit is optimal.
    @cache
    def free(r):
        if done(tuple(min(a,2) for a in r)): return 0
        return 1+min(sum((p if b+3==v else 1-p)*free(setbit(r,i,b)) for b in (0,1))
                     for i,v in enumerate(r) if v>=3)
    freezero=Q(sum(free(t) for t in product((3,4),repeat=n)),2**n)
    assert freezero<=ordinary(root)[0]
    if endpoint: assert freezero<ordinary(root)[0]
    result="maximum" if endpoint else "zero" if freezero==ordinary(root)[0] else "strictly between"
    return result,ordinary(root)[0],freezero

def main():
    data=json.loads(Path(__file__).with_name("four.json").read_text(encoding="ascii"))
    for lam in (Q(1,3),Q(1,2),Q(59,100),Q(3,4)):
        hist=Counter()
        for row in data[:-1]:
            result,_,_=analyze(sum(1<<x for x in row["where"]),lam)
            hist[result]+=1
        print(f"p={(1+lam)/2} lambda={lam} PASS 222 ordinary/preview comparisons.", dict(sorted(hist.items())))
        v,a,f=analyze(sum(1<<x for x in range(8,16) if x.bit_count()%2==0),lam)
        assert a==Q(5,2)
        assert f==a-max(Q(0),2*((1+lam)/2)**3-1)/4
        print(f"  s AND PAR3: exact {a}, all previews free {f}, critical price {v}")
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertions enabled.")
    main()
