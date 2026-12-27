"""Exact independent test of the preview cost of s AND PAR_t.
No symmetry assumptions on the query order. The DP uses all reachable
assignments of the five states per bit. Python 3.10+, standard library.
"""
from fractions import Fraction as Q
from functools import cache

def optimum(t,p,k):
    # States: 0,1 confirmed, 2 untouched, 3,4 noisy zero and noisy one.
    @cache
    def rec(z):
        done=(z[0]==0 or
              (all(v<2 for v in z[1:]) and (z[0]==1 or sum(z[1:])%2==0)))
        if done: return sum(b<2 for b in z)+k*sum(b>=3 for b in z)
        a=[]
        for j,u in enumerate(z):
            if u<=1: continue
            def child(x): return rec(z[:j]+(x,)+z[j+1:])
            if u==2:
                a.append((child(3)+child(4))/2)
                a.append((child(0)+child(1))/2)
            else:
                a.append(p*child(u-3)+(1-p)*child(4-u))
        return min(a)
    value=rec((2,)*(1+t))
    rec.cache_clear()
    return value

def formula(t,p,k):
    gain=max(Q(0),(1-k)*(p**t-Q(1,2))-t*(1-p)*k)/2
    return 1+Q(t,2)-gain

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertions enabled.")
    for t in range(2,6):
        cases=set()
        for p in [Q(51,100),Q(7,10),Q(3,4),Q(159,200),Q(7,8),Q(99,100)]:
            delta=max(Q(0),p**t-Q(1,2))
            crit=delta/(delta+t*(1-p))
            for k in (Q(0),crit/2,crit,(crit+1)/2,Q(1),2*p-1):
                cases.add((p,k))
        for p,k in sorted(cases):
            actual=optimum(t,p,k)
            expected=formula(t,p,k)
            assert actual==expected,(t,p,k,actual,expected)
        print(f"PASS t={t}, {len(cases)} rational price/noise combinations")
