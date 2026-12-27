"""Optional exact search in two small families, not a global upper bound.
Full cyclic orbits of compatible partial words, with uncovered singletons.
Run Python 3.10+, standard library. No claim of a complete search for n bits.
"""
from itertools import combinations
from functools import cache
from fractions import Fraction as Q
from math import gcd

def rot(a,i,n):
    return (a>>i)|((a&((1<<i)-1))<<(n-i))

def configs(n,k,anti):
    for rest in combinations(range(1,n),k-1):
        m=sum(1<<i for i in rest)+1
        v=[rot(m,i,n) for i in range(1,n)]
        if min(v)<m or any((m&x).bit_count() < (2 if anti else 1) for x in v):
            continue
        for a in range(1,1<<(k-1)):
            b=sum(1<<j for i,j in enumerate(rest) if a>>i&1)
            for i,u in enumerate(v,1):
                d=rot(b,i,n);w=u&m;t=(b^d)&w
                if t==0 or (anti and t==w) or (u==m and (d^m if d&1 else d)<b):
                    break
            else:
                yield m,b
                if not anti:yield m,b^m

def partner(a,b,n,anti):
    m,x=a;p,y=b
    for i in range(n):
        v=m&rot(p,i,n);u=(x^rot(y,i,n))&v
        if not u or (anti and u==v):return False
    return True

def fmt(a,n):
    m,b=a
    return ''.join('*' if not m>>i&1 else str((b>>i)&1) for i in range(n))

def orbit(L,n,anti):
    return [(rot(m,i,n),rot(b,i,n)) for m,a in L for b in
            ([a,a^m] if anti else [a]) for i in range(n)]

def score(cells,n):
    # The remaining compatible cells determine the useful queries: both
    # signs occur iff the bit is free in the restriction but fixed by at
    # least one compatible cell. Flip that bit to see the necessity.
    total=1<<n
    s=Q(n)-sum(Q(n-m.bit_count(),1<<m.bit_count()) for m,b in cells)
    z=total-sum(1<<(n-m.bit_count()) for m,b in cells)
    assert all((m&p)&(x^y) for (m,x),(p,y) in combinations(cells,2))
    L=cells+[(total-1,x) for x in range(total) if all(x&m!=b for m,b in cells)]
    assert z==len(L)-len(cells)
    part=[tuple(sum(1<<j for j,(m,b) in enumerate(L) if m>>i&1 and b>>i&1==a)
                for a in [0,1]) for i in range(n)]
    @cache
    def opt(S):
        if S&(S-1)==0:return 0
        best=n*total
        for A,B in part:
            if S&A and S&B:
                a=opt(S&~A)+opt(S&~B)
                assert a%2==0
                best=min(best,total+a//2)
        return best
    r=Q(opt((1<<len(L))-1),total)
    opt.cache_clear()
    return s,r

def cliques(T,n,anti):
    adj=[set() for _ in T]
    for i,j in combinations(range(len(T)),2):
        if partner(T[i],T[j],n,anti):adj[i].add(j)
    def find(J):
        for i in sorted(J):
            yield [T[i]]
            for t in find(J&adj[i]):yield [T[i]]+t
    yield from find(set(range(len(T))))

def reduced(L,n,anti):
    # Only identify transformations known to preserve location cost.
    def v(k,a,flip):
        m,b=a
        t=lambda z:sum(1<<((i*k)%n) for i in range(n) if z>>i&1)
        m,b=t(m),t(b^m if flip else b)
        return min((rot(m,i,n),rot(c,i,n)) for i in range(n)
                   for c in ([b,b^m] if anti else [b]))
    return min(tuple(sorted(v(k,a,f) for a in L))
               for f in ([0] if anti else [0,1]) for k in range(1,n) if gcd(k,n)==1)

def run(n,widths,anti,limit):
    T=[a for k in widths for a in configs(n,k,anti)]
    found=set()
    count=0
    for L in cliques(T,n,anti):
        total=sum(n*(2 if anti else 1)*(1<<(n-m.bit_count())) for m,b in L)
        if 100*total<(100-limit)*(1<<n):continue
        found.add(reduced(L,n,anti));count+=1
    pairs=set()
    for L in sorted(found):
        s,r=score(orbit(L,n,anti),n)
        if (r**200>s**231):
            pairs.add((str(s),str(r)))
            assert (s,r)==(Q(35,8),Q(11,2))
    print('n',n,'widths',widths,'paired',anti,'max leftover percent',limit,
          'candidates',count,'tested',len(found),'above 1.155',sorted(pairs))

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    for n in range(6,14):run(n,[4,5],False,21)
    for n in range(8,12):run(n,[5,6],True,36)
