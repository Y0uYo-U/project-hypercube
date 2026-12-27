"""A completely rational certificate for the sc/local-witness gap.
No SDP, floating-point arithmetic or import from the original programs.
See the direct equalization construction. Coordinates are read from most significant to least.
"""
from itertools import product
from collections import Counter
from fractions import Fraction as Q
from functools import cache

U=range(16)
A={1,7,8}
T={2,4,11,13,14}
W=[(1,0,1),(1,3,2),(1,5,2),(1,9,1),
   (7,3,1),(7,5,1),(7,6,4),(7,15,2),
   (8,0,1),(8,4,1),(8,9,1),(8,10,4),(8,12,1),(8,13,1)]
zero=['0000','0011','0101','0110','0**0','11**','1*1*','*01*','*10*']
full=['0001','0111','1000','1001']
def points(p):
    return frozenset(x for x in U if all(a=='*' or a==b for a,b in zip(p,format(x,'04b'))))
def dim(p):
    return p.count('*')
def verify():
    assert all(x in A and y not in A and a>0 for x,y,a in W)
    assert len({(x,y) for x,y,a in W})==len(W)
    r=[sum(a for x,y,a in W if i in {x,y}) for i in U]
    assert sum(r)==46 and max(r)==9
    print('degrees',*r)
    print('PASS mean degree',Q(sum(r),16))
    forms=[''.join(p) for p in product('01*',repeat=4)]
    assert len(forms)==81
    for x in U:
        assert sum(1 for p in zero if x in points(p))+2*sum(1 for p in full if x in points(p))==2
    for p in zero+full:
        assert len({x in A for x in points(p)})==1
    local=sum((4-dim(p))*len(points(p))*Q(1 if p in zero else 2,32) for p in zero+full)
    assert local==Q(11,4)
    print('PASS fractional witness',local)
    cases=Counter()
    scores={}
    for p in forms:
        C=points(p)
        m=len(C&T)
        internal=sum(a for x,y,a in W if x in C and y in C)
        slack=2*internal+4*m-dim(p)*len(C)-2*(m%2)
        assert slack>=0,(p,C,slack)
        cases[dim(p),slack]+=1
        # A separate exhaustive DP below uses only the original cut test.
        mask=sum(1<<x for x in C)
        crossing=sum(a for x,y,a in W if (x in C)!=(y in C))
        scores[mask]=((4-dim(p))*len(C)-crossing, int(len({x in A for x in C})==1),
                      (4-dim(p))*len(C))
    print('PASS 81 signed face inequalities, (dimension,slack) counts',sorted(cases.items()))
    @cache
    def exact(S):
        if not S:return 0,0,1
        first=S&-S
        plans=[]
        for mask,(cut,mono,cost) in scores.items():
            if mask&first and (mask&S)==mask:
                a,b,n=exact(S^mask)
                plans.append((a+cut,b+cost if mono else 10**6,n))
        return min(a for a,b,n in plans),min(b for a,b,n in plans),sum(n for a,b,n in plans)
    a,b,n=exact((1<<16)-1)
    assert a==0 and b==46
    print('PASS independent disjoint-cover recurrence, partitions',n,'min cut slack',a,'exact sc',Q(b,16))
    t=17*4096
    k=7*t
    c=Q(157,16)*t
    v=Q(49,5)*t
    l=k+local*t
    q=Q(2049,2048)
    m=sum(q**(45-16*y) for y in r)/16
    assert m<Q(4095,4096)<Q(4096,4097)
    # (4097/4096)^4096 >= 2 by Bernoulli. No enormous powers needed.
    assert 1+(Q(4097,4096)-1)*4096==2
    assert 128*Q(1,2)**17==Q(1,1024)
    assert c>=max(r)*t and c-k==Q(45,16)*t
    assert v*(1+Q(1,1024))<c and v/l==Q(196,195)
    print('PASS rational moment, clipping allowance and exact multiplier')
    print('replicas',t,'mask',k,'arity',4*t+k,'pair mass',c,'lower',v,'upper',l,'ratio',v/l)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    verify()
