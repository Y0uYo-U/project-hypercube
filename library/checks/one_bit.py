"""KSS's second four-bit orbit. All checks are rational and independent
of the other verification files. See the one-bit correction in the local-witness draft."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import Counter
from functools import cache

A={0,1,7,8}
T={2,4,11,13,14}
U=range(16)
W=[(0,2,1),(0,4,2),(1,3,1),(1,5,1),(1,9,2),
   (7,3,1),(7,5,1),(7,6,2),(7,14,2),(7,15,2),
   (8,9,1),(8,10,1),(8,11,1),(8,12,2),(8,13,2)]
zero=['0011','0101','1001','1111','1**1','*01*','*10*','*1*0','**10']
full=['0001','0111','*000']

def verify():
    def change(x):
        a,b,c,d=map(int,f"{x:04b}")
        return 8*a+4*(1-d)+2*c+b
    assert {change(x) for x in U}==set(U)
    assert {change(x) for x in [1,5,6,9]}==A
    print("PASS KSS coordinate change")
    assert all(x in A and y not in A and a>0 for x,y,a in W)
    r=[sum(a for x,y,a in W if i in {x,y}) for i in U]
    assert sum(r)==44 and max(r)==8
    print("degrees",*r)
    counts=Counter();local=[0]*16
    scores={}; charge=0
    for a in product('01*',repeat=4):
        p=''.join(a)
        C={x for x in U if all(i==j or i=='*' for i,j in zip(a,format(x,'04b')))}
        mask=sum(1<<i for i in C)
        mono=(C<=A or C.isdisjoint(A))
        dim=p.count('*')
        price=(4-dim)*len(C)
        times=2*int(p in full)+int(p in zero)
        if times:
            assert mono
            for x in C:local[x]+=times
            charge+=price*times
        y=lambda x:4-4*int(x in T)-2*int(x==0)
        if mono: assert sum(map(y,C))<=price
        inside=sum(a for x,y,a in W if x in C and y in C)
        m=len(C&T)
        slack=2*inside+4*m+2*int(0 in C)-dim*len(C)-2*(m%2)
        assert slack>=0
        counts[dim,slack]+=1
        cut=sum(a for x,y,a in W if (x in C)!=(y in C))
        scores[mask]=(price-cut,price if mono else 10**6)
    assert local==[2]*16 and Q(charge,32)==Q(21,8)
    assert sum(map(y,U))==42
    print("PASS ell = 21/8 by matching bounds")
    print("PASS 81 faces, slack histogram",sorted(counts.items()))
    @cache
    def dp(mask):
        if mask==0:return 0,0
        vals=[(a+dp(mask^C)[0],b+dp(mask^C)[1])
              for C,(a,b) in scores.items() if C&(mask&-mask) and C&mask==C]
        return tuple(map(min,zip(*vals)))
    assert dp(65535)==(0,44)
    print("PASS minimum cut slack 0, sc = rho = 11/4")
    t=32768;C=43*t//16;c=C+1;L=1+21*t//8;D=max(r)
    q=Q(1025,1024)
    mu=sum(q**(43-16*a) for a in r)/16
    assert C>=4*D and 8*D**2<=C
    assert mu<=Q(2047,2048) and q**128<Q(5,4)
    # The first five binomial terms already exceed 8/3.
    assert sum(Q(comb(2048,j),2047**j) for j in range(5))>Q(8,3)
    assert t==16*2048 and 64+D*q**(16*D)<74
    error=74*Q(3,8)**16
    assert 88064*(1+error)<c and c==88065 and L==86017
    print("PASS moment, Taylor remainder and final rational prices")
    print("one mask, arity",4*t+1,"c",c,"maximum error",error,
          "sc lower",C,"ell",L,"ratio",Q(C,L))

def obstruction():
    # EXACTLY-ONE on four bits gives a strict gap between rho and sc.
    def label(i,x):
        if (x>>i)&1:return -1
        j=(i+1)%4
        if x==0 or x==(1<<j):return 0
        if x.bit_count()>=2 and x&(1<<j)==0:return 16
        if x.bit_count()==3:return 16
        return x
    for i in range(4):
        costs=0
        for x in U:
            C={y for y in U if label(i,x)==label(i,y)}
            diff=sum(1<<j for j in range(4) if any((x^y)&(1<<j) for y in C))
            assert len(C)==1<<diff.bit_count()
            costs+=4-diff.bit_count()
        assert costs==36
    assert all(sum(label(i,x)!=label(i,y) for i in range(4))>=3
               for x in U for y in U if x.bit_count()==1 and y.bit_count()!=1)
    print("PASS EX1_4 four partitions with cost 9/4, coverage at least 3")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertions enabled.")
    verify()
    obstruction()
