"""Independent direct DP for the four-price comparison game.
No hypothesis about optimal first moves is used in this check.
Raw truth tables store f(x) in bit x. Coordinates start with the low bit.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
from math import ceil

def verify(a,c,B,d,delta):
    M=B*max(1,c)
    T=4*M
    theta=T/(1+2*T)
    l,u=1-delta,1+delta
    fee=(1-2*theta)*delta
    assert 0<delta<min(Q(1,2),B-1) and 0<d*B<Q(1,2)
    n=5
    # 0,1 known; 2,3,4,5 prices l,1,u,B.
    price=[0,0,l,Q(1),u,B]
    @cache
    def mono(r):
        known=sum(1<<i for i,y in enumerate(r) if y<2)
        value=sum(1<<i for i,y in enumerate(r) if y==1)
        return len(set(a>>j&1 for j in range(1<<n) if j&known==value))==1
    def setp(r,i,b):
        return r[:i]+(b,)+r[i+1:]
    @cache
    def game(r):
        if mono(r):return Q(0)
        best=B*c
        for i,y in enumerate(r):
            if y<2:continue
            def at(b):return game(setp(r,i,b))
            free=(at(0)+at(1))/2
            x=price[y]
            best=min(best,x+free)
            if y!=5:
                best=min(best,x*(1-d*B)+d*x*at(5)+(1-d*x)*free)
            if y==3:
                best=min(best,fee+theta*at(4)+(1-theta)*at(2))
        return best
    optimum=game((3,)*n)
    assert optimum==c,(hex(a),c,B,delta,d,optimum,float(optimum-c))
    rows=0
    for i in range(n):
        for t in product(range(6),repeat=n-1):
            row=[game(t[:i]+(s,)+t[i:]) for s in range(6)]
            v=[(row[0]+row[1])/2]+row[2:]
            pp=[0,l,1,u,B]
            s=[(b-a)/(y-x) for a,b,x,y in zip(v,v[1:],pp,pp[1:])]
            assert 1>=s[0]>=s[1]>=s[2]>=s[3]>=0
            D=B+v[0]-v[4]
            assert 1-s[0]>=d*D and T*(s[1]-s[2])<=1-s[1]
            rows+=1
    assert rows==n*6**(n-1) and game.cache_info().currsize==6**n
    b=min(l,1-l,u-1,B-u)/4
    fmin=min(fee,Q(1,4))
    k0=ceil(max(B*c/(l-b)+1,B*c*2**(n-1)/l,M/b+1,M**2/(4*b*(B-u)*d*fmin)))
    print(f'{a:08x} price={B} value={optimum} states={6**n} curves={rows} k0<={k0}',flush=True)
    return k0

def main():
    path=Path(__file__).resolve().parents[1]/'expected'/'boundary.txt'
    k=[]
    for line in path.read_text(encoding='utf-8').splitlines():
        if not line.startswith('stable '):continue
        tokens=line.split()
        k.append(verify(int(tokens[1],16),Q(tokens[2][2:]),Q(tokens[4][2:]),Q(1,256),Q(1,256)))
    assert len(k)==12
    print('PASS 12 exact games and all 77760 slope checks. Common sufficient k0',max(k))

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    main()
