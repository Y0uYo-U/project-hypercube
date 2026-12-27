"""Reproducible checks for the renewal construction, without a solver or random search.
Little-endian word order: the least significant bit is the next head.
The sixteen exceptional inputs to the seven-way gate use all seven words.
"""
from itertools import product
from functools import cache
from fractions import Fraction as Q
from random import Random
from collections import Counter
from math import prod

def patterns(n):
    if n==4:
        return '*000 *111 0*01 1*10 01*0 10*1 001* 110*'.split()
    assert n==7
    p='011*1**'
    rows=[p[i:]+p[:i] for i in range(n)]
    return rows+[r.translate(str.maketrans('01','10')) for r in rows]

def split_table(n):
    out={}
    for z in product(range(2),repeat=n):
        good=[r for r in patterns(n) if all(a=='*' or int(a)==b for a,b in zip(r,z))]
        assert len(good)<=1 and (n==7 or good)
        r=good[0] if good else ''.join(map(str,z))
        out[z]=tuple(i for i in range(n) if r[i]!='*')
    assert Counter(map(len,out.values()))==({3:16} if n==4 else {4:112,7:16})
    return out

G={m:split_table(m) for m in [4,7]}

def rank(rows):
    basis={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i not in basis:
                basis[i]=v
                break
            v^=basis[i]
    return len(basis)

def extra(z,u,v,k):
    assert v>>u==0 and 0<=z<1<<(u-k+1)
    return sum((((z<<a)&v).bit_count()&1)<<a for a in range(k))

def linear():
    for b in range(1,7):
        u,k=4*b+4,b+5
        assert u+k==5*(b+1)+4 and k+3*b-1==u
        assert (7**b-1).bit_length()<=3*b
        for z in range(1,1<<(3*b)):
            assert rank(z<<a for a in range(k))==k
        # Direct multiplication using the independently built binary map.
        if b<=3:
            for z in range(7**b):
                for j in range(u):
                    assert extra(z,u,1<<j,k)==sum((1<<a) for a in range(k)
                                                     if (1<<j)&(z<<a))
    print('PASS rank for every nonzero 3b-bit difference at b=1..6,',
          sum((1<<(3*b))-1 for b in range(1,7)),'differences')

def short(n):
    r=Q(7 if n==4 else 11,2)
    @cache
    def walk(z):
        free=[i for i,j in enumerate(z) if j<0]
        count=0
        one=set()
        loc=False
        for v in product(range(2),repeat=len(free)):
            a=list(z)
            for i,x in zip(free,v):
                a[i]=x
            unseen=tuple(sorted(set(G[n][tuple(a)])&set(free)))
            if len(unseen)<=1: count+=1
            if not unseen: loc=True
            if len(unseen)==1: one.add(unseen[0])
        assert len(one)<=1 and (not loc or (not one and count==2**len(free)))
        return loc,Q(count,2**len(free))

    # Maximum reward of locating with abstention, less the probe fee.
    @cache
    def p(z):
        if walk(z)[0]: return Q(1)
        return max([Q()]+[sum(p(z[:i]+(t,)+z[i+1:]) for t in (0,1))/2-1/r
                          for i,x in enumerate(z) if x<0])
    assert p((-1,)*n)==0
    marked=tight=steps=0
    for z in product((-1,0,1),repeat=n):
        loc,small=walk(z)
        assert small<=p(z)+1/r
        if small==p(z)+1/r:tight+=1
        for a,b in product((0,1),repeat=2):
            lift=p(z)+(a+b)/r
            assert lift>=(small if a+b else 0)
            marked+=1
            for i,x in enumerate(z):
                if x<0:
                    after=sum(p(z[:i]+(t,)+z[i+1:]) for t in (0,1))/2+(a+b)/r
                    assert after<=lift+1/r
                    steps+=1
            steps+=2-a-b
    print('PASS',n,'branches,',marked,'partial states with masks,',steps,
          'moves,',tight,'unmasked tight inequalities for short cells')

def sumxor(seq):
    a=0
    for v in seq:a^=v
    return a

def plan(h):
    b=1
    result=[]
    while b<=h:
        result.append(b)
        h-=b
        b+=1
    return result,h

def counts(n,h):
    stages,t=plan(h)
    s=Q(3) if n==4 else Q(35,8)
    words=prod(n**b+2 for b in stages)*n**t
    ew=prod((s**b+2 for b in stages),start=Q(1))*s**t
    return words,ew

def direct(n,h,x):
    """Returns the output word and selected word positions before trimming."""
    plan1,tail=plan(h)
    rows=[(z,1<<i) for i,z in enumerate(x)]
    for b,extend in [(b,True) for b in plan1]+([(tail,False)] if tail else []):
        w=5*b+4
        new=[]
        m=n**b
        size=m+2*int(extend)
        assert len(rows)%size==0
        for off in range(0,len(rows),size):
            batch=rows[off:off+m]
            if extend: assert max(v[0] for v in batch)>>w==0
            a=[(v,1<<i) for i,(v,_) in enumerate(batch)]
            for _ in range(b):
                group=[]
                for j in range(0,len(a),n):
                    low=a[j:j+n]
                    choice=G[n][tuple(v&1 for v,_ in low)]
                    group.append((sumxor(low[i][0]>>1 for i in choice),
                                  sum(low[i][1] for i in choice)))
                a=group
            (v,keep),=a
            selected=[z for z in range(m) if (keep>>z)&1]
            u=w-b
            which=sum(batch[i][1] for i in selected)
            assert v==sumxor(batch[i][0]>>b for i in selected)
            if extend:
                A,B=rows[off+m:off+m+2]
                k=b+5
                payload=sumxor(extra(i,u,batch[i][0]>>b,k) for i in selected)
                v=(v^(A[0]%2**u))|((payload^(B[0]%2**k))<<u)
                which+=A[1]+B[1]
            new.append((v,which))
        rows=new
    (v,keep),=rows
    return v,keep

def recursive(n,h,x):
    """Direct depth-first evaluation with auxiliary sums propagated locally."""
    stages,t=plan(h)
    record=stages+([t] if t else [])
    def run(j,off):
        if not j:return x[off],{off},off+1
        b=record[j-1]
        complete=j<=len(stages)
        u=4*b+4
        k=b+5
        def below(level,pos,start):
            if not level:
                v,p,end=run(j-1,start)
                z=sum((((v>>(b+i))&pos).bit_count()&1)<<i for i in range(k))
                return v,z,p,end
            children=[]
            end=start
            for i in range(n):
                child=below(level-1,n*pos+i,end)
                end=child[-1]
                children.append(child)
            keep=G[n][tuple(v%2 for v,_,_,_ in children)]
            return (sumxor(children[i][0]//2 for i in keep),
                    sumxor(children[i][1] for i in keep),
                    set().union(*(children[i][2] for i in keep)),end)
        v,z,p,end=below(b,0,off)
        if complete:
            a,p1,end=run(j-1,end)
            c,p2,end=run(j-1,end)
            v=(v^(a&(2**u-1)))+2**u*(z^(c&(2**k-1)))
            p=p|p1|p2
        return v,p,end
    v,p,end=run(len(record),0)
    assert end==len(x)
    return v,sum(1<<i for i in p)

def examples(n):
    rng=Random(610007+n)
    trials=0
    for h in range(6):
        words,ew=counts(n,h)
        for _ in range(1 if h>=5 else (4 if h>=3 else 15)):
            x=[rng.randrange(512) for i in range(words)]
            v,p=direct(n,h,x)
            assert recursive(n,h,x)==(v,p)
            if n==4: assert p.bit_count()==ew
            y=[v if (p>>i)&1 else rng.randrange(512) for i,v in enumerate(x)]
            assert direct(n,h,y)==(v,p)
            trials+=1
    print('PASS two evaluators and changes off the selected cell, n =',n,
          'heights 0..5,',trials,'cases. h = 5 has',words,'words')

def caps():
    s=Q(35,8)
    # Use a rational bound at z=1 for the exponential moment step.
    assert 1/s+Q(9,8)*(1+1/s)**2/s**2<1
    # e^3 > 16 by the first five terms.
    assert 1+3+Q(9,2)+Q(27,6)+Q(81,24)>16
    assert Q(9,8)/(1-Q(9,16))*(Q(1,2)**70)<Q(1,12)
    for h in range(0,241):
        stages,_=plan(h)
        tail={b*(b+1)//2:b for b in stages}
        C=[Q(9)]
        T=[Q(9)*(72+3*h)]
        mu=[Q(9)]
        for j in range(1,h+1):
            b=tail.get(j,0)
            C.append(C[-1]*(1+2*(b+1)/s**b if b else 1))
            T.append(C[-1]*(72+3*(h-j))*s**j)
            mu.append(mu[-1]*s+(2*mu[j-b] if b else 0))
            assert 67*T[j-1]+(32*T[j-b] if b else 0)<=16*T[j]
            assert mu[j]*(72+3*(h-j))<=T[-1]
        assert mu[-1]==9*counts(7,h)[1]
        n=9*counts(7,h)[0]+1
        D=min(n,(16*T[-1]).__ceil__()+1)
        assert D**2>=n and D>=s**h
    print('PASS branching moment constants, spill and cap recurrences through h = 240')

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    linear()
    for n in [4,7]:
        short(n)
        examples(n)
    caps()
