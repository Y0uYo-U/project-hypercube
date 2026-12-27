"""Finish the twenty five-bit cases in self5.txt with rational DP.
Positive: strict robustness under marked prices and a ceiling.
Negative: a fresh optional first move at the limiting marked price.
See the classification appendix. All bits here are indexed from the most significant.
"""
from fractions import Fraction as Q
from pathlib import Path
from functools import cache
from collections import Counter
from itertools import product

def flip(r,i,b):
    return r[:i]+(b,)+r[i+1:]

def indices(r):
    return [i for i,x in enumerate(r) if x==2]

def subs(t):
    x=t
    while True:
        yield x
        if not x:return
        x=t&(x-1)

def mark(r,t=0):
    return ''.join('01*'[v] if not (t>>i&1) else 'H' for i,v in enumerate(r))

def analyze(mask,n=5):
    root=(2,)*n
    @cache
    def mono(r):
        if 2 not in r:
            return mask>>sum(x<<(n-i-1) for i,x in enumerate(r))&1
        i=r.index(2)
        a,b=[mono(flip(r,i,v)) for v in (0,1)]
        return a if a==b else None
    def half(r,i,F,*args):
        return Q(F(flip(r,i,0),*args)+F(flip(r,i,1),*args),2)
    @cache
    def base(r):
        if mono(r)!=None: return Q(),()
        ds={i:1+half(r,i,val) for i in indices(r)}
        m=min(ds.values())
        return m,tuple(i for i,v in ds.items() if v==m)
    def val(r):return base(r)[0]
    def opts(r):return base(r)[1]
    @cache
    def minimum_use(r,j):
        return min((1 if i==j else half(r,i,minimum_use,j) for i in opts(r)),default=0)
    c=val(root)
    @cache
    def abandon(r):
        if not val(r):return Q()
        return min([c]+[1+half(r,i,abandon) for i in indices(r)])
    assert abandon(root)<c
    seen=set()
    def visit(r):
        if r in seen:return
        seen.add(r)
        for i in opts(r):
            for b in (0,1):visit(flip(r,i,b))
    visit(root)
    normal=sorted(seen)
    R=max(map(val,normal))
    if n==6:
        assert mask==0x0fff00000b198d52
        assert c==R==Q(121,32) and abandon(root)==Q(241,64)
        assert opts(root)==(1,)
        assert [z for z in normal if val(z)==c]==[root]
        q,r,i=min((minimum_use(r,i),r,i) for r in normal for i in opts(r))
        assert q==Q(1,4) and mark(r)=='*110**'
        @cache
        def one_look(u):
            return min([(1-q)*c+q*val(u),val(u)]+
                       [1+half(u,i,one_look) for i in indices(u)])
        assert val(r)==Q(7,4)
        assert one_look(root)==c
        assert 1+half(root,0,one_look)==Q(969,256)>c
        @cache
        def charge(u,p):
            return min([val(u),c+p*(val(u)-c)]+
                       [1+half(u,i,charge,p) for i in indices(u)])
        assert charge(root,Q(1,5))==c
        assert charge(root,Q(1,6))==Q(1451,384)<c
        print('PASS six-bit root sole reachable state at c. V(1/5)=121/32, V(1/6)=1451/384.')
        print(f'PASS six-bit example {mask:016x}, c=R={c}, abandon={abandon(root)}, '
              f'q={q} at {mark(r)}, one-look={one_look(root)}')
        return
    assert R>c
    def must(r):
        m=sum(1<<i for i in opts(r))
        assert m==sum(1<<i for i in indices(r) if minimum_use(r,i)==1)
        return m
    pairs=[(r,t) for r in normal for t in subs(must(r))]
    for r,t in pairs:
        assert t.bit_count()<c
        for i in opts(r):
            for z in (0,1):
                assert t&~(1<<i)&~must(flip(r,i,z))==0
    B,u,A=max(((val(r)-t.bit_count())/(c-t.bit_count()),r,t) for r,t in pairs)
    assert B>1
    @cache
    def W(r,t,b,cap):
        if not val(r):return Q()
        prices=[ask(r,t,i,b,cap) for i in indices(r)]
        if cap:prices.append(c*b)
        return min(prices)
    def ask(r,t,i,b,cap):
        return (b if t>>i&1 else Q(1))+half(r,i,W,t&~(1<<i),b,cap)
    def line(r,t,b):
        return val(r)+(b-1)*t.bit_count()
    for r,t in pairs:
        assert W(r,t,B,False)==line(r,t,B)
        for i in indices(r):
            if i in opts(r):continue
            if ask(r,t,i,B,False)==line(r,t,B):
                q=minimum_use(r,i)
                assert q<1 and not (t>>i&1)
                return 'border',c,abandon(root),R,B,('inflate='+mark(u,A)+
                    ' decision='+mark(r,t)+' new='+str(i)+' q='+str(q))
    b=B+Q(1,30)
    slack=[]
    for r,t in pairs:
        expected=line(r,t,b)
        assert W(r,t,b,True)==expected
        slack.append(b*c-expected)
        for i in indices(r):
            cost=ask(r,t,i,b,True)
            if i in opts(r): assert cost==expected
            else:slack.append(cost-expected)
    assert min(slack)>0
    return 'stable',c,abandon(root),R,b,'pairs=%s minSlack=%s'%(len(pairs),min(slack))

def main():
    counts,raw=Counter(),Counter()
    seen=set()
    for line in (Path(__file__).resolve().parents[1]/'expected'/'self5.txt').read_text(encoding='utf-8').splitlines():
        fields=line.split()
        if fields[0]!='remaining' or fields[1]=='by':continue
        f=int(fields[1],16)
        assert f not in seen
        seen.add(f)
        ct,c,ab,r,b,data=analyze(f)
        assert (c,ab,r)==tuple(Q(int(z),1024) for z in fields[2:5])
        counts[ct]+=1
        raw[ct]+=int(fields[-1])
        print(f'{ct} {f:08x} a={c} R={r} B={b} {data}')
    assert counts=={'border':8,'stable':12} and sum(raw.values())==76800
    assert 615353+744+9+sum(counts.values())==616126
    yes=4291985496+raw['stable']
    no=2898400+6600+raw['border']
    assert yes+no==2**32
    print('PASS unfinished cases',dict(counts),dict(raw))
    print('PASS all 5-bit classes: yes',615353+counts['stable'],'no',744+9+counts['border'])
    print('PASS all 5-bit tables:  yes',yes,'no',no)
    analyze(0x0fff00000b198d52,6)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    main()
