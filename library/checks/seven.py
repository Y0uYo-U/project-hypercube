"""A seven-bit partition, a locator dual, and bounded-width truncation.
Pure Python 3.10+. The all-depth argument is in the uniform-cube draft.
"""
from functools import cache
from itertools import combinations, product
from fractions import Fraction as Q
from collections import Counter
from math import log
from pathlib import Path
import re

N=7
ALL=range(7)
curve='011*1**'
def rotate(w,j):
    return w[-j:]+w[:-j]

patterns=[rotate(curve,t).translate(str.maketrans('01','10')) if b else rotate(curve,t)
          for t in ALL for b in (0,1)]
def match(x,y):
    return all(a=='*' or b=='*' or a==b for a,b in zip(x,y))
binary=[''.join(bits) for bits in product('01',repeat=N)]
singles=[x for x in binary if not any(match(c,x) for c in patterns)]
faces=patterns+singles
def keep(c):
    return tuple(i for i,t in enumerate(c) if t!='*')
cells={}
for c in faces:
    for x in binary:
        if match(c,x):
            assert x not in cells
            cells[x]=keep(c)

def check_gate():
    supports=[set(keep(w)) for w in patterns[::2]]
    assert all(len(u)==4 for u in supports)
    for x in ALL:
        assert sum(x in u for u in supports)==4
    for x,y in combinations(ALL,2):
        assert sum(x in u and y in u for u in supports)==2
    for x,y in combinations(patterns[::2],2):
        s=set(keep(x)) & set(keep(y))
        assert len(s)==2 and sum(x[i]==y[i] for i in s)==1
    assert len(singles)==16 and len(cells)==128
    assert Counter(map(len,cells.values()))=={4:112,7:16}
    s=Q(sum(map(len,cells.values())),128)
    assert s==Q(35,8)
    print('PASS seven supports, all signed intersections, 14 large cells and 16 singletons')
    print('singletons',' '.join(singles))
    print('s',s,'alpha',format(log(5.5,float(s)),'.14f'))
    assert s**231<Q(11,2)**200 and s**2311>Q(11,2)**2000
    # Smallest upper bound after a spill with four wide children.
    assert 4*16+3==67 and 70*(72+3-3)-67*(72+3)>s

def children(r,i):
    return tuple(r[:i]+b+r[i+1:] for b in '01')
def states():
    return map(''.join,product('01*',repeat=N))

def audit():
    # Independent characterization of a marked face: every possible fresh
    # query has at least a 1/4 chance of being outside the selected support.
    count=Counter()
    line=Counter()
    data={}
    choices=0
    for r in states():
        unknown=[i for i,x in enumerate(r) if x=='*']
        j=N-len(unknown)
        rem=[set(u)&set(unknown) for x,u in cells.items() if match(r,x)]
        assert len(rem)==2**(7-j)
        w=Q(sum(map(len,rem)),len(rem))
        loss={i:Q(sum(i not in v for v in rem),len(rem)) for i in unknown}
        terminal=any(not v for v in rem)
        mark=(j==4 and not terminal and all(x>=Q(1,4) for x in loss.values()))
        bonus=[Q(9,8),Q(6,8),Q(3,8),Q(1,8),Q(1,4) if mark else 0,0,0,0][j]
        lower=w+bonus
        assert 0<=lower<=Q(11,2)
        assert (lower==0)==terminal
        data[r]=(lower,loss,mark,terminal)
        count[j]+=1
        if j in (2,3):line[j,min(loss.values())]+=1
    @cache
    def solve(r):
        if data[r][3]:return Q(),Q(11,2)
        movecost,profits=[],[Q()]
        for i in data[r][1]:
            a,b=[solve(t) for t in children(r,i)]
            movecost.append(1+(a[0]+b[0])/2)
            profits.append((a[1]+b[1])/2-1)
        return min(movecost),max(profits)
    for r,(v,l,mark,done) in data.items():
        for i,q in l.items():
            a,b=(data[z] for z in children(r,i))
            assert v<=1+(a[0]+b[0])/2
            if len(l)==4 and q==0:
                assert (a[2] and b[3]) or (b[2] and a[3])
            choices+=1
        assert solve(r)[0]>=v
    assert len(data)==3**7 and choices==7*3**6
    assert solve('*'*7)==(Q(11,2),0)
    print('PASS all 2187 states and 5103 splits, exact 11/2, abstention net 0')
    print('minimum conditional probability of waste',sorted(line.items()))
    # Reconstruct the kernel witness, without treating it as a premise.
    packed=0
    diff=Counter()
    for j,r in enumerate(map(''.join,product('*01',repeat=N))):
        cost,gain=solve(r)
        assert cost+gain==Q(11,2)
        v=4*gain
        assert v.denominator==1 and 0<=v<=22
        packed|=int(v)<<(5*j)
        diff[cost-data[r][0]]+=1
    assert diff=={Q(0):2131,Q(1,8):56}
    src=Path(__file__).resolve().parents[1]/'Hypercube'/'SevenTable.lean'
    actual=int(re.search(r'0x[0-9a-f]+',src.read_text(encoding='utf-8')).group(),16)
    assert packed==actual
    print('PASS reconstructed 2187 base-32 digits of SevenTable.lean')
    print('Exact residual minus analytic lower bound:',sorted(diff.items()))

def obstruction():
    @cache
    def possible(r):
        return tuple(i for i,a in enumerate(faces) if match(r,a))
    @cache
    def opt(r,indicator):
        live=possible(r)
        if len(live)==1 or (indicator and len({i<14 for i in live})==1):
            return Q(),()
        m={i:1+sum(opt(t,indicator)[0] for t in children(r,i))/2
           for i,c in enumerate(r) if c=='*'}
        best=min(m.values())
        return best,tuple(i for i in m if m[i]==best)
    reached=set()
    def walk(r):
        if r in reached:return
        reached.add(r)
        for i in opt(r,False)[1]:
            for t in children(r,i):walk(t)
    start='*'*N
    walk(start)
    edges={possible(r) for r in reached if len(possible(r))==2}
    assert len(reached)==1557 and len(edges)==112
    assert all(a<14<=b for a,b in edges)
    assert all(r.count('*')==1 for r in reached if len(possible(r))==2)
    seen={0}
    for _ in faces:
        seen.update(j for pair in edges if seen.intersection(pair) for j in pair)
    assert seen==set(range(30))
    assert opt(start,False)[0]==Q(11,2) and opt(start,True)[0]==Q(21,4)
    print('PASS endpoint graph: 1557 reachable restrictions, 112 edges, connected')
    print('PASS singleton indicator optimum 21/4, every Boolean coloring saves >= 1/64')

def select(head,heavy):
    target=cells[head]
    if all(not heavy[i] for i in target):return target,False
    k=0
    for i in ALL:
        k+=heavy[i]
        if k==4:return tuple(range(i+1)),True
    return tuple(ALL),True

def spill():
    # For each of 4^7 joint head/status vectors, represent the proposed face
    # by a key. The size of each preimage must equal its full subcube size.
    sizes=Counter()
    for h in binary:
        for t in binary:
            heavy=[b=='1' for b in t]
            S,over=select(h,heavy)
            key=(tuple((i,h[i],t[i]) for i in S),over)
            sizes[key]+=1
            assert sum(16 if heavy[i] else 1 for i in S)<=67
            if not over:assert S==cells[h]
    for (key,over),mass in sizes.items():
        assert mass==4**(7-len(key))
    print('PASS 16384 head/status vectors,',len(sizes),'full preimages, width <= 67 units')

def moment():
    s=Q(35,8)
    assert 1/s+Q(9,8)*(1+1/s)**2/s**2<1
    assert Q(2)**3>7
    # Explicit parent widths and polynomial comparison.
    for h in range(1,16):
        C=h+1
        for j in range(h):
            a=C*(72+3*(h-j))*s**j
            b=C*(72+3*(h-j-1))*s**(j+1)
            assert 67*a+C*s**(j+1)<16*b
    print('PASS rational exponential-moment constants and budget recursion')

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    check_gate()
    audit()
    obstruction()
    spill()
    moment()
