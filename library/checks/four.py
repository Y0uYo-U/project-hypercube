"""Check all 65536 four-bit functions up to cube and color symmetries.
The adjacent-gap LP certificates in four.json are untrusted inputs.
No dependency on the solver and no floating-point operations.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product,permutations
from pathlib import Path
import json

n=4
N=2**n
full=(1<<N)-1
strings = ["".join(w) for w in product("01*", repeat=n)]
def points(s):
    return [i for i in range(N) if all(x==y or x=="*" for x,y in zip(s,f"{i:04b}"))]
cells={s:points(s) for s in strings}
mask={s:sum(1<<i for i in cells[s]) for s in strings}
cost={s:len(cells[s])*(n-s.count("*")) for s in strings}
first = [[s for s in strings if j in cells[s]] for j in range(N)]

def minimum(scores):
    @cache
    def dp(S):
        if not S: return 0
        i=(S&-S).bit_length()-1
        return min(scores[s]+dp(S^mask[s]) for s in first[i] if s in scores and S&mask[s]==mask[s])
    return dp(full)

def orbit(A):
    result=set()
    for p in permutations(range(n)):
        b=[sum(((x>>j)&1)<<p[j] for j in range(n)) for x in A]
        for a in range(N):
            code=sum(1<<(x^a) for x in b)
            result.update((code,full^code))
    return result

def verify_bound(f,B):
    R=Q(B["price"])
    weight={(x,y):Q(t) for x,y,t in B["edges"]}
    pairs=[(x,y) for x in range(N) for y in range(N) if f[x] and not f[y]]
    assert set(weight)<=set(pairs) and min(weight.values())>=0
    def score(s):
        C=cells[s]
        cut=sum(w for (x,y),w in weight.items() if (x in C) != (y in C))
        marked=R*len(C)-2*sum(w for (x,y),w in weight.items() if x in C and y in C)
        return cost[s]-max(cut,marked)
    assert minimum({s:score(s) for s in cells})==0
    # Sum the marked partition inequalities with nonnegative multipliers.
    coeff={pair:0 for pair in pairs}
    total=marks=0
    for a,lines in B['tests']:
        a=Q(a)
        assert a>0
        part=[item[:-1] for item in lines]
        flags=[item[-1] for item in lines]
        assert set(flags)<={"+","-"}
        assert sorted(x for s in part for x in cells[s])==list(range(N))
        index={x:i for i,s in enumerate(part) for x in cells[s]}
        total+=a*sum(cost[s] for s in part)
        marks+=a*sum(len(cells[s]) for s,t in zip(part,flags) if t=="+")
        for x,y in pairs:
            i,j=index[x],index[y]
            coeff[x,y]+=a*(2*int(i!=j)-int(flags[i]=='+')-int(flags[j]=='+'))
    assert min(coeff.values())>=0 and marks>0 and total==R*marks
    return R,max(sum(v for e,v in weight.items() if i in e) for i in range(N))

def verify(data):
    A=data['where']; f=[x in A for x in range(N)]
    good=[s for s,C in cells.items() if len({f[x] for x in C})==1]
    sc=Q(minimum({s:cost[s] for s in good}),N)
    dual=list(map(Q,data['dual']))
    assert len(dual)==N and all(sum(dual[i] for i in cells[s])<=cost[s] for s in good)
    ell=sum(dual)/N
    if 'fractional' not in data:
        assert sc==ell
        return False
    sol={s:Q(w) for s,w in data['fractional'].items()}
    assert set(sol)<=set(good) and min(sol.values())>0
    assert all(sum(w for s,w in sol.items() if i in cells[s])==1 for i in range(N))
    assert sum(w*cost[s] for s,w in sol.items())==ell*N and ell<sc
    R,rmax=verify_bound(f,data['bound'])
    assert R<ell and rmax<=R+10
    print(f"ones={A} sc={sc} ell={ell} optimal excess={R} max degree={rmax}")
    return True

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertions enabled.")
    reps=json.loads(Path(__file__).with_name('four.json').read_text(encoding="ascii"))
    seen=set()
    gaps=0
    for r in reps[:-1]:
        o=orbit(r['where'])
        assert seen.isdisjoint(o)
        seen.update(o)
        gaps+=int(verify(r))
    assert seen==set(range(65536)) and len(reps)-1==222 and gaps==2
    print(f"PASS {len(seen)} functions, {len(reps)-1} disjoint orbits, {gaps} gap orbits")
    assert reps[-1]['where']==[1,5,6,9] and verify(reps[-1])
    print("PASS independent rational bounds for KSS Example 2.5 and both orbits")
