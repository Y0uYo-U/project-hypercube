"""Second implementation for the 20 exceptional five-bit representatives.

Use point sets and *totals* over unlabelled leaves. Read only the 20 hex
tables, recompute their orbits, and count all orbits separately by Burnside.
This does not repeat the large classification pass for the other classes.
"""
from fractions import Fraction as Q
from itertools import permutations,combinations
from pathlib import Path
from functools import cache
from collections import Counter

bits=range(5)
allpts=(1<<32)-1
ones=tuple(sum(1<<x for x in range(32) if x>>i&1) for i in bits)

def symmetries():
    for perm in permutations(bits):
        basis=[1<<i for i in perm]
        rows=[sum(v for i,v in enumerate(basis) if x>>i&1) for x in range(32)]
        for s in range(32):
            yield tuple(x^s for x in rows)

def orbit_check(reps):
    orbits={a:set() for a in reps}
    total=0
    for g in symmetries():
        remaining=set(range(32))
        cycles=0
        odd=False
        while remaining:
            i=min(remaining)
            length=0
            cycles+=1
            while i in remaining:
                remaining.remove(i)
                length+=1
                i=g[i]
            odd|=bool(length%2)
        total+=(1<<cycles)*(1 if odd else 2)
        for f,s in orbits.items():
            y=sum(1<<g[x] for x in range(32) if f>>x&1)
            s.update([y,y^allpts])
    assert total==7680*616126
    seen=set()
    for a,s in orbits.items():
        assert a==min(s,key=lambda v:(v&65535,v>>16))
        assert s.isdisjoint(seen)
        seen.update(s)
    assert len(seen)==76800
    print('PASS Burnside 616126 classes, 20 disjoint exceptional orbits of total size',len(seen))
    return {a:len(s) for a,s in orbits.items()}

@cache
def splits(p):
    return {i:(p&z,p&~z) for i,z in enumerate(ones) if p&z and p&~z}

def subsets(indices):
    for n in range(len(indices)+1):
        for sub in combinations(sorted(indices),n):
            yield frozenset(sub)

def analyse(f,prices_only=False):
    # Coordinates fixed at a previous step cannot be queried again. A single
    # price vector can therefore be used on every subface of the initial face.
    @cache
    def best(p,S=frozenset(),price=1,cap=None):
        if p&f in (0,p):return 0,{}
        n=p.bit_count()
        candidates={}
        for i,children in splits(p).items():
            fee=price if i in S else 1
            candidates[i]=n*fee+sum(best(q,S,price,cap)[0] for q in children)
        v=min(candidates.values())
        return (min(v,n*cap) if cap is not None else v),candidates
    def a(p):return Q(best(p)[0],p.bit_count())
    c=a(allpts)
    abandon=Q(best(allpts,cap=c)[0],32)
    assert abandon<c
    if prices_only:return c,abandon
    # Union all optimal labelled paths. Each tuple retains only the set
    # queried, since here we need the intersection over *all* paths.
    opts={}
    @cache
    def paths(p):
        v,cands=best(p)
        opts[p]={i for i in cands if cands[i]==v}
        if not v:return {frozenset()}
        return {s|{i} for i in opts[p] for child in splits(p)[i] for s in paths(child)}
    paths(allpts)
    R=max(map(a,opts))
    assert R>c
    pairs=[]
    for p,I in opts.items():
        assert set(bits).intersection(*paths(p))==I
        assert len(I)<c
        for S in subsets(I):
            pairs.append((p,S))
    pivot=max((a(p)-len(S))/(c-len(S)) for p,S in pairs)
    assert pivot>1
    ties=[]
    for p,S in pairs:
        total,first=best(p,S,pivot)
        assert total==p.bit_count()*(a(p)+(pivot-1)*len(S))
        ties.extend((p,S,i) for i,w in first.items() if i not in opts[p] and w==total)
    if ties:
        assert pivot==2
        assert all(any(i not in path for path in paths(p)) for p,S,i in ties)
        return 'border',c,abandon,R,pivot
    b=pivot+Q(1,30)
    for p,S in pairs:
        total,first=best(p,S,b,b*c)
        assert Q(total,p.bit_count())==a(p)+(b-1)*len(S)<b*c
        assert opts[p]=={i for i,w in first.items() if w==total}
    return 'stable',c,abandon,R,b

def main():
    folder=Path(__file__).resolve().parents[1]/'expected'
    source=(folder/'self5.txt').read_text(encoding='ascii').splitlines()
    fields={int(r[1],16):tuple(map(int,r[2:])) for r in map(str.split,source)
            if r[:1]==['remaining'] and r[1]!='by'}
    assert len(fields)==20
    orbits=orbit_check(fields)
    check=(folder/'boundary.txt').read_text(encoding='ascii').splitlines()
    recorded={int(s[1],16):(s[0],Q(s[4][2:])) for s in map(str.split,check)
              if s[:1] in (['border'],['stable'])}
    assert set(recorded)==set(fields)
    c0,v0=analyse(0x97000000,prices_only=True)
    assert (c0,v0)==(Q(35,16),Q(131,64)) and (32*v0).denominator!=1
    print('Precision control 97000000 ordinary 35/16, with abandonment 131/64')
    ct=Counter()
    raw=Counter()
    for f,row in sorted(fields.items()):
        result,c,o,R,b=analyse(f)
        assert (c,o,R)==tuple(Q(k,1024) for k in row[:3])
        assert row[-1]==orbits[f] and recorded[f]==(result,b)
        ct[result]+=1
        raw[result]+=orbits[f]
        print(f'{f:08x} {result} {orbits[f]} {c} {o} {R} {b}')
    assert ct==dict(border=8,stable=12)
    assert sum(raw.values())==76800
    print('PASS 12 stable and 8 border, raw counts',raw['stable'],raw['border'])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    main()
