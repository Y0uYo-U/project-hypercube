"""Explicit word construction and independent finite checks. Python 3.10+.

Run without arguments for the verification. For an example on h=1 use
    python words.py 1 00 10 11 01
Heads are on the left. Indices for the certificate are zero-based.
"""
from collections import Counter
from functools import cache
from itertools import product
from fractions import Fraction as Q
from math import log
import random
import sys

FOUR = "*000 *111 0*01 1*10 01*0 10*1 001* 110*".split()
# Filmus et al., arXiv:2212.14685v4, Lemma 2.51.
SIX = ("0000** 001**1 01*01* 01**00 0*01*1 0**110 *010*0 *0*100 "
       "1101** 111**0 10*11* 10**01 1*00*0 1**011 *111*1 *1*001").split()


def compatible(cell, z):
    return all(c == '*' or v == '-' or c == v for c, v in zip(cell,z))


def gate(words):
    head = ''.join(w[0] if w else '-' for w in words)
    options = [c for c in FOUR if compatible(c,head)]
    if len(options) != 1:
        return None, ()
    c, = options
    used = tuple(i for i in range(4) if c[i] != '*')
    assert all(words[i] is not None for i in used)
    tail = ''.join(str(sum(int(words[i][j]) for i in used) % 2)
                   for j in range(1,len(words[used[0]])))
    return tail, used


def evaluate(h, words):
    if h<0 or len(words)!=4**h or any(len(w)!=h+1 or set(w)-set("01") for w in words):
        raise ValueError("Need precisely 4^h binary words of length h+1.")
    nodes = [(w,(i,)) for i,w in enumerate(words)]
    for _ in range(h):
        dst = []
        for offset in range(0,len(nodes),4):
            children = nodes[offset:offset+4]
            w, ids = gate([v[0] for v in children])
            dst.append((w,tuple(j for i in ids for j in children[i][1])))
        nodes = dst
    out, fixed = nodes[0]
    assert len(fixed)==len(set(fixed))==3**h and len(out)==1
    return out, fixed


def locator(cells, target):
    """Check exact locator cost and net reward with voluntary failure."""
    n = len(cells[0])
    d, = {n-c.count('*') for c in cells}
    stats = Counter()
    @cache
    def opt(r):
        possible = [c for c in cells if compatible(c,r)]
        assert possible
        if '-' not in r:
            assert len(possible)==1
        terminal = len(possible)==1
        if terminal:
            assert all(c=='*' or b==c for c,b in zip(possible[0],r))
        j = n-r.count('-')
        score = 7 if terminal else min(2*j,5)
        price, profit = (Q(0),target) if terminal else (Q(n),Q(0))
        for i,t in enumerate(r):
            if t!='-': continue
            a,b = [opt(r[:i]+(s,)+r[i+1:]) for s in "01"]
            stats['moves'] += 1
            if cells==FOUR: assert a[2]+b[2] <= 2*(score+2)
            price = min(price,1+(a[0]+b[0])/2)
            profit = max(profit,(a[1]+b[1])/2-1)
        return price,profit,score
    exact,net,_ = opt(('-',)*n)
    assert opt.cache_info().currsize==3**n
    assert stats['moves']==n*3**(n-1)
    assert exact==target and net==0
    print(f"PASS locator n={n}, d={d}, a={exact}, net={net}, "
          f"log_d(a)={log(float(exact),d):.10f}, {stats['moves']} moves")


def reveal(m):
    """Check the one-word reveal property by integer multiplicities."""
    alphabet = tuple(format(i,f'0{m}b') for i in range(1<<m))
    nodes = moves = 0
    for r in product((None,)+alphabet, repeat=4):
        initial, _ = gate(r)
        nodes += 1
        for i,t in enumerate(r):
            if t is not None: continue
            outputs = Counter(gate(r[:i]+(s,)+r[i+1:])[0] for s in alphabet)
            moves += 1
            if initial is not None:
                assert outputs==Counter({initial:len(alphabet)})
            else:
                outputs.pop(None,None)
                assert not outputs or (len(outputs)==2**(m-1) and len(set(outputs.values()))==1)
    print(f"PASS emit width {m}, {nodes} restrictions, {moves} one-word moves")


def check():
    locator(FOUR,Q(7,2))
    locator(SIX,Q(9,2))
    for m in (2,3):
        reveal(m)
    counter = Counter()
    for words in product(('00','01','10','11'), repeat=4):
        val, fixed = evaluate(1,words)
        counter[val] += 1
        for i in set(range(4))-set(fixed):
            for v in ('00','01','10','11'):
                assert evaluate(1,words[:i]+(v,)+words[i+1:])==(val,fixed)
    assert counter=={'0':128,'1':128}
    print("PASS h=1 all 256 inputs, balance and every compatible completion")
    rng = random.Random(2917)
    for h in range(7):
        for _ in range(12):
            def sample():
                return format(rng.randrange(2**(h+1)),f'0{h+1}b')
            words = [sample() for _ in range(4**h)]
            val,fixed = evaluate(h,words)
            active = set(fixed)
            new = [w if i in active else sample() for i,w in enumerate(words)]
            assert evaluate(h,new)==(val,fixed)
    assert Q(12003,4000)**57 <= Q(7,2)**50
    print("PASS 84 seeded stability trials h=0..6, integer exponent comparison")


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertions enabled.")
    if len(sys.argv)==1:
        check()
    else:
        val,fix=evaluate(int(sys.argv[1]),sys.argv[2:])
        print("root value",val,"fixed leaves",fix)
