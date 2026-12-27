"""An independent, exact adversarial check of the capped composition lemma.

Run with Python 3.10+, stdlib only. The solver receives notifications and is
allowed to stop as soon as the outer edge is known. At each state it can
choose *any* not-yet-redundant old or data bit in any unfinished block.

Old cells are singletons. A block's sufficient state before hitting consists
of surviving old words and the set of tested data positions. Previously seen
data values can be dropped: until hit, all possible output parities still
contain a fresh bit. At hit we give the strategy the output parity. Further
local information from that block gives only private randomization. State
compression below identifies isomorphic local transition systems. A
histogram of costs is never assumed to come from a common optimal policy.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

PATTERNS = ("*000", "*111", "0*01", "1*10", "01*0", "10*1", "001*", "110*")
# At a hit send to states 0 and 1. Integral mass for an unfinished state
# is twice the number of surviving old words. Each terminal has mass 1.

def build(groups):
    cubes = len(groups)
    d = cubes.bit_length() - 1
    assert 1 << d == cubes and min(groups) > 0
    n = max(groups).bit_length()
    tests = [sum(1 << i for i in range(cubes) if i >> j & 1) for j in range(d)]
    ids, graph, sizes = {}, [(), ()], [1, 1]
    stress = Counter()

    @cache
    def state(live, seen):
        moves = set()
        for positive in tests:
            a, b = live & positive, live & ~positive
            if a and b:
                ends = Counter((state(a,seen), state(b,seen)))
                moves.add(tuple(sorted(ends.items())))
        for j in range(n):
            if seen >> j & 1:
                continue
            new = seen | (1 << j)
            done = sum(1 << i for i, g in enumerate(groups) if not (g & ~new))
            hit = (live & done).bit_count()
            if hit >= 2:
                stress['simultaneous'] += 1
            if 0 < hit < live.bit_count():
                stress['negative_info'] += 1
            ends = Counter()
            if hit:
                ends[0] = ends[1] = hit
            if live & ~done:
                ends[state(live & ~done, new)] += 1
            moves.add(tuple(sorted(ends.items())))
        m = 2 * live.bit_count()
        assert moves and all(sum(sizes[v]*a for v,a in move) == m for move in moves)
        key = m, tuple(sorted(moves))
        if key not in ids:
            ids[key] = len(sizes)
            sizes.append(m)
            graph.append(key[1])
        return ids[key]

    root = state((1 << cubes) - 1, 0)
    return root, graph, sizes, d+n, state.cache_info().currsize, dict(stress)


def run(label, groups):
    root, graph, sizes, span, local, stress = build(groups)

    @cache
    def local_curve(i):
        # Sum over equal-mass worlds for each remaining cap 0,...,span.
        if i < 2:
            return (0,)*(span+1)
        return (0,)+tuple(sizes[i]+min(sum(a*local_curve(j)[c] for j,a in move)
                                       for move in graph[i]) for c in range(span))

    curve = local_curve(root)
    # Interpolating at integers is a valid lower law even if a minimizing
    # strategy changes strictly inside some unit interval.
    survival = [sizes[root]]+[b-a for a,b in zip(curve,curve[1:])]+[0]
    law = {i:a-b for i,(a,b) in enumerate(zip(survival,survival[1:])) if a!=b}
    assert min(law.values()) > 0 and sum(law.values()) == sizes[root]
    # Prediction of the price lemma, multiplied by 4 * mass^4.
    lower_hist = Counter()
    for costs in product(law,repeat=4):
        weight = prod(law[t] for t in costs)
        s = sum(costs)
        lower_hist[s] += 2*weight
        for x in sorted(costs)[-2:]:
            lower_hist[s-x] += weight

    @cache
    def finished(obs):
        return any(all(p == '*' or int(p) == v for p,v in zip(pattern,obs))
                   for pattern in PATTERNS)

    # Bellman equation with arbitrary adaptive ordering, including switches.
    @cache
    def cost(ids):
        count = prod(sizes[i] for i in ids)
        obs = tuple(min(i,2) for i in ids)
        if finished(obs):
            return (0,)*(4*span+1)
        best = [count*4*span]*(4*span)
        for k,i in enumerate(ids):
            for move in graph[i]:
                sub = [(a,cost(ids[:k]+(j,)+ids[k+1:])) for j,a in move]
                for c in range(4*span):
                    x = sum(a*arr[c] for a,arr in sub)
                    if x < best[c]:
                        best[c] = x
        return (0,)+tuple(x+count for x in best)

    exact = cost((root,)*4)
    denom = sizes[root]**4
    assert sum(lower_hist.values()) == 4*denom
    rows = []
    for cap, opt in enumerate(exact):
        bound = sum(m*min(cap,z) for z,m in lower_hist.items())
        assert 4*opt >= bound, (groups,cap,opt,bound)
        rows.append((str(Q(opt,denom)),str(Q(bound,4*denom))))
    print(label, "addresses", groups, "local", local, "types", len(graph)-2,
          "global", cost.cache_info().currsize, "events", stress)
    print("  price law", {k:str(Q(a,sizes[root])) for k,a in law.items()})
    print("  cap 0..%d (optimal,lower)" % (4*span), rows)
    cost.cache_clear()
    return rows

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert run("one address", (1,1))[-1] == ('7/2','7/2')
    assert run("selector", (1,2))[-1][1] == '163/32'
    run("shared bit", (3,5))
    run("same completion", (3,3,5,6))
    run("square", (3,6,12,9))
    run("uneven", (1,3,5,6))
    run("three-way collision", (3,3,3,5))
    print("PASS. Checks at every integer cap give all real caps by concavity on the left and linear interpolation on the right.")
