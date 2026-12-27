"""Independent dynamic check of the Boolean tester for exact composition.

Three pools of t independent fair symbols, each parity of L bits.
The optional actual-bit DP does not assume parity queries are consecutive.
The only symmetry reduction in that DP is to permute parities within a
pool and to use their number of remaining positions. A live parity with
an unexamined position is a fresh fair bit upon its last query.
"""
from functools import cache
from fractions import Fraction as Q
from itertools import product

def evaluate(x,a,b,z):
    return (a and b) or (z and (b if x else a))

def tester(t,L,actual=False):
    # true is (-1,), false is (), otherwise the pool is not yet determined.
    yes=(-1,)
    no=()
    symbols=(L,)*t
    def values(p):
        return (1,) if p==yes else ((0,) if not p else (0,1))
    @cache
    def dp(x,a,b,z):
        outputs={evaluate(*s) for s in product((x,) if x!=2 else (0,1),
                                               values(a),values(b),values(z))}
        if len(outputs)==1:return Q(0)
        options=[]
        if x==2: options.append(1+(dp(0,a,b,z)+dp(1,a,b,z))/2)
        pools=[a,b,z]
        for i,pool in enumerate(pools):
            if not pool or pool==yes:continue
            for v in set(pool):
                q=list(pool)
                q.remove(v)
                def branch(r):
                    fresh=pools.copy()
                    fresh[i]=r
                    return dp(x,*fresh)
                if not actual or v==1:
                    options.append(v+(branch(yes)+branch(tuple(q)))/2)
                else:
                    options.append(1+branch(tuple(sorted(q+[v-1]))))
        return min(options)
    r=Q(1,2**t)
    u=1-r
    b=2*L*u
    v=b+u*2*L*(1-r*r)
    optimum=dp(2,symbols,symbols,symbols)
    assert dp(0,symbols,symbols,symbols)==dp(1,symbols,symbols,symbols)==v
    for i in range(1,t+1):
        for j in range(1,t+1):
            a=(L,)*i
            b0=(L,)*j
            if L>=2**t:
                assert dp(2,a,b0,symbols)==1+(dp(0,a,b0,symbols)+dp(1,a,b0,symbols))/2
    if L>=2**t:
        assert optimum==1+v
    return optimum,v,dp.cache_info().currsize

def schedule(t):
    rho=Q(1,2**t)
    u=1-rho
    L=2**t
    b=2*L*u
    v=b+2*L*u*(1-rho*rho)
    for x,pred in product((0,1),repeat=2):
        val=freq=Q(0)
        for a,c,z in product((0,1),repeat=3):
            prob=(u if a else rho)*(u if c else rho)*(u if z else rho)
            i,j=(c,a) if pred else (a,c)
            qa,qb,qz,qx=1,0,0,0
            if i:
                qb=1
                if j: answer=1
                else:
                    qx=1
                    if pred==x: qz=1; answer=z
                    else: answer=0
            else:
                qx=1
                if pred==x: answer=0
                else:
                    qb=1
                    if j: qz=1; answer=z
                    else: answer=0
            assert evaluate(x,a,c,z)==answer
            # A pool's use is decided before reading it.
            val+=prob*b*(qa+qb+qz)
            freq+=prob*qx
        assert val==v+2*u*(pred!=x)
        assert freq==1-u*u

def main():
    total=0
    for t in range(1,17):
        v,u,n=tester(t,2**t)
        total+=n
        schedule(t)
        if t<=2:
            a,b,m=tester(t,2**t,True)
            assert v==a and u==b
            print(f"t={t}, L={2**t}, exact={v}, given selector={u}, raw-bit DP {m} states")
    print(f"PASS weighted DP t=1..16, {total} states, exact prediction schedules in all cases")
    # Test boundary beyond the sufficient inequality.
    for t in (2,3,4,5,6):
        v,u,_=tester(t,2**t-1)
        print(f"control t={t}, L={2**t-1}, saving of an optimal tree over selector-first: {1+u-v}")
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    main()
