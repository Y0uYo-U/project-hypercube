"""Independent constants. All pass/fail decisions use integer arithmetic."""
from fractions import Fraction as F
from math import comb,log

def poly_integral(a):
    return sum(F(x,i+1) for i,x in enumerate(a))

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def check():
    rho=F(99999,100000)
    d0=10**11
    g=F(300004,100000)
    assert 3*(1+F(1,100000)+F(1,d0))<=g<4
    assert rho*(1+F(4,10**6))<=1
    assert 2*(100000+1+1)<=400000
    w=[0,0,3,-2]
    sq=mul(w,w)
    var=poly_integral(sq)-poly_integral(w)**2
    assert poly_integral(w)==F(1,2) and poly_integral(sq)==F(13,35) and var==F(17,140)
    a=F(11,50)
    u=F(349,1000)
    t=F(2201,10000)
    s2=(1+a*a)/rho-1
    assert s2==F(4841,99999)<t*t and var<u*u
    m=F(7,2)-u*t
    bound=(F(1,4)+u*t+5*t*t-u*u*t*t)/(m*m)
    err=F(89,100)*rho-F(2,3)
    assert u*t<F(1,2) and m>0 and m*rho>F(3423,1000)
    assert bound<F(48057,10**6)<a*a
    assert err>F(22,100) and g**28<F(3423,1000)**25
    print(f"PASS moments: centered integral {var}, s^2<={s2}, growth>={m*rho}, variance ratio<={bound}, error factor>={err}")
    z=F(3,4)*rho
    r=F(19,6)
    def capped(k):
        vector=[0]*(4-k)+[1]*k
        outcomes=[min(r,k),min(r,k),min(r,k-vector[3]),min(r,k-vector[2])]
        return sum(outcomes,F(0))/4
    prices=[capped(k) for k in range(5)]
    value=sum(comb(4,k)*z**k*(1-z)**(4-k)*prices[k] for k in range(5))
    assert value==3*z+z**3*(1-z)+z**4/12>F(3,4)*r
    assert z>F(2,3) and g**1049<r**1000 and g**21>r**20
    print("PASS one cap:",*[str(p) for p in prices],"margin",value-F(3,4)*r)
    assert g**57<F(7,2)**50 and (F(3)*F(4001,4000))**57<F(7,2)**50
    assert F(13,4)**14>3**15
    print("PASS exponents. Display only:",*(format(v,".11f") for v in
          (log(float(r),float(g)),log(3.5,3),log(13/4,3))))
    # Word example and masked all-equal example. Check both savings formulas.
    for k in range(1,32):
        A=F(5,2)+k
        assert 1+(k+A/2+A+F(k+3,2))/2==F(3,2)*A-F(1,8)
        assert (k+1)*A+k+(F(5,2)+A/4+A+F(5,4))/2==A*A+F(2*k-5,16)
    print("PASS both original 8.1 cost identities at k=1..31")
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    check()
