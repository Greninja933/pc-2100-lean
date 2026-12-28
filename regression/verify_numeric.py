"""Small exact checks of constants in the threshold argument. No circuit enumeration."""
from fractions import Fraction as F
from math import comb
rho=F(19,20)
assert rho**4 >= F(4,5)
assert rho**14 <= F(1,2)
print("rho^4 =",rho**4,"rho^14 =",rho**14)
for q in [2,3,4,5,11,127,10000]:
    assert 2*F(q,q*q+1)/rho**3 <= rho
    assert F(1,q)/rho**3 <= 1
for m in (2,3,4,5,8,17,32,64,1024):
    n=(2*m)**2
    s=(4*n-1).bit_length()
    w=28*s+3
    assert 4*n <= 2**s < 8*n
    print("m, n, s, 56n, dyadic bound:",m,n,s,56*n,4*w*(s+14))
    if n<=256:
        p=F(1,2**s)
        assert sum(2*comb(2*n,j)*p**j for j in range(2*n+1))<=4
    for j in (1,2,8):
        assert F(1,2**j)+F(1,2**j)<=1
print("Exact checks passed")
# The written localization proof uses integer T only for the large-n case.
assert 4*43**2 <= 2**14
assert 2*F(4,3) <= 4
assert (F(21,20))**2 < 2
for b in range(17,130):
    T=2**b
    s=16+2*b
    w=28*s+3
    L=2**14*T*T
    assert 2**s==4*L
    assert 4*(8*4*T+11)**2 <= L
    assert 4*w*(s+14) <= 3*T
    assert F(w+56,w) <= F(21,20)
    assert F(s+16,s+14) <= F(21,20)
for a in range(6,100000):
    log_lower=F(2*(a-3),3)
    if a<=51:
        d=4*(28*a+3)*(a+14)
    else:
        T=1<<max(17,(56*a-1).bit_length())
        s=16+2*(T.bit_length()-1)
        w=28*s+3
        assert T>=w*(s+14)+14*a
        d=4*T
    assert d<=16384*log_lower
print("Written constants checked for b=17..129 and a=6..99999")
