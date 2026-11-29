from fractions import Fraction as F
from math import factorial
sp=[3,29,36,42,183,773]
for t in [29,36,42,183,773]:
    sides=[1,1]; partial=F(0)
    for m in range(1,t):
        col=int(m not in sp); sides[col]*=m;partial+=F(1,sides[col])
    p,q=sides
    c=partial+F(1,t*p)
    u=F(t+2,(t+1)**2)
    lo=partial+F(1,p*t)+F(1,q*(t+1))
    hi=partial+u/p+(1+u)/(q*t)
    assert hi<c<lo and q>=(t*t+3*t+3)*p
    # show actual rational gap size is positive at an exact finite prefix
    print('digit',t,'P',p,'center denominator bits',c.denominator.bit_length(),'center below 2 by',float(2-c),'guaranteed dense-side separation',float(c-hi))
