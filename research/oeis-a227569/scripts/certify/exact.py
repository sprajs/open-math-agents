from fractions import Fraction as F
from math import factorial
from itertools import product
from collections import Counter
def go(word):
    p=[1,1];u=[0,0]
    for i,v in enumerate(word,1):
        p[v]*=i;u[v]=u[v]*i+1
    r=2*p[0]*p[1]-u[0]*p[1]-u[1]*p[0]
    return p,u,r
def ok(w):
    p,u,r=go(w);return 0<=r and len(w)*r<=sum(p)
print('dead at 7')
for tail in product(range(2), repeat=6):
    w=(0,)+tail
    if ok(w) and all(not ok(w+(b,)) for b in (0,1)):
        print(tuple(i for i,b in enumerate(w,1) if b),go(w))
# With n denoting last digit, finite horizon h, H[n,h]=n!*sum_{j=n+1..h} 1/j!
# On an actual finite prefix, A_h is the current target surplus if all
# remaining integers up to h are initially colored dense.
for h in (12,18):
    H=[F(0)]*(h+1)
    for n in reversed(range(h)): H[n]=(1+H[n+1])/(n+1)
    tests=0
    for subset in product((0,1), repeat=h-1):
        sp=[k for k,flag in enumerate(subset,2) if flag]
        p=1;z=2-H[0]
        for t in sp:
            K=(1-(t-1)*H[t])/factorial(t)
            z=t*z-1+t*p*p*K
            p*=t
        pp,uu,rr=go([int(i in sp) for i in range(1,h+1)])
        assert z==F(rr,pp[0])
        tests+=1
    print('baseline recursion verified horizon',h,'words',tests,flush=True)
