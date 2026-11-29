from greedy import states,greedy
from itertools import combinations
from fractions import Fraction as F
seeds=((4,6),(2,3,5),(4,5),(2,3,7),(3,),(2,8))
a=[]
for sp in seeds:
    ds,_,_=greedy(sp,8,2000,F(2));digits=set(sp+tuple(ds))
    p,q,S=states(sp,8);a.append([p,q,int((2-S)*p*q),digits])
coll={}
for n in range(8,2001):
    for i,j in combinations(range(6),2):
        p,_,r,_=a[i];P,_,R,_=a[j]
        if r*P==R*p:
            coll.setdefault((seeds[i],seeds[j]),[]).append(n)
    for i,(p,q,r,dig) in enumerate(a):
        t=n+1
        a[i]=[p*t,q,t*r-q,dig] if t in dig else [p,q*t,t*r-p,dig]
print(coll)
