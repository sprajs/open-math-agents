# check: with sparse S (1 on dense side), F(D) = e-1 - sum_j pi_{j-1}(1/s_j! - (s_j-1)T(s_j)),  T(s)=sum_{m>s}1/m!
# and the 1-D recursion X_{k+1} = s_{k+1}(X_k - pi_k^2 E(s_k,s_{k+1})) - 1,  X_k = pi_k * (remaining total)
from fractions import Fraction as Fr
from math import factorial as f
S=[2,3,7,1171,1362,2228]; N=2400
def T(s): return sum(Fr(1,f(m)) for m in range(s+1,N+40))
e1=sum(Fr(1,f(m)) for m in range(1,N+40))           # e-1
FD=Fr(0); prod=1
for m in range(1,N+1):
    if m in S: continue
    prod*=m; FD+=Fr(1,prod)
pi=1; corr=Fr(0)
for s in S:
    corr+=pi*(Fr(1,f(s))-(s-1)*T(s)); pi*=s
print('F(D) direct - formula:', float(abs(FD-(e1-corr))), '(should be ~ tail beyond N)')
FS=Fr(0); p=1
for s in S: p*=s; FS+=Fr(1,p)
print('F(S)+F(D) =', float(FS+FD), ' residual*pi =', float((1-FS-FD+1)*p), ' 1/next digit(9816) =',1/9816)
