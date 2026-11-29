# Exact-integer trace of Astra's recurrence (P,Q,R), t=n+1:
#   sparse if t*R >= P+Q : (tP, Q, tR-Q)   else dense: (P, tQ, tR-P)
# SHARP saturation criterion (all digits > n sparse forever):
#   SAT(n) <=> R_n >= Q_n * sum_{j=n+1}^{L} n!/j! + P_n/L ,  L = least m>=n with (m-1)! >= Q_n^2
#   (Astra's barrier test in (P,Q,R) units).  For Q >> n^3 P this is  R_n/Q_n >= H_n = n! sum_{j>n} 1/j!
#   up to a relative error < P/Q:   Q*H6(n) < thr < Q*H_n + P.
# At a sparse digit t (previous digit dense): theta = t - (P+Q)/R in [0,1);  stall <=> theta >~ 1 - 1/t.
import sys, math
from fractions import Fraction as F
sys.set_int_max_str_digits(0)
def sat_exact(n,P,Q,R):
    m=n; fac=math.factorial(n-1); q2=Q*Q
    while fac<q2: fac*=m; m+=1      # fac=(m-1)!
    L=m; num=0; den=1
    for j in range(n+1,L+1): den*=j; num=num*j+1
    return R*den*L >= Q*num*L + P*den
def sat_fast(n,P,Q,R,K=6):
    # returns True/False/None(undecided) using brackets  Q*H^(K) < thr < Q*H_n + P
    num=0; den=1
    for j in range(n+1,n+K+1): den*=j; num=num*j+1
    if R*den < Q*num: return False
    if (R-P)*den*(n+K) >= Q*(num*(n+K)+1): return True
    return None
def run(P,Q,R,n0,N,verbose=False,exact_upto=120):
    firstsat=None; lock=None; lastdense=n0; sparse=[]; rows=[]
    for t in range(n0+1,N+1):
        n=t-1
        s=sat_fast(n,P,Q,R) if n>exact_upto else None
        if s is None: s=sat_exact(n,P,Q,R)
        if s and firstsat is None: firstsat=n
        assert (firstsat is not None)==s, ('SAT not absorbing',n)
        if lock is None and P>=n*Q: lock=n
        if t*R>=P+Q:
            theta=F(t*R-(P+Q),R)
            R2=t*R-Q; P2=t*P
            if firstsat is None or firstsat==n:
                rows.append((t,float(theta),1-1/t,float(F(t*R2,Q)),math.log10(t)+len(str(Q))-len(str(P2)),(t+1)*R2>=P2+Q, float(F(R2,P2+Q))))
            P,R=P2,R2; sparse.append(t)
        else:
            assert firstsat is None, 'dense after saturation?!'
            R=t*R-P; Q*=t; lastdense=t
            assert t*R<Q
    if verbose:
        for r in rows: print('  sparse t=%-5d theta=%.6f (stall iff >~%.6f)  t*R/Q after=%.6f  log10(tQ/P)~%.0f  t+1 sparse? %s  R/(P+Q) after=%.2e'%r)
    return sparse,firstsat,lock,lastdense
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
    print('seed3 (3,13440,477):')
    sp,fs,lock,ld=run(3,13440,477,8,N,verbose=True)
    print('  sparse',sp,'first SAT',fs,'P>=nQ lock',lock)
    print('control: failed depth-7 seed {2,3}: (6,840,120) at n=7')
    sp,fs,lock,ld=run(6,840,120,7,60,verbose=True)
    print('  sparse',sp[:5],'... last dense',ld,'| SAT(n) first true at n=',fs,'| P>=nQ first true at n=',lock)
