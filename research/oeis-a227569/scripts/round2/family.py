# Control family: same sizes (P,Q)=(3,13440) at n=8, every admissible integer R (8R<Q, 8R>=P).
# Which R make Astra's inequality "P_n < n Q_n for all n" fail, and where does the stall happen?
import sys, math, collections
from trace import run
N=int(sys.argv[1]) if len(sys.argv)>1 else 400
tot=0; dead=0; byld=collections.Counter(); lag=[]; predicted=0.0; nb=[]
for R in range(1,1680):
    tot+=1
    sp,fs,lock,ld=run(3,13440,R,8,N)
    if fs is not None:
        dead+=1; byld[ld]+=1
        if lock: lag.append((ld,fs,lock))
    if 470<=R<=484: nb.append((R,sp[:4],'SAT@%s lock@%s'%(fs,lock) if fs is not None else 'alive'))
print('R in 1..1679, horizon',N,': saturated',dead,'of',tot,'= %.3f'%(dead/tot))
print('last dense digit histogram (digit:count):',sorted(byld.items())[:25],'...')
big=[x for x in lag if x[0]>=40]
print('examples (last dense d, first SAT n, first n with P>=nQ):',lag[:5], big[:8])
print('late stalls: #with last dense >=50:',sum(c for d,c in byld.items() if d>=50),' >=100:',sum(c for d,c in byld.items() if d>=100))
print('neighbours of 477:'); [print('  ',x) for x in nb]
