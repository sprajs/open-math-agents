# Forced-orbit statistics for the six branches.
# State after cutoff D: sparse product P, dense product Q, R = P*Q*(2 - partial sums).
# x = R/Q = P*remaining ; next sparse digit t = floor(Q/R)+1 ; theta = t - Q/R in (0,1]
# stall  <=>  theta > 1 - 1/(t+1)   (i.e. frac(Q/R) < 1/(t+1))
import sys, math
try:
    from gmpy2 import mpz
except ImportError:
    mpz=int
sys.set_int_max_str_digits(0)
D=int(sys.argv[1])
front=[(mpz(1),mpz(1),mpz(1),[1],[])]
for n in range(2,D+1):
    new=[]
    for (P,Q,R,la,lb) in front:
        for side in 'ab':
            if side=='a': P2,Q2,R2=P*n,Q,n*R-Q
            else: P2,Q2,R2=P,Q*n,n*R-P
            m=n+1
            if R2<0: continue
            if R2*m*(m+1) < (m+2)*min(P2,Q2): continue
            if R2*m*m > (m+1)*(P2+Q2): continue
            new.append((P2,Q2,R2,la+[n] if side=='a' else la, lb+[n] if side=='b' else lb))
    front=new
    if n in (7,20,100,1000) or n==D: print('n',n,'survivors',len(front),file=sys.stderr)
out=open('orbit_%d.txt'%D,'w')
for (P,Q,R,la,lb) in front:
    if P>Q: continue   # keep the representative with 1 on the sparse side... (P = sparse product)
    sp=[x for x in la]
    num,den,eps=R,Q,P      # x in ((num-eps)/den, num/den]
    last=D; k=0; thetas=[]
    while True:
        t=den//num+1
        # enclosure check as in certify.cpp
        if not (t*(num-eps)>den and (t-1)*num<den): break
        if eps*t*t*10**9>=num: break
        if t<=last: print('STALL',sp,t); break
        # theta = t - den/num
        fr = (t*num-den)   # = theta*num
        theta = float(mpz(fr)*10**15//num)/1e15
        thetas.append((t,theta))
        num=t*num-den; eps*=t; last=t
    print(sp[:8],'digits',len(thetas),'last ~ 10^%d'%(len(str(last))-1))
    for t,th in thetas:
        L=len(str(t))
        out.write('%s %d %.15f %.6g\n'%(' '.join(map(str,sp[1:4])),L,th,(1-th)*float(t) if L<300 else float('inf')))
    out.write('\n')
