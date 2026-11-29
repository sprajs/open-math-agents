import sys
from fractions import Fraction as Fr
sys.set_int_max_str_digits(0)
D=int(sys.argv[1])
front=[(1,1,1,[1],[])]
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
            if side=='a': new.append((P2,Q2,R2,(la+[n]) if len(la)<60 or len(la)<=len(lb) else la,lb))
            else: new.append((P2,Q2,R2,la,(lb+[n]) if len(lb)<60 or len(lb)<=len(la) else lb))
    front=new
print(len(front),'states at',D)
for (P,Q,R,la,lb) in front:
    if 1 not in (la if len(la)<60 else []): continue  # keep the 6 with a sparse (1 in sparse)
    sp=la; Ps=P; Qd=Q
    # z = Ps*r = R/Qd ; true G(A') in [z-eps, z], eps <= Ps/(Qd*(D-1)) ... relative to z
    num, den = R, Qd
    eps_num = Ps  # eps <= eps_num/den (times 1/(D-1), ignore)
    digs=[]; last=D; status='precision exhausted'
    while True:
        # t = ceil(den/num)
        t = -(-den//num)
        # precision check: eps*t*t*1e6 < z  i.e. eps_num*t*t*10**6 < num
        if eps_num*t*t*10**6 >= num: break
        if t<=last:
            status='DEAD: needs digit %d <= last %d'%(t,last); break
        digs.append(t)
        num = t*num-den
        eps_num*=t
        # after digit t, remainder z' = num/den must be <= ~E_{t+1} < 1/t ; if z' > 1/t -> dead
        if num*t > den:
            status='DEAD after digit %d (remainder in gap), rel pos %.6f'%(t, float(Fr(num*t,den))); break
        last=t
    print('sparse',sp,'\n   more digits:',len(digs),[d if d<10**12 else '%.3e'%d for d in digs[:40]],'\n  ',status, 'last digit ~ %.3e'%(digs[-1] if digs else 0))
