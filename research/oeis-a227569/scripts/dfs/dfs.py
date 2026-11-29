import sys
D=int(sys.argv[1])
# state: (P,Q,R,la,lb,na,nb) r=R/(P*Q); 1 in a
front=[(1,1,1,[1],[])]
import time
t0=time.time()
for n in range(2,D+1):
    new=[]
    for (P,Q,R,la,lb) in front:
        for side in 'ab':
            if side=='a':
                P2,Q2,R2=P*n,Q,n*R-Q
            else:
                P2,Q2,R2=P,Q*n,n*R-P
            m=n+1
            if R2<0: continue
            # lower: r >= (1/m+1/(m(m+1)))/max(P,Q)  <=> R2*m*(m+1) >= (m+2)*min(P2,Q2)
            if R2*m*(m+1) < (m+2)*min(P2,Q2): continue
            # upper: r <= (1/m+1/m^2)(1/P+1/Q) <=> R2*m*m <= (m+1)*(P2+Q2)
            if R2*m*m > (m+1)*(P2+Q2): continue
            if side=='a':
                new.append((P2,Q2,R2,(la+[n]) if len(la)<60 or len(la)<=len(lb) else la,lb))
            else:
                new.append((P2,Q2,R2,la,(lb+[n]) if len(lb)<60 or len(lb)<=len(la) else lb))
    if len(new)!=len(front):
        print('n',n,'front',len(front),'->',len(new),flush=True)
        for s in new: print('   ',s[3][:12] if len(s[3])<50 else '...', s[4][:12] if len(s[4])<50 else '...')
    front=new
print('time',time.time()-t0)
for s in front:
    print('a',s[3] if len(s[3])<60 else 'dense','b',s[4] if len(s[4])<60 else 'dense')
