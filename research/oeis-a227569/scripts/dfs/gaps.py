import sys
def run(p,q,D):
    # target p/q ; r = R/(P*Q*q)
    front=[(1,1,p-q,0)]  # last = last sparse-digit time
    hist=[]
    for n in range(2,D+1):
        new=[]
        for (P,Q,R,_) in front:
            for side in 'ab':
                if side=='a': P2,Q2,R2=P*n,Q,n*R-Q*q
                else: P2,Q2,R2=P,Q*n,n*R-P*q
                m=n+1
                if R2<0: continue
                if R2*m*(m+1) < (m+2)*min(P2,Q2)*q: continue
                if R2*m*m > (m+1)*(P2+Q2)*q: continue
                new.append((P2,Q2,R2,0))
        if len(new)<len(front) and n>12: hist.append((n,len(front),len(new)))
        front=new
        if not front: break
    return len(front),hist
import random
random.seed(1)
D=int(sys.argv[1])
tot=0;dead=0
for k in range(int(sys.argv[2])):
    q=10**6; p=random.randint(1900000,2050000)
    f,h=run(p,q,D)
    print(p/q,f,h)
