# survivors at depth D for target c=p/q, exact DFS with necessary interval bounds (1 forced into side a; symmetric)
import sys, random
def run(p,q,D,cap=200000):
    front=[(1,1,p-q)]
    trace=[]
    for n in range(2,D+1):
        new=[]
        for (P,Q,R) in front:
            for side in 'ab':
                if side=='a': P2,Q2,R2=P*n,Q,n*R-Q*q
                else: P2,Q2,R2=P,Q*n,n*R-P*q
                m=n+1
                if R2<0: continue
                if R2*m*(m+1) < (m+2)*min(P2,Q2)*q: continue
                if R2*m*m > (m+1)*(P2+Q2)*q: continue
                new.append((P2,Q2,R2))
        front=new
        if n in (10,20,30,40,60,80): trace.append(len(front))
        if not front or len(front)>cap: break
    return trace
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
D=int(sys.argv[1]); q=10**9
import collections
res=[]
for lo,hi in [(1.72,1.80),(1.80,1.90),(1.90,1.98),(1.98,2.02),(2.02,2.05),(2.05,2.0594)]:
    cnt=collections.Counter(); mx=0; ex=None
    for k in range(60):
        p=random.randint(int(lo*q),int(hi*q))
        tr=run(p,q,D)
        last=tr[-1] if tr else 0
        cnt['dead' if last==0 else ('1-50' if last<=50 else '>50')]+=1
        if last>mx: mx=last; ex=(p/q,tr)
    print('target in [%.4f,%.4f]:'%(lo,hi),dict(cnt),'max survivors',mx,ex)
