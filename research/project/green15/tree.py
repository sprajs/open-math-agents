from board import clauses
import sys,time
n=int(sys.argv[1]); k=(n+1)//2
red=set(tuple(sorted(-i-1 for i in c)) for c in clauses(n) if c[0]<0)
blue=sorted({sum(1<<(i-1) for i in c) for c in clauses(n) if c[0]>0}, key=lambda v:(v.bit_count(),v))
tables=[[0]*k for _ in range(k)]
for c in red:
 for x in c:
  for y in c:
   if x!=y or len(c)<3:
    for z in set(c)-{x,y}:tables[x][y]|=1<<z
def add(r,x):
 mask=tables[x][x]
 while r:
  i=r&-r; r-=i; mask|=tables[x][i.bit_length()-1]
 return mask
count=0; cert=[]; depth=0
def rec(r,b,d):
 global count,depth
 count+=1;depth=max(depth,d)
 if count%100000==0:print(count,d,flush=True)
 best=1000;iBest=None
 for i,cl in enumerate(blue):
  if cl&r:continue
  av=cl&~b; z=av.bit_count()
  if z<best:
   best=z;iBest=i;opts=av
   if not z: break
 if iBest is None:raise ValueError('model')
 cert.append(iBest)
 while opts:
  m=opts&-opts; opts-=m;x=m.bit_length()-1
  rec(r|m,b|add(r,x),d+1)
  b|=m
rec(0,0,0)
print(count,depth,len(blue),len(red),flush=True)
open(str(n)+'.tree','w').write(' '.join(map(str,cert)))
