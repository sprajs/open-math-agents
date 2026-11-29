import ctypes as C, concurrent.futures,random,sys,collections
from pathlib import Path
d=Path(__file__).resolve().parent
lib=C.CDLL(str(d/'portfolio.so')); lib.init(); U=C.c_uint64
lib.solve.argtypes=[C.c_int,C.c_int,C.c_int,C.POINTER(U),C.POINTER(U)]
cubes=[list(map(int,x.split())) for x in (d/'frontier.txt').read_text().splitlines()]
random.Random(20261128).shuffle(cubes);cubes=cubes[:int(sys.argv[1])]
def solve(c):
 k,n,*xs=c;r=(U*3)(*xs[:3]);a=(U*3)(*xs[3:]);out={}
 for maxd in [14,10,7,4,2]:
  best=10**7;how=None
  for p in [1,2,3,7,10,11,14,18,20,24,28,32,36,40,44,48,52]:
   z=lib.solve(p,maxd,min(best,2*n+40),r,a)
   if z>=0 and z<best:best=z;how=p
  if how is not None:out[maxd]=(best,how)
 return (k,n,out)
with concurrent.futures.ThreadPoolExecutor(4) as ex: res=list(ex.map(solve,cubes))
z=sum(n for k,n,out in res);print(len(res),'baseline',z,flush=True)
for cap in (14,10,7,4,2):
 print('cap',cap,'covered',sum(cap in o for k,n,o in res),'nodes',sum(o[cap][0] for k,n,o in res if cap in o),'baseline on covered',sum(n for k,n,o in res if cap in o))
for power in [0,.4,.8,1]:
 sums=collections.Counter(); cost=0; nodes=0
 for k,n,out in res:
  choices=[(w*(cap/14)**power,w,cap) for cap,(w,_) in out.items()]+[(n,n,14)]
  v,w,cap=min(choices);cost+=v;nodes+=w;sums[cap]+=1
 print('power',power,'nodes',nodes,'cost',int(cost),'ratio',round(cost/z,3),'distribution',sums)
(d/'sample-results.txt').write_text(repr(res))
