from pathlib import Path
import ctypes as C,concurrent.futures,collections
d=Path(__file__).resolve().parent
lib=C.CDLL(str(d/'policy2.so'));lib.setup();U=C.c_uint64
lib.solve.argtypes=[C.c_int,C.POINTER(U),C.POINTER(U)];lib.solve.restype=C.c_longlong
def arr(a):return (U*3)(*[a>>(64*i)&(2**64-1) for i in range(3)])
def work(args):
 k,r,a,n=args;ra,aa=arr(r),arr(a); scores=[]
 for m in [0,4,5+18,5+36,5+54,5+66,5+78,5+90,5+102,5+120,5+138,5+157]+list(range(200,248))+[252,253]:
  v=lib.solve(m,ra,aa);cost=v*(1 if m==0 else 1.02 if m==4 else 1.05 if m>=250 else 1.05 if 200<=m<224 else 1.10 if m>=200 else 1.25)
  scores.append((cost,m,v))
 assert scores[6][2]==n,(scores,n)
 _,m,v=min(scores)
 return k,m,n,v
args=[tuple(map(int,row.split())) for row in (d/'frontier.txt').read_text().splitlines()]
with concurrent.futures.ThreadPoolExecutor(6) as pool:results=list(pool.map(work,args))
(d/'policy-cost.txt').write_text(''.join('%d %d %d %d\n'%r for r in results))
print(sum(r[2] for r in results),sum(r[3] for r in results),collections.Counter(r[1] for r in results))
