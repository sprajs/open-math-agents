from pathlib import Path
from functools import cache
import ctypes as C,struct,concurrent.futures,sys,re
d=Path(__file__).resolve().parent
raw=(d/'upper.tree').read_bytes();shape=iter((d/'shape.txt').read_text().splitlines())
N=186;M=(1<<N)-1;seeds=[];joins=[];todo=[];leaves=[];decl={};proof={};offset=0;serial=0
cap=int(sys.argv[1]) if len(sys.argv)>1 else 2500
def num(v,i):return bool(v & (1<<i))
@cache
def block(p,q):
 if p==q:return 0
 return sum(1<<t for t in {2*p-q,2*q-p,*([(p+q)//2] if (p+q)%2==0 else [])} if 0<=t<N)
def add(a,r,p):
 while r:
  v=r&-r;r-=v;a&=~block(p,v.bit_length()-1)
 return a
def split(i,r,a,expr):
 global serial
 n,p,kind=struct.unpack_from('=ihh',raw,i*8); k=serial;serial+=1
 decl[k]=f'private def s{k} := {expr}\n'
 if n<=cap:
  todo.append((k,r,a,n));return k
 l=split(i+1,r|1<<p,add(a,r,p),f'left s{k} {p}')
 if kind==2:
  off=struct.unpack_from('=i',raw,(i+1)*8)[0]
  h=split(i+1+off,r,a&~(1<<p),f'right s{k} {p}')
 else:
  h=serial;serial+=1;decl[h]=f'private def s{h} := right s{k} {p}\n';todo.append((h,r,a&~(1<<p),1))
 proof[k]=f'private theorem h{k} : Closed s{k} := bb {p} h{l} h{h}\n'
 return k
def sy(r,b):
 global offset
 row=next(shape).split();idx=len(seeds);seeds.append(None)
 if row[0]=='S':
  p=int(row[1]);u=1<<p;v=1<<(185-p)
  tt=sy(r|u|v,b);ff=sy(r,b|u|v);tf=sy(r|u,b|v)
  joins.append(f'private theorem g{idx} : Impossible 186 ({hex(r)}, {hex(b)}) := sym_branch3 {p} (by decide) (sym_of_decide (by decide +kernel)) (sym_of_decide (by decide +kernel)) g{tt} g{ff} g{tf}\n')
 else:
  _,case,*vals= row; vals=list(map(int,vals));rc=sum(x<<64*i for i,x in enumerate(vals[:3]));a=sum(x<<64*i for i,x in enumerate(vals[3:6]));n=vals[-1]
  assert rc==r
  rs='['+','.join(str(p) for p in range(N) if num(r,p))+']'
  bs='['+','.join(str(p) for p in range(N) if num(b,p))+']'
  root=split(offset,r,a,f'initialCase {rs} {bs}');offset+=n
  joins.append(f'private theorem g{idx} : Impossible 186 ({hex(r)}, {hex(b)}) := ofCase {rs} {bs} (by decide) (by decide) h{root}\n')
 return idx
sy((1<<92)|(1<<95),(1<<93)|(1<<94));assert offset*8==len(raw)
lib=C.CDLL(str(d/'sym.so'));lib.init();U=C.c_uint64
lib.solve.argtypes=[C.c_int,C.c_int,C.c_int,C.POINTER(U),C.POINTER(U)]
def arr(x):return (U*3)(*[x>>(64*i)&(2**64-1) for i in range(3)])
def choose(args):
 k,r,a,n=args
 if not a:return k,1,1
 opts=[1,20,23,25,26,27,28,29,30,31,32,35,37,41,43,44,45,46,47,48,49,50,52]
 aa,rr=arr(a),arr(r);best=10**8;chosen=1
 for opt in opts:
  m=lib.solve(opt,14,min(best,n*4+100),rr,aa)
  if m>0 and m < best*(.97 if chosen==1 and opt!=1 else 1):best=m;chosen=opt
 if best==10**8:raise ValueError(args)
 return k,chosen,best
with concurrent.futures.ThreadPoolExecutor(4) as pool:results=dict((k,(opt,n)) for k,opt,n in pool.map(choose,todo))
base=(d/'Sound.lean').read_text().split('end OMA.GapThreeCenter')[0]
for opt in sorted({opt for opt,n in results.values()}):
 if opt==1:mask=0
 else:mask=sum(1<<(5*q) for q in range(N) if abs(q-(opt-(20 if opt<37 else 37))*12)<=(26 if opt<37 else 14))
 base+=f'private def rule{opt} : Nat := {hex(mask)}\n'
for k,(opt,n) in results.items():
 proof[k]=f'private def h{k} : {{s : St // Closed s}} := ⟨s{k}, checked rule{opt} 70 _ (by decide +kernel)⟩\n'
for k in set(proof) - set(results):
 proof[k]=re.sub(r'(?<= )h(\d+)',lambda m:'h'+m[1]+'.2' if int(m[1]) in results else m[0],proof[k].replace(f'private theorem h{k}',f'private theorem TEMP{k}')).replace(f'private theorem TEMP{k}',f'private theorem h{k}')
joins=[re.sub(r' h(\d+)\n',lambda m:' h'+m[1]+('.2' if int(m[1]) in results else '')+'\n',line) for line in joins]
# Own states are closed terms. Independent certificate declarations are grouped before assembly.
header=base+''.join(decl[k] for k in sorted(decl))
leafkeys=list(results)
full=header+''.join(proof[k] for k in leafkeys)+''.join(proof[k] for k in sorted(proof,reverse=True) if k not in results)+''.join(joins)
full+='\nend OMA.GapThreeCenter\n\nopen OMA.GapThreeCenter in\ntheorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1.H2 := goalFromRoot g0\n'
out=d/'proofs'/'Green14.W_3_14.R1.H1.R1.H4.R1.H2.lean';out.parent.mkdir(exist_ok=True);out.write_text(full)
# A deterministic power-weighted spread of chunks from different parts of the tree.
large=[k for k in leafkeys if results[k][1]>=500]
sample=large[::max(1,len(large)//24)][:24]
# Only include declarations actually reachable from the sample.
needed=set(sample)
def deps(k):
 for h in map(int,re.findall(r'(?:left|right) s(\d+)',decl[k])):
  if h not in needed:needed.add(h);deps(h)
for k in sample:deps(k)
(d/'Sample.lean').write_text(base+''.join(decl[k] for k in sorted(needed))+''.join('set_option profiler true in\n'+proof[k] for k in sample)+'end OMA.GapThreeCenter\n')
(d/'sample-counts.txt').write_text(str([(k,results[k]) for k in sample]))
print('source',len(full.encode()),'states',serial,'symmetry declarations',len(joins),'leaves',len(results),'nodes',sum(n for _,n in results.values()),'sample',len(sample),sum(results[k][1] for k in sample),flush=True)
