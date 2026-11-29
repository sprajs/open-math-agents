from pathlib import Path
from functools import cache
import ctypes as C,struct,concurrent.futures,sys,re
here=Path(__file__).resolve().parent
N=180;decl={};proof={};todo=[];serial=0
cap=int(sys.argv[1]) if len(sys.argv)>1 else 6000
@cache
def block(p,q):
 if p==q:return 0
 return sum(1<<t for t in {2*p-q,2*q-p,*([(p+q)//2] if (p+q)%2==0 else [])} if 0<=t<N)
def add(a,r,p):
 while r:
  v=r&-r;r-=v;a&=~block(p,v.bit_length()-1)
 return a
def split(raw,i,r,a,expr):
 global serial
 n,p,kind=struct.unpack_from('=ihh',raw,i*8); k=serial;serial+=1
 decl[k]=f'private def s{k} := {expr}\n'
 if n<=cap:
  todo.append((k,r,a,n));return k
 l=split(raw,i+1,r|1<<p,add(a,r,p),f'left s{k} {p}')
 if kind==2:
  off=struct.unpack_from('=i',raw,(i+1)*8)[0]
  h=split(raw,i+1+off,r,a&~(1<<p),f'right s{k} {p}')
 else:
  h=serial;serial+=1;decl[h]=f'private def s{h} := right s{k} {p}\n';todo.append((h,r,a&~(1<<p),1))
 proof[k]=f'private theorem h{k} : Closed s{k} := bb {p} h{l} h{h}\n'
 return k
roots=[]
for case,left,right in [('a',87,95),('b',88,97)]:
 raw=(here/case/'tree').read_bytes()
 r=(1<<left)|(1<<right);a=(1<<N)-1
 for p in [left,right]:a=add(a,r,p)
 for p in range(left+1,right):a&=~(1<<p)
 rs=f'[{left},{right}]';bs='['+','.join(map(str,range(left+1,right)))+']'
 roots.append(split(raw,0,r,a,f'initialCase {rs} {bs}'))
lib=C.CDLL(str(here/'sym.so'));lib.init();U=C.c_uint64
lib.solve.argtypes=[C.c_int,C.c_int,C.c_int,C.POINTER(U),C.POINTER(U)]
def arr(x):return (U*3)(*[x>>(64*i)&(2**64-1) for i in range(3)])
def choose(args):
 k,r,a,n=args
 if not a:return k,1,1
 opts=[1,20,23,25,26,27,28,29,30,31,32,35,37,41,43,44,45,46,47,48,49,50,52]
 aa,rr=arr(a),arr(r);best=10**8;chosen=1
 for opt in opts:
  m=lib.solve(opt,14,min(best,n*5+100),rr,aa)
  if m>0 and m < best*(.97 if chosen==1 and opt!=1 else 1):best=m;chosen=opt
 if best==10**8:raise ValueError(args)
 return k,chosen,best
with concurrent.futures.ThreadPoolExecutor(4) as pool:results=dict((k,(opt,n)) for k,opt,n in pool.map(choose,todo))
base=(here/'Sound.lean').read_text().split('end OMA.LastPair')[0]
for opt in sorted({opt for opt,n in results.values()}):
 if opt==1:mask=0
 else:mask=sum(1<<(5*q) for q in range(N) if abs(q-(opt-(20 if opt<37 else 37))*12)<=(26 if opt<37 else 14))
 base+=f'private def rule{opt} : Nat := {hex(mask)}\n'
for k,(opt,n) in results.items():proof[k]=f'private def h{k} : {{s : St // Closed s}} := ⟨s{k}, checked rule{opt} 70 _ (by decide +kernel)⟩\n'
for k in set(proof)-set(results):proof[k]=re.sub(r'(?<= )h(\d+)',lambda m:'h'+m[1]+'.2' if int(m[1]) in results else m[0],proof[k])
header=base+''.join(decl[k] for k in sorted(decl))
full=header+''.join(proof[k] for k in results)+''.join(proof[k] for k in sorted(proof,reverse=True) if k not in results)
full+='\nend OMA.LastPair\n\nopen OMA.LastPair in\ntheorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2.H4 := proveTarget '+ ' '.join('h'+str(k)+('.2' if k in results else '') for k in roots)+'\n'
full=re.sub(r'^(private (?:def|theorem) h\d+\b|theorem OMA\.solution\b)',r'set_option maxRecDepth 8000 in\nset_option maxHeartbeats 0 in\n\1',full,flags=re.M)
out=here/'proofs/Green14.W_3_14.R1.H1.R1.H2.R2.H4.lean';out.write_text(full)
large=[k for k in results if results[k][1]>=500];sample=large[::max(1,len(large)//24)][:24];needed=set(sample)
def deps(k):
 for h in map(int,re.findall(r'(?:left|right) s(\d+)',decl[k])):
  if h not in needed:needed.add(h);deps(h)
for k in sample:deps(k)
(here/'Sample.lean').write_text(base+'set_option maxRecDepth 8000\nset_option maxHeartbeats 0\n'+''.join(decl[k] for k in sorted(needed))+''.join('set_option profiler true in\n'+proof[k] for k in sample)+'end OMA.LastPair\n')
(here/'counts.txt').write_text(str([(k,results[k]) for k in sample]))
(here/'results.txt').write_text(repr(results))
print('bytes',len(full.encode()),'states',serial,'leaves',len(results),'nodes',sum(n for _,n in results.values()),'sample',len(sample),sum(results[k][1] for k in sample),flush=True)
