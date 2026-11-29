from pathlib import Path
import re,sys
from functools import cache
base=Path(__file__).resolve().parent
src=next((base.parent.parent/'proofs').glob('Green14*R1.H1.R2.H1.R1.H3.lean')).read_text()
prefix=src[:src.index('private def c0 :')].replace('Green14Red76And78','Green14Isolated78')
prefix=prefix[:prefix.index('This certificate')]+'''This certificate branches on the central isolated red site configuration.
The generator records each choice on a currently unhit progression.
-/'''+prefix[prefix.index('namespace OMA.')-2:]
post=src[src.index('private def LineMeets'):].replace('Green14Red76And78','Green14Isolated78').replace('.H3 :=','.H4 :=')
r0=1<<78
a0=((1<<158)-1)^sum(1<<p for p in (76,77,79,80,81))
def spread(a):return sum(1<<(5*p) for p in range(158) if a>>p&1)
post=re.sub('private def seed : State := .*',f'private def seed : State := ((mark 78,{hex(spread(a0))}),pointHits 78)',post)
post=re.sub('seed = fromBits 0x[0-9a-f]+ 0x[0-9a-f]+',f'seed = fromBits {hex(r0)} {hex(a0)}',post)
post=post.replace('h76 : S 76','h76 : ¬S 76').replace('i.val ≠ 81 →','i.val ≠ 81 → i.val ≠ 76 →')
post=re.sub(r'\(0x[0-9a-f]+ : Nat\)',f'({hex(spread(a0))} : Nat)',post)
post=post[:post.index('  apply solved S')]+'''    · exact fun h => h76 (h ▸ hx)
  exact solved S bound hn (hits_of hm) good start
'''+post[post.index('end OMA.Green14Isolated78')-1:]
raw=iter((base/'tree.bin').read_bytes());chunks=[];weights=[];cap=int(sys.argv[1])
@cache
def forb(p,q):
 return sum(1<<x for x in set([2*p-q,2*q-p]+([(p+q)//2] if (p+q)%2==0 else [])) if 0<=x<158)
def add(a,r,p):
 while r:
  b=r&-r;r-=b;a&=~forb(p,b.bit_length()-1)
 return a
def chunk(r,a,ops,n):
 refs=[];bits=0;off=0
 for op in ops:
  if op<0:
   refs.append(-op-1);op=31+len(refs)
  val,width={1:(0,1),0:(1,2),2:(3,3),3:(7,4),4:(15,5)}.get(op,((op-5)*32+31,11))
  assert val>=0 and val<2**width
  bits|=val<<off;off+=width
 tape=','.join(hex((bits>>k)&((1<<522)-1)) for k in range(0,off,512))
 names=','.join('c%d'%k for k in refs);idx=len(chunks)
 chunks.append(f'private def c{idx} : {{s : State // Closed s}} :=\n  ⟨fromBits {hex(r)} {hex(a)}, certify #[{tape}] #[{names}] (by decide +kernel)⟩\n')
 weights.append(n)
 return 1,[-idx-1]
def dfs(r,a,root=False):
 op=next(raw); n=1;ops=[]
 if op:
  p=next(raw);k,o=dfs(r|1<<p,add(a,r,p));n+=k;ops=o
  if op>=2:
   k,v=dfs(r,a&~(1<<p));n+=k;ops=[op-2]+ops+v
 if n>=cap or root:return chunk(r,a,ops,n)
 return n,ops
dfs(r0,a0,True)
post=post.replace('c147.property',f'c{len(chunks)-1}.property')
for n in (0,1,8,25):
 (base/f'Bench{n}.lean').write_text(prefix+'\n'.join(chunks[:n])+ '\nend OMA.Green14Isolated78\n')
(base/'Full.lean').write_text(prefix+'\n'.join(chunks)+post)
print('chunks',len(chunks),'bytes',(base/'Full.lean').stat().st_size,'first 8 states',sum(weights[:8]),'first 25 states',sum(weights[:25]),'max',max(weights),'unread',next(raw,None))
