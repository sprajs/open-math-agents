from pathlib import Path
from collections import deque
from re import sub
A=Path(__file__).resolve().parent; P=A.parent/'green15'
s=(P/'UnitsProof.lean').read_text()
s=s[:s.index('private def branches (')]+(A/'replace.leanfrag').read_text()+'\n'+s[s.index('private def stripe ('):]
s=s.replace('private def trialCheck (s : Board) (get : Nat → Nat)','private def trialCheck (s : Board) (children get : Nat → Nat)').replace('walk s (fun p => get p >>> 12) 17','walkB s (fun p => get p >>> 12) children 17').replace('t.pos != 0','t.pos').replace('{n c get s}', '{n c get s children}').replace('trialCheck s get', 'trialCheck s children get').replace('have he := walk_ok','have he := walkB_ok').replace('      17 (s.initial','      children 17 (s.initial').replace('(s : Board) (get : Nat → Nat) {k','(s : Board) (children get : Nat → Nat) {k')
def lookup(name,arr):
 def go(a,b):
  if b==a+1:return arr[a]
  c=(a+b)//2
  return f'(if i<{c} then {go(a,c)} else {go(c,b)})'
 return f'private def {name} (i : Nat) :=\n  '+go(0,len(arr))+'\n'
for n in [201,206]:
 k=(n+1)//2; masks=set()
 pair=[[0]*k for x in range(k)]
 for length in [3,15]:
  for d in range(1,(n-1)//(length-1)+1):
   for a in range(n-(length-1)*d):
    I={min(x,n-1-x) for x in range(a,a+length*d,d)}
    if length==15: masks.add(sum(1<<x for x in I));continue
    for x in I:
     for y in I:
      if x!=y or len(I)<3:pair[x][y]|=sum(1<<z for z in I-{x,y})
 masks=sorted(masks,key=lambda m:(m.bit_count(),m))
 files=(P/f'{n}-units.txt').read_text().splitlines()
 roots=[]; units=[]; black=0
 def read(rs,blue,it):
  id=next(it);m=masks[id]&~blue
  nodes=[]
  while m:
   b=m&-m;x=b.bit_length()-1;m^=b; bb=blue|pair[x][x]
   for y in rs:bb|=pair[x][y]
   nodes.append(read(rs+[x],bb,it))
   blue|=b
  return (id,nodes)
 for line in files:
  if line.startswith('END'):break
  x,z,*ids=map(int,line.split())
  it=iter(ids)
  roots.append(read([x],black|pair[x][x],it));assert next(it,None)==None
  units.append((x,black,len(units)));black|=1<<x
 queue=deque(roots); ds=[]; ptrs=[]
 while queue:
  v,cs=queue.popleft()
  ds.append(v);ptrs.append(len(ds)+len(queue) if cs else 0)
  queue.extend(cs)
 gs=32
 moves=[];ptbases=[];ptwords=[]
 for p in range(0,len(ds),gs):
  pbase=min((v for v in ptrs[p:p+gs] if v),default=0)
  offs=[max(v-pbase,0) for v in ptrs[p:p+gs]]; assert max(offs)<256
  ptbases.append(hex(pbase));ptwords.append(hex(sum(v<<(8*j) for j,v in enumerate(offs))))
  moves.append(hex(sum(v<<(10*j) for j,v in enumerate(ds[p:p+gs]))))
 def big(name,vals,bw):
  span=256
  return lookup(name,[hex(sum(v<<(bw*j) for j,v in enumerate(vals[p:p+span]))) for p in range(0,len(vals),span)])
 # organize large 1024-bit grouped data for moves and for offsets
 entry=big(f'words{n}',ds,10)+big(f'offsets{n}',[max(v-int(ptbases[i//gs],16),0) for i,v in enumerate(ptrs)],8)+big(f'bases{n}',[int(v,16) for v in ptbases],16)
 entry+=f'private def children{n} (p : Nat) := ((bases{n} (p/8192) >>> (16*((p/32)%256)))%65536) + ((offsets{n} (p/256) >>> (8*(p%256)))%256)\n'
 entry+=lookup(f'trial{n}', ['(⟨'+','.join(map(hex,t))+'⟩ : Trial)' for t in units])
 s=s[:s.index(f'private def words{n}')]+entry+s[s.index(f'private def index{n}'):]
 s=s.replace(f'trialCheck board{n} get{n}',f'trialCheck board{n} children{n} get{n}').replace(f'by_trials board{n} get{n}',f'by_trials board{n} children{n} get{n}')
 print(n,len(ds),max(ptrs),max((int(v,16).bit_length() for v in ptwords)))
(A/'Alt.lean').write_text(s)
core=s[:s.index('private def stripes')] + '\nend OMA.Pal15\n'
(A/'Base.lean').write_text(core)
