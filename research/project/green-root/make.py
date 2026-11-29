from pathlib import Path
from collections import deque
import re
root=Path(__file__).resolve().parent
old=root.parent/'green15'
s=(old/'UnitsProof.lean').read_text()
s=s[:s.index('private def branches')]+(root/'core').read_text()+'\n'+s[s.index('private def stripe'):]
s=s.replace('private def trialCheck (s : Board) (get : Nat → Nat)', 'private def trialCheck (s : Board) (get first : Nat → Nat)')
s=s.replace('walk s (fun p => get p >>> 12) 17','verifyTree s get first 17').replace('t.pos != 0','t.pos')
s=s.replace('{n c get s}', '{n c get s first}').replace('trialCheck s get (','trialCheck s get first (').replace('trialCheck s get t','trialCheck s get first t')
s=s.replace('have he := walk_ok','have he := verifyTree_sound (first := first)').replace('(get : Nat → Nat) {k : Nat}', '(get first : Nat → Nat) {k : Nat}')
s=s.replace('trial_sound hs hw hrow hinit valid (hchecks','trial_sound (first := first) hs hw hrow hinit valid (hchecks')
def tree(name,vs):
 def make(lo,hi):
  if lo+1==hi: return hex(vs[lo])
  mid=(lo+hi)//2
  return f'(if i < {mid} then {make(lo,mid)} else {make(mid,hi)})'
 return f'private def {name} (i : Nat) : Nat :=\n  '+make(0,len(vs))+'\n'
for n in (201,206):
 w=(n+1)//2
 def fold(x):return min(x,n-1-x)
 def mask(xs):return sum(1<<x for x in set(xs))
 masks=sorted({mask(fold(a+t*d) for t in range(15)) for d in range(1,(n-1)//14+1) for a in range(n-14*d)},key=lambda x:(x.bit_count(),x))
 # The compatibility table is indexed by two red points. Bits represent forbidden points.
 pairs=[[0]*w for _ in range(w)]
 for d in range(1,(n-1)//2+1):
  for a in range(n-2*d):
   pts={fold(a+t*d) for t in range(3)}
   for x in pts:
    for y in pts:
     if x!=y or len(pts)<3:pairs[x][y]|=mask(pts-{x,y})
 initial=[pairs[x][x] for x in range(w)]
 blue=0; records=[]; trials=[]
 for line in (old/f'{n}-units.txt').read_text().splitlines():
  if line.startswith('END'):break
  x,num,*words=map(int,line.split()); start=len(records);trials.append((x,blue,start)); it=iter(words)
  def parse(bans,bl):
   idx=next(it);m=masks[idx]&~bl;children=[]
   while m:
    bit=m&-m;y=bit.bit_length()-1;m-=bit
    children.append(parse([u|v for u,v in zip(bans,pairs[y])],bl|bans[y]))
    bl|=bit
   return idx,children
  tr=parse([u|v for u,v in zip(initial,pairs[x])],blue|initial[x]); assert next(it,None) is None
  blue|=1<<x
  q=deque([tr])
  while q:
   idx,ch=q.popleft();fst=len(records)+1+len(q);records.append((idx,fst));q.extend(ch)
  assert len(records)-start==num
 def pack(seq,width):return sum(x<<(j*width) for j,x in enumerate(seq))
 bases=[]; data=[]
 for i in range(0,len(records),16):
  page=records[i:i+16];base=page[0][1];bases.append(base)
  for idx,first in page:
   assert 0<=first-base<256
   data.append(idx+((first-base)<<10))
 # base values are monotone except the next trial begins a fresh BFS, still adjacent to previous end.
 blocks=[pack(data[i:i+64],18) for i in range(0,len(data),64)]
 bs=[pack(bases[i:i+64],16) for i in range(0,len(bases),64)]
 st=s.index(f'private def words{n}');en=s.index(f'private def trial{n}',st)
 s=s[:st]+tree('words'+str(n),blocks)+tree('pages'+str(n),bs)+s[en:]
 st=s.index(f'private def index{n}');en=s.index(f'private def get{n}',st)
 s=s[:st]+f'private def record{n} (p : Nat) := (words{n} (p/64) >>> (18*(p%64))) % 262144\nprivate def first{n} (p : Nat) := ((pages{n} (p/1024) >>> (16*((p/16)%64))) % 65536) + record{n} p / 1024\nprivate def index{n} (p : Nat) := record{n} p % 1024 % {len(masks)}\n'+s[en:]
 s=s.replace(f'board{n} get{n} (',f'board{n} get{n} first{n} (')
 # aggregate row tests by reflection
 start=s.index(f'  change x < {w} at hx'); end=s.index('\n\n',start)
 s=s[:start]+f'  have h : (List.range {w}).all (checkedRow {n} board{n}) = true := by decide +kernel\n  exact List.all_eq_true.mp h x (List.mem_range.mpr hx)'+s[end:]
(root/'BFS.lean').write_text(s)
q=s[:s.index('private def moves201')]
(root/'Core.lean').write_text(q+'\nend OMA.Pal15\n')
