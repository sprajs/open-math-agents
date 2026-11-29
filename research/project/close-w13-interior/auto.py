from pathlib import Path
import re,sys
base=Path(__file__).resolve().parent
src=(base/'Full.lean').read_text()
prefix=src[:src.index('private def matchGate')]+src[src.index('private def firstSlot'):src.index('private def dropPoints')]
prefix=prefix.replace('# Red sites 76 and 78 in the 158-site coloring','# An isolated red site at 78 in the 158-site coloring')
prefix=prefix.replace('This certificate branches on the central isolated red site configuration.\nThe generator records each choice on a currently unhit progression.','The certificate splits the upper search tree into independent subtrees. Each subtree\nchecks both colors for a candidate on a progression with the fewest available sites.')
# prefer red choices close to the anchor, with ties resolved by position
prefix+='\nprivate def prefer (v m : Nat) : Nat :=\n  let u := v &&& m\n  if u = 0 then v else u\n\nprivate def choose (v : Nat) : Nat :=\n'
for i in (3,2,1,0):
 mask=sum(1<<(5*p) for p in range(158) if (abs(p-78)//6)&(1<<i)==0)
 prefix+=f'  let v := prefer v {hex(mask)}\n'
prefix+='''  pointIndex v

private def check : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let rest := pattern (selectSlot s) &&& s.1.2
    if rest = 0 then true else
      let p := pointIndex rest
      if rest = 1 <<< (5*p) then check fuel (leftStep s p) else
        let q := choose rest
        check fuel (leftStep s q) && check fuel (rightStep s q)

private theorem both {s : State} (q : Nat) (hl : Closed (leftStep s q))
    (hr : Closed (rightStep s q)) : Closed s := by
  intro R bound hn hit hs ha
  by_cases h : R q
  · exact hl R bound hn hit (join_good hs (mark_good hn h (bound _ h))) (add_safe hs ha h)
  · exact hr R bound hn hit hs (erase_safe ha h)

private theorem sound (n : Nat) (s : State) (ok : check n s = true) : Closed s := by
  induction n generalizing s with
  | zero => simp [check] at ok
  | succ n ih =>
    simp only [check] at ok
    split at ok
    · rename_i hz
      intro R bound hn hit hs ha
      obtain ⟨t, hb, ht⟩ := hit (selectSlot s)
      have h : (pattern (selectSlot s) &&& s.1.2).testBit (5*t) = true := by simp [hb, ha t ht]
      simp [hz] at h
    · split at ok
      · rename_i he
        intro R bound hn hit hs ha
        obtain ⟨t, hb, ht⟩ := hit (selectSlot s)
        have h : (pattern (selectSlot s) &&& s.1.2).testBit (5*t) = true := by simp [hb,ha t ht]
        rw [he, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
        let p := pointIndex (pattern (selectSlot s) &&& s.1.2)
        have hp : R p := (show t = p by have := of_decide_eq_true h; dsimp [p]; omega) ▸ ht
        exact ih _ ok R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
      · exact both _ (ih _ (Bool.and_eq_true_iff.mp ok).1) (ih _ (Bool.and_eq_true_iff.mp ok).2)

'''
prefix+=src[src.index('private def densePoint'):src.index('private def c0 :')]
raw=(base/'buckets.bin').read_bytes();sizes={};ends={}
def count(i):
 op=raw[i];j=i+1;n=1
 if op:
  k,j=count(j+1);n+=k
  if op>=2:k,j=count(j);n+=k
 if n>=300:sizes[i]=n;ends[i]=j
 return n,j
count(0)
def size(i):
 if i in sizes:return sizes[i],ends[i]
 return count(i)
from functools import cache
@cache
def forbidden(p,q):return sum(1<<t for t in set([2*p-q,2*q-p]+([(p+q)//2] if (p+q)%2==0 else [])) if 0<=t<158)
def add(a,r,p):
 for q in range(158):
  if r>>q&1:a&=~forbidden(p,q)
 return a
front=[];states=[];leaves=[];comb=[];bench=[];visitN=[];cap=int(sys.argv[1])
def dfs(i,r,a,parent):
 n,j=size(i) if i is not None else (1,0)
 k=len(states);states.append('private def s%d := %s\n'%(k,parent))
 if n<=cap:
  leaves.append(f'private theorem h{k} : Closed s{k} := sound 60 s{k} (by decide +kernel)\n')
  if i is not None:bench.append((n,r,a));front.append((k,r,a,n))
  visitN.append(n)
 else:
  q=raw[i+1];u=dfs(i+2,r|1<<q,add(a,r,q),f'leftStep s{k} {q}')
  v=dfs(size(i+2)[1] if raw[i]>=2 else None,r,a&~(1<<q),f'rightStep s{k} {q}')
  comb.append(f'private theorem h{k} : Closed s{k} := both {q} h{u} h{v}\n')
 return k
r=1<<75;a=(1<<158)-1-sum(1<<p for p in (76,77,78,79,80,81))
dfs(0,r,a,f'fromBits {hex(r)} {hex(a)}')
suffix=src[src.index('private def LineMeets'):].replace('c785.property','h0')
(base/'AutoFull.lean').write_text(prefix+''.join(states)+'\n'+''.join(leaves)+''.join(comb)+suffix)
b='';n=0
for k,(w,r,a) in enumerate(bench):
 if w<30:continue
 n+=w;b+=f'private theorem b{k} : Closed (fromBits {hex(r)} {hex(a)}) := sound 60 _ (by decide +kernel)\n'
 if n>40000:break
(base/'AutoBench.lean').write_text(prefix+b+'end OMA.Green14Isolated78\n')
print('total states',len(states),'leaves',len(leaves),'bench nodes',n,'bench declarations',b.count('private theorem'), 'full size',(base/'AutoFull.lean').stat().st_size)

(base/'frontier.txt').write_text(''.join('%d %d %d %d\n'%v for v in front))
