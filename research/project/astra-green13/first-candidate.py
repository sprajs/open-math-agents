from pathlib import Path
import re
d=Path(__file__).resolve().parent
pol={k:m for k,m,_,_ in (map(int,row.split()) for row in (d/'policy.txt').read_text().splitlines())}
s=(d/'AutoFull.lean').read_text()
a=s.index('private def choose (v');b=s.index('private def check',a)
defs=['private def rule0 (v : Nat) := pointIndex v\n','private def rule4 (v : Nat) := pointIndex (v &&& (v-1))\n']
for m in sorted(set(pol.values())-{0,4}):
 rule=f'private def rule{m} (v : Nat) : Nat :=\n'
 for bit in (4,3,2,1,0):
  mask=sum(1<<(5*p) for p in range(158) if not ((abs(p-(m-5))//6)&(1<<bit)))
  if mask != sum(1<<(5*p) for p in range(158)):rule+=f'  let v := prefer v {hex(mask)}\n'
 defs.append(rule+'  pointIndex v\n')
s=s[:a]+'\n'.join(defs)+'\n'+s[b:]
s=s.replace('private def check :','private def check (choose : Nat → Nat) :').replace('check fuel','check choose fuel')
s=s.replace('private theorem sound (n : Nat)','private theorem sound (choose : Nat → Nat) (n : Nat)').replace('ok : check n','ok : check choose n')
s=re.sub(r'private theorem h(\d+) : Closed s(\d+) := sound 60',lambda m:f'private def h{m[1]} : Closed s{m[2]} := sound rule{pol.get(int(m[1]),0)} 60',s)
s=s.replace('ha t ht, Nat.shiftLeft_eq, Nat.testBit_two_pow, show','ha t ht, Nat.shiftLeft_eq, show')
s=s.replace('The certificate splits the upper search tree','Credit for this H4 specialization: @sprajs.\nThe certificate splits the upper search tree')
dest=d/'proofs'/'Green14.W_3_13.R1.H1.R2.H1.R1.H4.lean';dest.parent.mkdir(exist_ok=True)
dest.write_text(s)
