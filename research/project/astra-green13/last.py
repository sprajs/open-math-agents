from pathlib import Path
import re
d=Path(__file__).resolve().parent
pol={k:m for k,m,_,_ in (map(int,row.split()) for row in (d/'policy.txt').read_text().splitlines())}
s=(d/'AutoFull.lean').read_text()
a=s.index('private def choose (v');b=s.index('private def check',a)
defs=['private def rule0 (v : Nat) := pointIndex v\n','private def rule4 (v : Nat) := pointIndex (v &&& (v-1))\n',
'''private def skip (v : Nat) := let w := v &&& (v-1); if w = 0 then v else w
''']
for m in sorted(set(pol.values())-{0,4}):
 rule=f'private def rule{m} (v : Nat) : Nat :=\n'
 if m>=250:
  for j in range(m-250):rule+='  let v := skip v\n'
 elif m>=200:
  i=m-200;ctr=i%8*20+8;rad=(i//8%3+1)*12
  mask=sum(1<<(5*p) for p in range(158) if abs(p-ctr)<=rad)
  rule+=f'  let v := prefer v {hex(mask)}\n'
  if i>=24:
   mask=sum(1<<(5*p) for p in range(158) if p>ctr)
   rule+=f'  let v := prefer v {hex(mask)}\n'
 else:
  for bit in (4,3,2,1,0):
   mask=sum(1<<(5*p) for p in range(158) if not ((abs(p-(m-5))//6)&(1<<bit)))
   if mask != sum(1<<(5*p) for p in range(158)):rule+=f'  let v := prefer v {hex(mask)}\n'
 defs.append(rule+'  pointIndex v\n')
s=s[:a]+'\n'.join(defs)+'\n'+s[b:]
s=s.replace('private def check :','private def check (choose : Nat → Nat) :').replace('check fuel','check choose fuel')
s=s.replace('private theorem sound (n : Nat)','private theorem sound (choose : Nat → Nat) (n : Nat)').replace('ok : check n','ok : check choose n')
leaves=set()
def leaf(m):
 k=int(m[1]);leaves.add(k)
 return f'private def h{k} : {{s : State // Closed s}} := ⟨s{k}, sound rule{pol.get(k,0)} 60 s{k} (by decide +kernel)⟩'
s=re.sub(r'private theorem h(\d+) : Closed s\d+ := sound 60 s\d+ \(by decide \+kernel\)',leaf,s)
def h(k):return 'h'+k+('.property' if int(k) in leaves else '')
s=re.sub(r'(:= both \d+) h(\d+) h(\d+)',lambda m:f'{m[1]} {h(m[2])} {h(m[3])}',s)
s=s.replace('ha t ht, Nat.shiftLeft_eq, Nat.testBit_two_pow, show','ha t ht, Nat.shiftLeft_eq, show')
s=s.replace('The certificate splits the upper search tree','Credit for this H4 specialization: @sprajs.\nThe certificate splits the upper search tree')
dest=d/'proofs'/'Green14.W_3_13.R1.H1.R2.H1.R1.H4.lean'
dest.write_text(s)
print('bytes',dest.stat().st_size,'leaves',len(leaves))
