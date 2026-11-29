from pathlib import Path
from parts import parts
here=Path(__file__).resolve().parent
s=(here/'MaskCore.lean').read_text().replace('/- A branch','/-! A branch')
def tree(name,values):
 def make(lo,hi):
  if hi-lo==1:return hex(values[lo])
  m=(lo+hi)//2
  return '(if i < '+str(m)+' then '+make(lo,m)+' else '+make(m,hi)+')'
 return f'\nprivate def {name} (i : Nat) : Nat :=\n  '+make(0,len(values))+'\n'
for n in (201,206):
 rep={}
 for d in range(1,(n-1)//14+1):
  for a in range(n-14*d):
   m=sum(1<<i for i in {min(x,n-1-x) for x in range(a,a+15*d,d)})
   rep.setdefault(m,(m<<12)+(d<<8)+a)
 masks=sorted(rep,key=lambda v:(v.bit_count(),v))
 idx=list(map(int,(here/f'{n}-12.tree').read_text().split()))
 s+=tree(f'moves{n}',[rep[m] for m in masks])
 s+=tree(f'words{n}',[sum(x<<(10*j) for j,x in enumerate(idx[i:i+256])) for i in range(0,len(idx),256)])
 s+=f"""
private def index{n} (p : Nat) := ((words{n} (p/256) >>> (10*(p%256))) % 1024) % {len(masks)}
private def get{n} (p : Nat) := moves{n} (index{n} p)

private theorem valid{n} (p : Nat) : validMove {n} (get{n} p) = true := by
  have h : (List.range {len(masks)}).all (fun i => validMove {n} (moves{n} i)) = true := by decide +kernel
  exact List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
"""
s=s.replace('private theorem valid201','set_option maxRecDepth 50000 in\nset_option maxHeartbeats 10000000 in\nprivate theorem valid201').replace('private theorem valid206','set_option maxRecDepth 50000 in\nset_option maxHeartbeats 10000000 in\nprivate theorem valid206')
(here/'compiled-base').write_text(s)
bench=s
for target in [2,20,200]:
 p,q,rs,b=min(parts(201,12),key=lambda t:abs((t[1]-t[0])-target))
 bench+=f'\nset_option maxHeartbeats 3000000 in\nexample : walk 201 (fun p => get201 p >>> 12) 17 {rs} {b} {p} = {q} := by decide +kernel\n'
(here/'MaskBench.lean').write_text(bench+'\nend OMA.Pal15\n')
