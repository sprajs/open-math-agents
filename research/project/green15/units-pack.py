from pathlib import Path
from board import clauses
here=Path(__file__).resolve().parent
s=(here/'vectorbase').read_text().split('private def moves201')[0]+(here/'units-core').read_text()
def tree(name,typ,entries):
 def mk(lo,hi):
  if hi-lo==1:return entries[lo]
  j=(lo+hi)//2
  return f'(if i < {j} then {mk(lo,j)} else {mk(j,hi)})'
 return f'\nprivate def {name} (i : Nat) : {typ} :=\n  '+mk(0,len(entries))+'\n'
replay=''
for n in (201,206):
 k=(n+1)//2;rep={}
 for d in range(1,(n-1)//14+1):
  for a in range(n-14*d):
   m=sum(1<<i for i in {min(x,n-1-x) for x in range(a,a+15*d,d)})
   rep.setdefault(m,(m<<12)+(d<<8)+a)
 masks=sorted(rep,key=lambda m:(m.bit_count(),m));K=len(masks)
 ts=[];ids=[];b=0;endId=0
 for line in (here/f'{n}-units.txt').read_text().splitlines():
  if line.startswith('END'):endId=int(line.split()[1]);break
  x,nn,*nodes=map(int,line.split());assert nn==len(nodes)
  ts.append((x,b,len(ids)));ids+=nodes;b|=1<<x
 s+=tree(f'moves{n}','Nat',[hex(rep[m]) for m in masks])
 s+=tree(f'words{n}','Nat',[hex(sum(x<<(10*j) for j,x in enumerate(ids[i:i+256]))) for i in range(0,len(ids),256)])
 s+=tree(f'trial{n}','Trial',['⟨'+','.join(hex(v) for v in t)+'⟩' for t in ts])
 s+=f"""
private def index{n} (p : Nat) := ((words{n} (p/256) >>> (10*(p%256))) % 1024) % {K}
private def get{n} (p : Nat) := moves{n} (index{n} p)
private def final{n} := {hex(rep[masks[endId]])}
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem valid{n} (p : Nat) : validMove {n} (get{n} p) = true := by
  have h : (List.range {K}).all (fun i => validMove {n} (moves{n} i)) = true := by decide +kernel
  exact List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem rowsOk{n} (x : Nat) (hx : x < board{n}.width) : checkedRow {n} board{n} x = true := by
  change x < {k} at hx
  lift x to Fin {k} using hx
  fin_cases x <;> as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checks{n} (i : Fin {len(ts)}) : trialCheck board{n} get{n} (trial{n} i) = true := by
  fin_cases i <;> as_aux_lemma => decide +kernel
"""
 replay+=f'\n#eval (List.range {len(ts)}).filter (fun i => !trialCheck board{n} get{n} (trial{n} i))\n'
s+='\nend OMA.Pal15\nopen OMA.Pal15\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 20000000 in\ntheorem OMA.solution : OMA.R_Green14_W_3_15_R2.H1 := by\n  intro n hn c hs\n  rcases hn with rfl | rfl\n'
for n,k in [(201,79),(206,85)]:
 s+=f'  · exact by_trials board{n} get{n} (fun i : Fin {k} => trial{n} i) rowsOk{n} (by decide +kernel) valid{n} checks{n} final{n} (by decide +kernel) (by decide +kernel) c hs\n'
(here/'UnitsProof.lean').write_text(s)
import re
test=s.split('end OMA.Pal15')[0];test=re.sub(r'set_option maxRecDepth [^\n]+ in\nset_option maxHeartbeats [^\n]+ in\nprivate theorem (?:rowsOk|checks|valid)\d+.*?(?=\n(?:private def|set_option|$))','',test,flags=re.S)
(here/'UnitsReplay.lean').write_text(test+replay+'\nend OMA.Pal15\n')
