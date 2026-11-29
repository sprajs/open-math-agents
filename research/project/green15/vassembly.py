from pathlib import Path
from parts import parts
here=Path(__file__).resolve().parent
s=(here/'vectorbase').read_text()

s=s.replace('simp_all [Rule.Good]','simp_all')
s+=(here/'vcut').read_text()
def decision(rows, expr):
 def f(lo,hi):
  if hi-lo==1:return expr(lo,rows[lo])
  m=(lo+hi)//2
  return f'(if i < {rows[m][0]} then {f(lo,m)} else {f(m,hi)})'
 return f(0,len(rows))
for n,level in [(201,2),(206,3)]:
 records=sorted((p,q,sum((x+1)<<(7*i) for i,x in enumerate(rs)),b) for p,q,rs,b in parts(n,12) if len(rs)==level)
 size=len(records)
 s+=f'\nprivate def record{n} (i : Nat) : Entry :=\n  '+decision([(j,*row) for j,row in enumerate(records)],lambda i,row:'⟨'+','.join(hex(t) for t in row[1:])+'⟩')+'\n'
 s+=f'\nprivate def key{n} (i : Nat) : Fin {size} :=\n  '+decision(records,lambda i,row:str(i))+'\n'
 s+=f"""
set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem rowsOk{n} (x : Nat) (hx : x < board{n}.width) : checkedRow {n} board{n} x = true := by
  change x < {(n+1)//2} at hx
  lift x to Fin {(n+1)//2} using hx
  fin_cases x <;> as_aux_lemma => decide +kernel
"""
 s+=f"""
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem checks{n} (i : Fin {size}) : ValidEntry board{n} get{n} (record{n} i) := by
  unfold ValidEntry
  fin_cases i <;> as_aux_lemma => decide +kernel
"""
s+='\nend OMA.Pal15\nopen OMA.Pal15\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 30000000 in\ntheorem OMA.solution : OMA.R_Green14_W_3_15_R2.H1 := by\n  intro n hn c hs\n  rcases hn with rfl | rfl\n'
for n,d in [(201,2),(206,3)]:
 s+=f'  · apply combined board{n} get{n} (fun p => record{n} (key{n} p)) rowsOk{n} (by decide +kernel) valid{n} (fun p => checks{n} (key{n} p)) {d} _ c hs\n    decide +kernel\n'
(here/'VAssembled.lean').write_text(s)
