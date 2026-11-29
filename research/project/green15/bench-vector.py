from pathlib import Path
from parts import parts
from rows import table,encode
here=Path(__file__).resolve().parent
s=(here/'Vector.lean').read_text().replace('/- A branch','/-! A branch')
s+='''
private def stripe (step len : Nat) := ((1 <<< (step*len))-1) / ((1 <<< step)-1)
private def stripes (width : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d =>
    let u := (d >>> 14) % 8
    let step := if u=0 then width-1 else if u=1 then width+1 else if u=2 then width-2
      else if u=3 then width+2 else if u=4 then 2*width-1 else if u=5 then 2*width+1
      else if u=6 then width else 1
    let m := stripe step ((d >>> 17)%128)
    Nat.lor (m <<< (d%16384)) (stripes width k (d >>> 24))
'''
def tree(name,ls):
 def tr(lo,hi):
  if hi-lo==1:return ls[lo]
  mid=(lo+hi)//2
  return f'(if x<{mid} then {tr(lo,mid)} else {tr(mid,hi)})'
 return f'\nprivate def {name} (x : Nat) := '+tr(0,len(ls))+'\n'
for n in (201,206):
 k=(n+1)//2; tab=table(n);r=encode(n)
 s+=tree(f'rows{n}',[f'stripes {k} {len(rr)} '+hex(sum((p+(j<<14)+(l<<17))<<(24*i) for i,(p,j,l) in enumerate(rr))) for rr in r])
 init=sum(tab[y][y]<<(k*y) for y in range(k))
 s+=f'\nprivate def board{n} : Board := ⟨{k},rows{n},{hex(init)}⟩\n'
base=(here/'compiled-base').read_text();s+=base[base.index('private def moves201'):]
(here/'vectorbase').write_text(s)
s=s[:s.index('private def moves206')]
for t in [3,20,100,250]:
 p,q,rs,b=min(parts(201,12),key=lambda r:abs(r[1]-r[0]-t))
 vec='board201.initial'
 for x in rs:vec=f'({vec} ||| rows201 {x})'
 s+=f'\nset_option profiler true in\nprivate theorem bench{t} : walk board201 (fun p => get201 p >>> 12) 17 {vec} {b} {p} = {q} := by decide +kernel\n'
(here/'VBench.lean').write_text(s+'\nend OMA.Pal15\n')
