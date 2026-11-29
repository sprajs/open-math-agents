from pathlib import Path
here=Path(__file__).resolve().parent
s=(here/'FastCore.lean').read_text()
s=s.replace('/- A branch','/-! A branch')
s+="""
private def decode (blocks : Nat → Nat) (pos : Nat) : Nat × Nat :=
  let word := (blocks (pos/384)) >>> (12*(pos%384))
  (word % 256, (word >>> 8) % 16)
"""
for n in (201,206):
    rep={}
    for d in range(1,(n-1)//14+1):
        for a in range(n-14*d):
            mask=sum(1<<i for i in {min(x,n-1-x) for x in range(a,a+15*d,d)})
            rep.setdefault(mask,a+d*256)
    clauses=sorted(rep, key=lambda v:(v.bit_count(),v))
    indices=list(map(int,(here/f'{n}-12.tree').read_text().split()))
    words=[rep[clauses[i]] for i in indices]
    blocks=[hex(sum(x<<(12*j) for j,x in enumerate(words[i:i+384]))) for i in range(0,len(words),384)]
    def tree(lo,hi):
        if hi-lo==1:return blocks[lo]
        m=(lo+hi)//2
        return f'(if i < {m} then {tree(lo,m)} else {tree(m,hi)})'
    s+=f'\nprivate def data{n} (i : Nat) : Nat :=\n  '+tree(0,len(blocks))+'\n'
local=s
s+='\nend OMA.Pal15\n\nopen OMA.Pal15\n\ntheorem OMA.solution : OMA.R_Green14_W_3_15_R2.H1 := by\n  intro n hn c hs\n  rcases hn with rfl | rfl\n'
for n in (201,206):
    s+=f'  · apply certified (decode data{n}) _ c hs\n    decide +kernel\n'
s=s.replace('theorem OMA.solution','set_option maxRecDepth 300000 in\nset_option maxHeartbeats 200000000 in\ntheorem OMA.solution')
(here/'Fast.lean').write_text(s)
local+='\n#eval walk 201 (geometry 201) (decode data201) 17 [] 0 0\n#eval walk 206 (geometry 206) (decode data206) 17 [] 0 0\nend OMA.Pal15\n'
(here/'FastTest.lean').write_text(local)
