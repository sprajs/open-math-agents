from pathlib import Path
here=Path(__file__).resolve().parent
s=(here/'core').read_text()
s=s.replace('/- A branch','/-! A branch')
s+="""
private def decode (blocks : Array Nat) (pos : Nat) : Nat × Nat :=
  let word := (blocks[pos/96]?.getD 0) >>> (12*(pos%96))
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
    blocks=[hex(sum(x<<(12*j) for j,x in enumerate(words[i:i+96]))) for i in range(0,len(words),96)]
    s+=f'\nprivate def data{n} : Array Nat := #[\n  '+',\n  '.join(blocks)+']\n'
local=s
s+='\nend OMA.Pal15\n\nopen OMA.Pal15\n\ntheorem OMA.solution : OMA.R_Green14_W_3_15_R2.H1 := by\n  intro n hn c hs\n  rcases hn with rfl | rfl\n'
for n in (201,206):
    s+=f'  · apply certified (decode data{n}) _ c hs\n    decide +kernel\n'
s=s.replace('theorem OMA.solution','set_option maxRecDepth 300000 in\nset_option maxHeartbeats 200000000 in\ntheorem OMA.solution')
(here.parent.parent/'proofs/Green14.W_3_15.R2.H1.lean').write_text(s)
local+='\n#eval walk 201 (table 201) (decode data201) 17 [] 0 0\n#eval walk 206 (table 206) (decode data206) 17 [] 0 0\nend OMA.Pal15\n'
(here/'Test.lean').write_text(local)
