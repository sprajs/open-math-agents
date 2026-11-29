from pathlib import Path

path=Path('.oma/fresh-nov29/proofs/oeis-a394957.R1.H1.lean')
s=path.read_text().split('end OMA.PascalSums')[0]
for lo in range(0,401,16):
    length=min(16,401-lo)
    s+=f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows{lo} : ∀ i : Fin {length}, verified ({lo} + i.val) = true := by
  decide +kernel

'''
s+='''end OMA.PascalSums

open OMA.PascalSums in
theorem OMA.solution : OMA.R_oeis_a394957_R1.H1 := by
  intro n hn hcard
  apply of_verified _ hcard
'''
for lo in range(0,400,16):
    s+=f'''  by_cases h{lo} : n < {lo+16}
  · have h := rows{lo} ⟨n - {lo}, by omega⟩
    rwa [show {lo} + n - {lo} = n by omega] at h
'''.replace(f'{lo} + n - {lo}',f'{lo} + (n - {lo})')
s+='''  have he : n = 400 := by omega
  subst n
  exact rows400 0
'''
path.write_text(s)
