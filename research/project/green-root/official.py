from pathlib import Path
p=Path(__file__).resolve().parents[2]
target=p/'proofs/Green14.W_3_15.R2.H1.lean'
prior=p/'.oma/green-root/pre-resume.lean'
if not prior.exists():prior.write_bytes(target.read_bytes())
s=(p/'.oma/green15/GeometryPacked.lean').read_text()
for n,k in [(201,79),(206,85)]:
 w=(n+1)//2
 start=s.index(f'  change x < {w} at hx');end=s.index('\n\n',start)
 s=s[:start]+f'  have h : (List.range {w}).all (checkedRow {n} board{n}) = true := by decide +kernel\n  exact List.all_eq_true.mp h x (List.mem_range.mpr hx)'+s[end:]
 start=s.index('  fin_cases i <;>',s.index(f'private theorem checks{n}'));end=s.index('\n',start)
 g=(k+7)//8
 s=s[:start]+f'''  have grouped (b : Fin {g}) :
      (List.range 8).all (fun j => trialCheck board{n} get{n} (trial{n} (8*b.val+j))) = true := by
    fin_cases b <;> as_aux_lemma => decide +kernel
  have hb : i.val / 8 < {g} := by omega
  have h := List.all_eq_true.mp (grouped ⟨i.val / 8, hb⟩) (i.val % 8)
    (List.mem_range.mpr (Nat.mod_lt i.val (by decide)))
  change trialCheck board{n} get{n} (trial{n} (8*(i.val/8)+i.val%8)) = true at h
  rwa [Nat.div_add_mod] at h'''+s[end:]
s=s.replace('a third whenever the three positions form an arithmetic progression. -/', '''a third whenever the three positions form an arithmetic progression.

The trials assume one additional red position at a time. When its search
tree closes, that position is forced blue in subsequent trials. The last
step checks that the forced positions cover a full length-fifteen
progression. The packed search hints are validated by the Lean kernel. -/''')
target.write_text(s)
