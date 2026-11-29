from pathlib import Path
import re
p=Path(__file__).resolve().parent
blocks=[]
for n in [180,181]:
 f=next((p/f'n{n}'/'depth7/proofs').glob('*.lean'))
 s=f.read_text()
 s=s[s.index(f'namespace OMA.Middle{n}'):]
 s=s.replace(' theorem result :=', f' theorem result : ∀ c : Nat → Bool, c {86 if n == 180 else 87} = true → c 93 = true → (∀ q, {86 if n == 180 else 87} < q → q < 93 → c q = false) → Goal {n} c :=')
 s=s.replace('private theorem g','set_option maxRecDepth 8000 in\nprivate theorem g')
 blocks.append(s)
out='import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R2\n\n'
out+='''/-!
# Two centered intervals for W(3,14)

Each case follows from a finite arithmetic-progression certificate. The two
red endpoints and the blue interval between them are reflection invariant.
The branch verifier checks every arithmetic-progression witness and finite
search decision in Lean. Its geometry and reflection arguments adapt the
checked gap-three and adjacent-window proofs by sprajs, anmolspace and nijv.
-/
\n'''
out+='\n'.join(blocks)
out+='''
theorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2.H2 := by
  intro c p cases leftRed rightRed gap _
  rcases cases with rfl | rfl
  · exact OMA.Middle181.result c leftRed rightRed gap
  · exact OMA.Middle180.result c leftRed rightRed gap
'''
f=p/'proofs/Green14.W_3_14.R1.H1.R1.H2.R2.H2.lean';f.parent.mkdir(exist_ok=True);f.write_text(out)
(p/'DeepNative.lean').write_text(out.replace('by decide +kernel','by native_decide'))
print('bytes',len(out.encode()))
