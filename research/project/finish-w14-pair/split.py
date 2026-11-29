from pathlib import Path
import re
d=Path(__file__).resolve().parent
src=(d/'proofs/Green14.W_3_14.R1.H1.R1.H2.R2.H4.lean').read_text()
base=src.split('private def s0 :=')[0]
a=base.index('private theorem proveTarget');b=base.index('private def rule',a)
base=base[:a]+base[b:]
base=base.replace('import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R2','import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1',1)
states=re.findall(r'^private def s(\d+) := .*\n',src,re.M)
blocks=list(re.finditer(r'(?:set_option maxRecDepth 8000 in\nset_option maxHeartbeats 0 in\n)?private (?:def|theorem) ([sh])(\d+)\b[^\n]*\n',src))
for case,lo,hi,left,right in [(1,0,591,87,95),(2,591,10**8,88,97)]:
 text=base+''.join(m[0] for m in blocks if lo<=int(m[2])<hi)
 rs=f'[{left},{right}]';bs='['+','.join(map(str,range(left+1,right)))+']'
 text+='''\nset_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem closeTarget : OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1.H'''+str(case)+f''' := by
  intro c anchor red gap
  apply forceKnown {rs} {bs} h{lo}
  · intro i hi
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨by decide, anchor⟩
    · exact ⟨by decide, red⟩
  · intro i hi hred
    have bounds : {left} < i ∧ i < {right} := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
      omega
    exact Bool.false_ne_true ((gap i bounds.1 bounds.2).symm.trans hred.2)

end OMA.LastPair

theorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1.H{case} :=
  OMA.LastPair.closeTarget
'''
 target=d/'split/proofs'/f'Green14.W_3_14.R1.H1.R1.H2.R2.H4.R1.H{case}.lean'
 target.write_text(text)
 (d/'split'/f'Native{case}.lean').write_text(text.replace('by decide +kernel','by native_decide'))
 print(target,len(text.encode()))
