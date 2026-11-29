from pathlib import Path
import re
here=Path(__file__).parent
s=(here.parent/'fast/proofs/Green14.W_3_13.R1.H2.R1.H1.lean').read_text()
pat=r'private def h(\d+) : \{s : St // Closed s\} := ⟨s(\d+), checked (rule\d+) (\d+) _ \(by decide \+kernel\)⟩'
def replace(m):
 k,state,rule,fuel=m.groups()
 return f'private theorem v{k} : check {rule} {fuel} s{state} = true := by decide +kernel\nprivate def h{k} : {{s : St // Closed s}} := ⟨s{state}, checked {rule} {fuel} s{state} v{k}⟩'
s,n=re.subn(pat,replace,s)
out=here/'proofs/Green14.W_3_13.R1.H2.R1.H1.lean';out.write_text(s)
(here/'WholeNative.lean').write_text(s.replace('by decide +kernel','by native_decide'))
base=(here.parent/'fast/Sample.lean').read_text()
base,n2=re.subn(pat,replace,base)
(here/'Sample.lean').write_text(base)
print('bytes',len(s.encode()),'opaque tests',n,'sample tests',n2)
