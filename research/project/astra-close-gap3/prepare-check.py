from pathlib import Path
import re
d=Path(__file__).resolve().parent
f=next((d/'proofs').glob('*.lean'));s=f.read_text()
s=s.replace('private theorem g','set_option maxRecDepth 8000 in\nprivate theorem g')
f.write_text(s)
# Generate a computable list of every exact checking obligation. A single native
# proof of the list grounds a complete focused preflight, including all assembly.
pat=r'private def h(\d+) : \{s : St // Closed s\} := ⟨s(\d+), checked rule(\d+) 70 _ \(by decide \+kernel\)⟩'
matches=list(re.finditer(pat,s))
assert matches
first=matches[0].start()
chunks=[matches[i:i+32] for i in range(0,len(matches),32)]
repls={}
extra=''
for j,ms in enumerate(chunks):
 vals=[f'check rule{m[3]} 70 s{m[2]}' for m in ms]
 extra+=f'private def obligations{j} : List Bool := ['+', '.join(vals)+']\n'
 extra+=f'private theorem replay{j} : obligations{j}.all id = true := by native_decide\n'
 for i,m in enumerate(ms):
  # An indexed membership proof here only reduces list structure.
  repls[m[0]]=m[0].replace('(by decide +kernel)',f'((List.all_eq_true.mp replay{j}) _ (List.getElem_mem (l := obligations{j}) (n := {i}) (by decide)))')
ns=s[:first]+extra+s[first:]
for a,b in repls.items(): ns=ns.replace(a,b)
(d/'ExactNative.lean').write_text(ns)
print('lean bytes',len(s.encode()),'obligations',len(matches),'chunks',len(chunks))
