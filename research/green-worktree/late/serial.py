from pathlib import Path
import re,sys
d=Path(__file__).resolve().parent
for case in map(int,sys.argv[1:]):
 f=next((d/'check/proofs').glob('*'+(f'.H3.R1.H{case}.lean' if case else '.H1.R1.H3.lean')))
 s=f.read_text();(d/f'parallel{case}.lean').write_text(s)
 pat=r'private theorem v(\d+) : check (r\d+) 70 (s\d+) = true := by decide \+kernel'
 vals={}
 def rep(m):
  n,r,st=m.groups();vals[n]=st
  return f'private def v{n} : {{s : St // Closed s}} := ⟨{st}, checked {r} 70 _ (by decide +kernel)⟩'
 s,n=re.subn(pat,rep,s);assert n
 s=re.sub(r'\(checked _ _ _ v(\d+)\)',r'v\1.2',s)
 f.write_text(s)
 print(case,n)
