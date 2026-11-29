from pathlib import Path
import re
p=Path(__file__).parent
code=(p/'last.py').read_text().replace("'policy.txt'","'policy-cost.txt'").replace("dest=d/'proofs'/'Green14.W_3_13.R1.H1.R2.H1.R1.H4.lean'","dest=d/'CostRaw.lean'")
exec(compile(code,str(p/'last.py'),'exec'),{'__file__':str(p/'last.py')})
s=(p/'CostRaw.lean').read_text()
s=s[:s.index('private def seed : State')]+(p/'tail.part').read_text()
s=s.replace('OMAReductions.R_Green14_W_3_13_R1_H1_R2_H1_R1','OMAReductions.R_Green14_W_3_13_R1_H2_R1')
leaves=list(re.finditer(r'^private def h\d+ : \{s : State // Closed s\} :=.*$',s,re.M))
sample=[m.group(0) for m in leaves[::max(1,len(leaves)//24)][:24]]
(p/'CostCandidate.lean').write_text(s)
(p/'SampleCost.lean').write_text(s[:leaves[0].start()]+'\n'.join(sample)+'\nend OMA.Green14Isolated78\n')
print('bytes',len(s.encode()))
