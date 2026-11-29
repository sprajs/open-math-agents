import re
from pathlib import Path
A=Path(__file__).resolve().parent
s=(A/'Alt.lean').read_text();s=s[:s.index('set_option maxRecDepth 50000 in')]
s=s[:s.index('private theorem trial_sound')]+s[s.index('private def moves201'):]
for t in [40,21,13,4]:
 s+=f'\nset_option profiler true in\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 40000000 in\nprivate theorem bench{t} : trialCheck board201 children201 get201 (trial201 {t}) = true := by decide +kernel\n'
s+='\nend OMA.Pal15\n';(A/'Bench.lean').write_text(s)
