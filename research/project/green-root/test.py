from pathlib import Path
import re
p=Path(__file__).resolve().parent
s=(p/'BFS.lean').read_text()
s=s[:s.index('end OMA.Pal15')]
s=re.sub(r'set_option maxRecDepth [^\n]+ in\nset_option maxHeartbeats [^\n]+ in\nprivate theorem (?:rowsOk|checks|valid)\d+.*?(?=\n(?:private def|set_option|$))','',s,flags=re.S)
s+='\n'
for n in (201,206):
 lens=[int(l.split()[1]) for l in (p.parent/'green15'/f'{n}-units.txt').read_text().splitlines() if not l.startswith('END')]
 for i in sorted({0,lens.index(max(lens)),len(lens)-1}):
  s+=f'set_option profiler true in\nset_option maxHeartbeats 200000000 in\nset_option maxRecDepth 100000 in\nprivate theorem b{n}_{i} : trialCheck board{n} get{n} first{n} (trial{n} {i}) = true := by decide +kernel\n'
(p/'Sample.lean').write_text(s+'\nend OMA.Pal15\n')
