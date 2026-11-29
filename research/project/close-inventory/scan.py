from pathlib import Path
from collections import defaultdict
from functools import cache
import re,json
reductions=defaultdict(list)
solutions=set()
for p in Path('proofs').glob('*.lean'):
    code = p.read_text()
    if re.search(r'^\s*(?:theorem|lemma)\s+OMA\.(?:solution|disproof)\b', code, re.M):
        solutions.add(p.stem)
for p in Path('reductions').glob('*.lean'):
    code = p.read_text()
    steps={p.stem+'.'+m.group(1): ' '.join(m.group(2).split()) for m in re.finditer(r'^def\s+(H\d+)\s*:\s*Prop\s*:=\s*(.*?)(?=\n\s*(?:/?[-/]!|(?:private\s+)?(?:def|theorem|lemma|end)\s))',code,re.M|re.S)}
    if steps:
        reductions[p.stem.rsplit('.',1)[0]].append(steps)
@cache
def todo(target):
    if target in solutions:
        return frozenset()
    alts=[frozenset().union(*(todo(t) for t in paths)) for paths in reductions[target]]
    return min(alts,key=len,default=frozenset({target}))
desc={k:v for paths in reductions.values() for p in paths for k,v in p.items()}
roots=[(t,todo(t)) for t in list(reductions) if not re.search(r'\.R\d+', t)]
for root, rem in sorted(roots):
    if len(rem)==1:
        t=next(iter(rem))
        print(root,t,desc.get(t,'')[:550],sep='\t')
print('GREEN TREE',[(p,sorted(set().union(*(todo(x) for x in p)))) for r in ('Green14.W_3_14','Green14.W_3_14.R1.H1','Green14.W_3_14.R1.H2','Green14.W_3_14.R1.H3') for p in [list(q) for q in reductions[r]]])
