from pathlib import Path
import re
from functools import cache

t = 'Green14.W_3_14'
p = Path('.oma/finish-w14-assembly')
red = {}
files = [
    *Path('reductions').glob(t+'.R1*.lean'),
    *p.glob(t+'*.lean'),
    *Path('.oma/finish-w14-pair/split/reductions').glob(t+'*.lean'),
    *Path('.oma/finish-w14-middle/split/reductions').glob(t+'*.lean'),
]
for f in files:
    hyps = sorted(set(re.findall(r'^def (H\d+)\s*:\s*Prop', f.read_text(), re.M)))
    if hyps:
        red.setdefault(f.stem.rsplit('.',1)[0], {})[f.stem] = hyps
red[t] = {k: v for k, v in red[t].items() if k == t+'.R1'}
known = {f.stem for f in Path('proofs').glob(t+'.R1*.lean')
         if re.search(r'^(?:theorem|lemma) OMA\.solution\b', f.read_text(), re.M)}
@cache
def cost(node):
    if node in known:
        return 0, 1
    if node not in red:
        return 1, 1
    return min(tuple(map(sum, zip(*(cost(rid+'.'+h) for h in hs)))) for rid, hs in red[node].items())
imports, leaves = set(), []
def ident(name):
    return 'R_'+name.replace('.','_')
def term(node):
    if node in known or node not in red:
        leaves.append(node)
        return f'h{len(leaves)}'
    rid,hs=min(red[node].items(), key=lambda it: tuple(map(sum,zip(*(cost(it[0]+'.'+h) for h in it[1])))))
    imports.add(ident(rid))
    body=' '.join(term(rid+'.'+h) for h in hs)
    return f'(OMA.{ident(rid)}.main {body})'
proof = term(t)
for x in leaves:
    imports.add(ident(x.rsplit('.',1)[0]))
opens=''.join(f'import OMAReductions.{m}\n' for m in sorted(imports))
arguments='\n'.join(f'    (h{i}: OMA.{ident(x.rsplit(".",1)[0])}.{x.rsplit(".",1)[1]})' for i,x in enumerate(leaves,1))
(p/'Assembly.lean').write_text(opens+'\n/-! Composition of the checked Green 14 reductions. -/\n\ntheorem green14Assembly\n'+arguments+' : type_of% @Green14.W_3_14 :=\n  '+proof+'\n\n#print axioms green14Assembly\n')
(p/'modules.txt').write_text('\n'.join(f'OMAReductions.{m}' for m in sorted(imports))+'\n')
print('Total leaves:',len(leaves))
print('Missing in merged tree:',*(x for x in leaves if x not in known),sep='\n')
