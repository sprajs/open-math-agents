from pathlib import Path
import json,re
d=Path(__file__).resolve().parent;f=next((d/'check/proofs').glob('*H3.R1.H4.lean'));s=f.read_text();ds={int(m[1]):m[0] for m in re.finditer(r'^private def s(\d+) := .*$',s,re.M)};lines={int(m[1]):m[0] for m in re.finditer(r'^private def v(\d+) : .*$',s,re.M)}
stats=json.loads((d/'c4.stats').read_text());keys=[];acc=0
for k,m,n in stats:
 if (acc+n)//180000!=acc//180000:keys.append(k)
 acc+=n
needed=set(keys)
for k in sorted(ds,reverse=True):
 if k in needed:needed.update(map(int,re.findall(r'(?:left|right) s(\d+)',ds[k])))
tail='\n'.join(ds[k] for k in sorted(needed))+'\n'+'\n'.join(lines[k] for k in keys)+'\nend OMA.LateFirstRed\n'
header=s[:s.index('private def s0')]
(d/'n4sample.lean').write_text(header+tail)
base=(d/'base.lean').read_text();new=(d/'multi/base.lean').read_text()
(d/'m4sample.lean').write_text(header.replace(base,new)+tail)
print(len(keys),sum(n for k,m,n in stats if k in keys))
