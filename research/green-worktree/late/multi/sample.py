from pathlib import Path
import re,json
d=Path(__file__).resolve().parent
src=d/'check/proofs/Green14.W_3_14.R1.H1.R1.H3.lean';s=src.read_text()
hs={int(m[1]):m[0] for m in re.finditer(r'^private theorem v(\d+) :.*$',s,re.M)}
ds={int(m[1]):m[0] for m in re.finditer(r'^private def s(\d+) := .*$',s,re.M)}
head=s[:s.index('private def s0')]
stats=json.loads((d/'c0.stats').read_text())
# A power-weighted deterministic sample including light and heavy search branches.
acc=0;keys=[]
for k,r,n in stats:
 if (acc+n)//180000 != acc//180000:keys.append(k)
 acc+=n
need=set(keys)
for k in sorted(ds,reverse=True):
 if k in need:
  deps=re.findall(r'\b[lr](?:eft|ight) s(\d+)',ds[k]);need.update(map(int,deps))
qs='\n'.join(ds[k] for k in sorted(need))
theorems='\n'.join(hs[k] for k in keys)
(d/'Sample.lean').write_text(head+qs+'\n'+theorems+'\nend OMA.LateFirstRed\n')
print(len(keys),sum(n for k,m,n in stats if k in keys))
