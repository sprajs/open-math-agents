from pathlib import Path
import re,json,sys
d=Path(__file__).resolve().parent;b=d.parent;fast=b/'fast4'
for name in ['data','tools','reductions']:
 p=d/'check'/name
 if not p.is_symlink():p.symlink_to(b/'check'/name)
f=next((fast/'check/proofs').glob('*.lean'));s=f.read_text()
stats=[(k,m,n) for k,m,n in json.loads((fast/'c4.stats').read_text())]
def group(ids,g):
 refs={}
 def node(ids,path):
  if len(ids)==1:
   k,m,_=ids[0];refs[k]=f'({g}'+''.join('.'+str(t) for t in path)+')'
   return f'(check r{m} 70 s{k} = true)','by decide +kernel'
  a,pa=node(ids[:len(ids)//2],path+[1]);b,pb=node(ids[len(ids)//2:],path+[2]);return f'({a} ∧ {b})',f'⟨{pa}, {pb}⟩'
 ty,proof=node(ids,[]);return f'set_option maxRecDepth 8000 in\nset_option maxHeartbeats 0 in\nprivate theorem {g} : {ty} := {proof}\n',refs
def build(st):
 groups=[[] for _ in range(8)];weights=[0]*len(groups)
 for k,m,n in st:
  i=weights.index(min(weights));groups[i].append((k,m,n));weights[i]+=n
 extra='';refs={}
 for i,gr in enumerate(groups):
  dec,rs=group(gr,f'g{i}');extra+=dec;refs.update(rs)
 return extra,refs
a=s.index('private def v');e=s.index('private theorem h',a)
intro=s[:a];tail=s[e:]
dec,rs=build(stats)
full=intro+dec+re.sub(r'v(\d+)\.2',lambda m:'(checked _ _ _ '+rs[int(m[1])]+')',tail)
(d/'check/proofs'/f.name).write_text(full)
keys=[];acc=0
for k,m,n in stats:
 if (acc+n)//42000!=acc//42000:keys.append(k)
 acc+=n
samp=[row for row in stats if row[0] in keys];decl,_=build(samp)
ds={int(m[1]):m[0] for m in re.finditer(r'^private def s(\d+) := .*$',intro,re.M)}
need=set(keys)
for k in sorted(ds,reverse=True):
 if k in need:need.update(map(int,re.findall(r'(?:left|right) s(\d+)',ds[k])))
(d/'Sample.lean').write_text(intro[:intro.index('private def s0')]+''.join(ds[k]+'\n' for k in sorted(need))+decl+'end OMA.LateFirstRed\n')
print(len(full.encode()),len(stats),len(samp),sum(x[2] for x in samp))
