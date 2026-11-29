from pathlib import Path
from board import clauses
def parts(n,mode,report=False):
 k=(n+1)//2
 indices=list(map(int,Path(f'{n}-{mode}.tree').read_text().split()))
 red=set(tuple(sorted(-i-1 for i in c)) for c in clauses(n) if c[0]<0)
 blue=sorted({sum(1<<(i-1) for i in c) for c in clauses(n) if c[0]>0},key=lambda v:(v.bit_count(),v))
 tab=[[0]*k for _ in range(k)]
 for c in red:
  for x in c:
   for y in c:
    if x!=y or len(c)<3:
     for z in set(c)-{x,y}:tab[x][y]|=1<<z
 spans=[]
 def rec(rs,b,p):
  off=p; before=b; options=blue[indices[p]] & ~b;p+=1
  while options:
   m=options & -options; options-=m; x=m.bit_length()-1
   v=tab[x][x]
   for y in rs:v|=tab[x][y]
   p=rec([x]+rs,b|v,p); b|=m
  spans.append((off,p,rs,before));return p
 assert rec([],0,0)==len(indices)
 return spans
if __name__=='__main__':
 spans=parts(201,12)
 text=Path('Fast.lean').read_text().split('end OMA.Pal15')[0]
 for target in [2,20,200,2000]:
  p,q,rs,b=min(spans,key=lambda t:abs((t[1]-t[0])-target))
  print(target,p,q,rs,b,flush=True)
  text+=f'\nset_option maxRecDepth 300000 in\nset_option maxHeartbeats 30000000 in\nexample : walk 201 (geometry 201) (decode data201) 17 {rs} {b} {p} = {q} := by decide +kernel\n'
 Path('Bench.lean').write_text(text+'\nend OMA.Pal15\n')
