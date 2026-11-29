from pathlib import Path
from subprocess import run,PIPE
import math
d=Path(__file__).parent.resolve(); full=(1<<184)-1; aps=[sum(1<<(a+t*step) for t in range(14)) for step in range(1,15) for a in range(184-13*step)]
def avoid(r):
 b=0
 for z in range(1,92):
  l=r>>z;ll=l>>z
  b|=(l&ll)|((r&ll)<<z)|((r&l)<<(2*z))
 return b&full
def rounds(r,b):
 for i in range(1,60):
  b|=avoid(r)
  if r&b:return i
  old=r
  for ap in aps:
   v=ap&~b
   if v==0:return i
   if not (v&(v-1)):r|=v
  assert r!=old,'unclosed leaf'
 raise RuntimeError
def cube(s):
 v=list(map(int,s.split()));r=sum(u<<(64*i) for i,u in enumerate(v[2:5]));a=sum(u<<(64*i) for i,u in enumerate(v[5:]));b=full&~(a|avoid(r));return r,b
rows=[s for s in (d/'probe-input.txt').read_text().splitlines() if 1200<int(s.split()[1])<5600][:5]
src=(d/'Core.lean').read_text().split('end OMA.AdjacentWindow')[0]
for idx,s in enumerate(rows):
 (d/'one.txt').write_text(s+'\n')
 run([str(d/'probe'),'0','0',str(d/'one.txt'),str(d/'one.tree')],check=True,stdout=PIPE)
 buf=iter((d/'one.tree').read_bytes());r,b=cube(s)
 def parse(r,b):
  q=next(buf)
  if q==255:return (0,1,1,0,rounds(r,b))
  l,nl,kl,hl,rl=parse(r|(1<<q),b);v,nv,kv,hv,rv=parse(r,b|(1<<q))
  return 1+2*q+(l<<9)+(v<<(9+nl)),9+nl+nv,kl+kv,1+max(hl,hv),max(rl,rv)
 code,n,k,h,rd=parse(r,b);assert next(buf,None)==None
 print(idx,'branches',k-1,'lanes',k,'height',h,'rounds',rd,'bits',n,flush=True)
 src+=f'\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 16000 in\nset_option profiler true in\nprivate theorem bench{idx} : Impossible 184 ({hex(r)}, {hex(b)}) :=\n  of_check (by decide) (g:={(k-1).bit_length()}) (rounds:={rd}) (height:={h}) (code:={hex(code)}) (by decide +kernel)\n'
(d/'Bench.lean').write_text(src+'\nend OMA.AdjacentWindow\n')
