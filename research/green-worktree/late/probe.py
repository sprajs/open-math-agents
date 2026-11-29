import subprocess,concurrent.futures
from functools import cache
from pathlib import Path
@cache
def board(n):return ''.join(' '.join(str(s*(a+1+i*d)) for i in range(k))+' 0\n' for s,k in [(-1,3),(1,14)] for d in range(1,(n-1)//(k-1)+1) for a in range(n-(k-1)*d))
def run(j):
 n,reds,blue=j;b=board(n)+''.join(f'{1+p} 0\n' for p in reds)+''.join(f'{-1-p} 0\n' for p in blue)
 v=subprocess.run([str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical'),'-q'],input=f'p cnf {n} {b.count(chr(10))}\n'+b,text=True,capture_output=True)
 return (j[:2],(min(blue),max(blue)),v.returncode)
jobs=[]
for p in range(101,106):
 o=91+p-184;jobs.append((185-o,[91-o,p-o],list(range(92-o,p-o))))
for n in [185,184,183,182,181,180,179,178,177,176,175]:
 for o in [185-n]:jobs.append((n,[91-o],list(range(92-o,101-o))))
for n in [185,183,181,179,177]:
 for k in [7,9,11,13]:
  x=(n-k)//2;jobs.append((n,[],list(range(x,x+k))))
with concurrent.futures.ThreadPoolExecutor(3) as ex:
 for a in ex.map(run,jobs):print(a,flush=True)
