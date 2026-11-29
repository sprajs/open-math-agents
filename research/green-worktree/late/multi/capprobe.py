from pathlib import Path
import sys,collections,json,statistics
d=Path(__file__).resolve().parent
sys.argv=['assemble','0','9500']
env={'__file__':str(d/'assemble.py')}
exec((d/'assemble.py').read_text().split('with concurrent.futures.ThreadPoolExecutor')[0],env)
v=env['jobs'];v=[x for x in v if x[-1]>750];v=v[::max(1,len(v)//30)][:30]
def task(j):
 k,r,a,n=j;rr,aa=env['arr'](r),env['arr'](a);call=env['lib'].solve
 base=call(27,14,n*5,rr,aa);opts=[]
 for cap in [1,2,3,4,5,6,8,10,12,14]:
  b=call(27,cap,base*2,rr,aa)
  if b>0: opts.append((cap,b))
 return base,opts
from concurrent.futures import ThreadPoolExecutor
with ThreadPoolExecutor(2) as ex:
 for res in ex.map(task,v):print(res,flush=True)
