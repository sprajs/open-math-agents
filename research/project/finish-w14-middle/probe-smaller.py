from pathlib import Path
import subprocess,concurrent.futures
cadical=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical')
def work(job):
 n,l,r=job
 cs=[[s*(a+1+d*i) for i in range(k)] for s,k in [(-1,3),(1,14)] for d in range(1,(n-1)//(k-1)+1) for a in range(n-(k-1)*d)]
 cs += [[l+1],[r+1]]+[[-i-1] for i in range(l+1,r)]
 st=f'p cnf {n} {len(cs)}\n'+'\n'.join(' '.join(map(str,c))+' 0' for c in cs)+'\n'
 try:
  o=subprocess.run([cadical,'-q'],input=st,text=True,capture_output=True,timeout=20)
  return job,o.returncode
 except subprocess.TimeoutExpired:return job,'timeout'
jobs=[(181-2*k,87-k,93-k) for k in [1,2,3,4]]+[(180-2*k,86-k,93-k) for k in [1,2,3,4]]
with concurrent.futures.ThreadPoolExecutor(4) as ex:
 for j,o in ex.map(work,jobs):print(j,o,flush=True)
