from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path
import os, subprocess
cadical = Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical'
@cache
def board(n):
    return [tuple(s * (a + d*i + 1) for i in range(k)) for s,k in [(-1,3),(1,14)]
            for d in range(1,(n-1)//(k-1)+1) for a in range(n-(k-1)*d)]
def run(job):
    p, n, offset = job
    left, right = 88-offset, p-offset
    clauses = board(n)+[(left+1,),(right+1,)]+[(-j-1,) for j in range(left+1,right)]
    cnf = f'p cnf {n} {len(clauses)}\n'+'\n'.join(' '.join(map(str,c))+' 0' for c in clauses)+'\n'
    try:
        result=subprocess.run([cadical,'-q'],input=cnf,text=True,capture_output=True,timeout=35)
        title={10:'SAT',20:'UNSAT'}.get(result.returncode,f'FAILED({result.returncode})')
        return p,n,offset,title
    except subprocess.TimeoutExpired:
        return p,n,offset,'TIMEOUT'
jobs=[(p,n,off) for n in [175,176,177,178,179,180,181] for p in [96,97] for off in range(182-n)]
with ThreadPoolExecutor(6) as ex:
    for res in ex.map(run,jobs): print(*res,flush=True)
