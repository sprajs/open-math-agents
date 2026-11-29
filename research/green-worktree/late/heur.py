from pathlib import Path
import concurrent.futures,subprocess
d=Path(__file__).resolve().parent
jobs=[(185,91,i,h) for h in [0,1,25,28,44] for i in [103,-101,101,102,104,105]]
def run(j):
 n,l,r,h=j
 return subprocess.check_output([d/f's{n}',str(h),str(n),str(l),str(r)],text=True)
with concurrent.futures.ThreadPoolExecutor(3) as ex:
 fut=[ex.submit(run,j) for j in jobs]
 for f in concurrent.futures.as_completed(fut):print(f.result(),end='',flush=True)
