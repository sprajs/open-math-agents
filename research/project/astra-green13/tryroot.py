import subprocess,re
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
d=Path(__file__).resolve().parent
def trial(q):
 ns=[]
 for v in [q+1,-q-1]:
  s=subprocess.check_output([str(d/'prefix'),'11','/dev/null',str(v)],text=True);ns.append(int(re.search('nodes=(\\d+)',s)[1]))
 return q,*ns,sum(ns)
with ThreadPoolExecutor(4) as pool:
 for row in pool.map(trial,[69,70,71,72,73,74,75,82,83,84,85,86,87,88,66,63,60,54,48,94,100,104]):print(*row,flush=True)
