from pathlib import Path
import subprocess, concurrent.futures
D=Path(__file__).resolve().parent
src=(Path(__file__).resolve().parents[2] / 'project' / 'astra-close-gap3' / 'gencert.cpp').read_text()
def prepare(N):
    code=src.split('FILE* shape;')[0].replace('186',str(N))+"""
int main(int argc,char**argv){init();policy=atoi(argv[1]);cap=14;limit=100000000;int n=atoi(argv[2]),lo=atoi(argv[3]),hi=atoi(argv[4]);B r,a;for(int p=0;p<n;p++)a.set(p);r.set(lo);if(hi>=0)r.set(hi);add(a,r,lo);if(hi>=0)add(a,r,hi);for(int p=lo+1;p<abs(hi);p++)a.drop(p);dfs(r,a,0);printf("%d %d %d %d %d %d %d\\n",n,lo,hi,policy,fail,total.nodes,total.deep);}
"""
    cpp=D/f's{N}.cpp';cpp.write_text(code);subprocess.run(['g++','-O3','-march=native',cpp,'-o', D/f's{N}'],check=True)
for n in range(182,186):prepare(n)
def run(job):
 n,o,p,policy=job
 q=abs(p)-o
 return subprocess.check_output([D/f's{n}',str(policy),str(n),str(91-o),str(q if p>0 else -q)],text=True).strip()
jobs=[(n,o,p,11) for (n,o) in [(185,0),(182,3),(184,1),(183,2)] for p in [-101,101,102,103,104,105]]
with concurrent.futures.ThreadPoolExecutor(4) as ex:
 for ans in ex.map(run,jobs):print(ans,flush=True)
