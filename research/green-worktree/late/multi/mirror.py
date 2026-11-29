from pathlib import Path
import subprocess,concurrent.futures
d=Path(__file__).resolve().parent
s=(d/'gen.cpp').read_text();s=s[:s.index('int main(int argc')]+'''int main(int argc,char**argv){init();policy=atoi(argv[4]);cap=14;limit=30000000;int lo=atoi(argv[1]),hi=atoi(argv[2]),mode=atoi(argv[3]);B r,a;for(int p=0;p<185;p++)a.set(p);if(mode!=2){r.set(lo);}if(mode!=1){r.set(hi);}if(mode!=2)add(a,r,lo);if(mode!=1)add(a,r,hi);for(int p=lo+1;p<hi;p++)a.drop(p);dfs(r,a,0);printf("%d %d %d %d %d %d\\n",lo,hi,mode,policy,fail,total.nodes);}
'''
(d/'mirror.cpp').write_text(s);subprocess.run(['g++','-O3','-march=native',d/'mirror.cpp','-o',d/'mirror'],check=True)
jobs=[(184-p,93,0,mode) for mode in [10,11] for p in [101,102,103,104,105]]+[(83,93,2,i) for i in [10,11]]+[(91,101,1,i) for i in [10]]
def run(j):return subprocess.check_output([d/'mirror',*map(str,j)],text=True)
with concurrent.futures.ThreadPoolExecutor(2) as ex:
 for ans in ex.map(run,jobs):print(ans.strip(),flush=True)
