from pathlib import Path
import re, math
d=Path(__file__).resolve().parent
adj=d.parent/'astra-green14-adjacent'
s=(adj/'Sound.lean').read_text()
a=s.index('private lemma liftWindow');b=s.index('private def slots',a)
s=s[:a]+s[b:]
s=s.replace('R_Green14_W_3_14_R1_H1_R1_H1_R1','R_Green14_W_3_14_R1_H1_R1_H2_R2').replace('AdjacentWindow','LastPair')
s=re.sub(r'\b184\b','180',s)
N=180
rows=[(i-1)*N+e for i in range(1,15) for e in range(13*i,N)]
def sub(name,val):
 global s
 s=re.sub(r'(private def '+name+r' : Nat := )0x[0-9a-f]+',lambda m:m[1]+hex(val),s)
def table(exps,vals,w):
 for mod in range(len(vals),4*len(vals)+500):
  if any(mod%k==0 for k in range(2,math.isqrt(mod)+1)): continue
  rr=[pow(2,k,mod) for k in exps]
  if len(set(rr))==len(rr):return mod,hex(sum(v<<(w*r) for v,r in zip(vals,rr)))
 raise RuntimeError
slots=sum(1<<(5*i) for i in rows)
sub('slots',slots);sub('high',slots<<4);sub('cv',sum(1<<(5*((i-1)*N+i*j)) for i in range(1,15) for j in range(14)));sub('fm',slots*31)
p1,t1=table([5*i for i in range(N)],list(range(N)),8)
p2,t2=table([5*i+4 for i in rows],[(i//N)*1024+5*(i%N-13*(i//N+1)) for i in rows],14)
for name,md,t in [('index',p1,t1),('lineCode',p2,t2)]:
 s=re.sub('(private def '+name+r'.*?Nat.shiftRight )0x[0-9a-f]+( .*?lowbit x\) )\d+',lambda m:m[1]+t+m[2]+str(md),s)
s=re.sub(r'(private def initial : St := ⟨0,)0x[0-9a-f]+',lambda m:m[1]+hex(sum(1<<(5*i) for i in range(N))),s)
s=s[:s.index('end OMA.LastPair')]
s=s[s.index('import '):]
a=s.index('/-!');b=s.index('namespace OMA.LastPair')
s=s[:a]+'''/-!
# The two final first-red positions

The arithmetic-progression verifier adapts the adjacent-window certificate
by @sprajs, following @anmolspace's PR #5642 and PR #9049 and @nijv's PR #8792.
-/\n'''+s[b:]
(d/'Sound.part').write_text(s)
z=(adj/'gencert.cpp').read_text();z=z[:z.index('FILE* shape;')]
z=re.sub(r'\b184\b','180',z)
z+='''int main(int argc,char**argv){init();policy=argc>1?atoi(argv[1]):11;cap=14;limit=60000000;B r,a;for(int p=0;p<181;p++)a.set(p);int end=argc>2?atoi(argv[2]):96;r.set(88);r.set(end);add(a,r,88);add(a,r,end);for(int p=89;p<end;p++)a.drop(p);int n=dfs(r,a,0);if(fail){fprintf(stderr,"FAIL %d\\n",fail);return 2;}if(argc>3){FILE*f=fopen(argv[3],"wb");fwrite(tree.data(),sizeof(Rec),tree.size(),f);fclose(f);}printf("mode=%d end=%d nodes=%d\\n",policy,end,n);}
'''
(d/'gencert.cpp').write_text(z)
z=(adj/'sym.cpp').read_text();z=z[:z.index('long long symc=0')]
z=re.sub(r'\b184\b','180',z)
(d/'sym.cpp').write_text(z)
