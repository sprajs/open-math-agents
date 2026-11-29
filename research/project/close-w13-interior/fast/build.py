from pathlib import Path
import re,math
here=Path(__file__).resolve().parent
adj=here.parents[1]/'astra-green14-adjacent'
s=(adj/'Sound.lean').read_text()
a=s.index('private lemma liftWindow'); b=s.index('private def slots',a)
s=s[:a]+s[b:]
s=s.replace('R_Green14_W_3_14_R1_H1_R1_H1_R1','R_Green14_W_3_13_R1_H2_R1').replace('AdjacentWindow','EndpointRed')
s=re.sub(r'\b(184|14|13)\b',lambda m:{'184':'158','14':'13','13':'12'}[m[0]],s)
a=s.index('/-!');b=s.index('namespace OMA.EndpointRed')
s=s[:a]+'''/-!
# A red extension at the left endpoint

The search certificate forces a red triple or blue thirteen-term progression
in the 159-site window with red sites 0 and 77 and blue sites 78 through 81.
The arithmetic-progression verifier adapts @sprajs's adjacent-window certificate,
following @anmolspace's PR #5642 and PR #9049 and @nijv's PR #8792.
-/
'''+s[b:]
N=158;K=13;D=(N-1)//(K-1)
rows=[(i-1)*N+e for i in range(1,D+1) for e in range((K-1)*i,N)]
def sub(name,val):
 global s
 s=re.sub(r'(private def '+name+r' : Nat := )0x[0-9a-f]+',lambda m:m[1]+hex(val),s)
def table(exps,vals,w):
 for mod in range(len(vals),4*len(vals)+500):
  if any(mod%k==0 for k in range(2,math.isqrt(mod)+1)): continue
  rr=[pow(2,k,mod) for k in exps]
  if len(set(rr))==len(rr): return mod,hex(sum(v<<(w*r) for v,r in zip(vals,rr)))
 raise RuntimeError
slots=sum(1<<(5*i) for i in rows)
sub('slots',slots);sub('high',slots<<4);sub('cv',sum(1<<(5*((i-1)*N+i*j)) for i in range(1,D+1) for j in range(K)));sub('fm',slots*31)
sub('bases',sum(sum(1<<(5*i*j) for j in range(K))<<(1024*(i-1)) for i in range(1,D+1)))
p1,t1=table([5*i for i in range(N)],list(range(N)),8)
p2,t2=table([5*i+4 for i in rows],[(i//N)*1024+5*(i%N-(K-1)*(i//N+1)) for i in rows],14)
for name,md,t in [('index',p1,t1),('lineCode',p2,t2)]:
 s=re.sub('(private def '+name+r'.*?Nat.shiftRight )0x[0-9a-f]+( .*?lowbit x\) )\d+',lambda m:m[1]+t+m[2]+str(md),s)
s=re.sub(r'(private def initial : St := ⟨0,)0x[0-9a-f]+',lambda m:m[1]+hex(sum(1<<(5*i) for i in range(N))),s)
s=s[:s.index('end OMA.EndpointRed')]+'''private lemma endpointForces (root : Closed (initialCase [0,77] [78,79,80,81])) :
    ∀ c : ℕ → Bool, c 0 = true → c 77 = true →
    (∀ i, 77 < i → i < 82 → c i = false) → Goal 159 c := by
  intro c h0 h77 gap
  by_contra hn
  apply root c hn
  apply clearFits
  · apply paintFits hn [0,77] initial (initialFits c)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide,h0⟩
    · exact ⟨by decide,h77⟩
  · intro p hp red
    have bp : 77 < p ∧ p < 82 := by simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp; omega
    exact Bool.false_ne_true ((gap p bp.1 bp.2).symm.trans red.2)

private theorem proveTarget (root : Closed (initialCase [0,77] [78,79,80,81])) :
    OMA.R_Green14_W_3_13_R1_H2_R1.H2 := by
  intro c h77 gap interior
  let extended : ℕ → Bool := fun i => if i = 0 then true else c i
  have ex0 : extended 0 = true := by simp [extended]
  have ex77 : extended 77 = true := by simpa [extended] using h77
  have exgap (i : ℕ) (lo : 77 < i) (hi : i < 82) : extended i = false := by
    simpa [extended, show i ≠ 0 by omega] using gap i lo hi
  obtain ⟨b,a,d,hd,hbound,hcolors⟩ := endpointForces root extended ex0 ex77 exgap
  by_cases ha : a = 0
  · subst a
    cases b
    · have h := hcolors (0 : Fin 13) (by decide)
      simp [extended] at h
    · refine ⟨d,hd,by simpa using hbound,?_,?_⟩
      · have h := hcolors (1 : Fin 13) (by decide)
        simpa [extended, Nat.ne_of_gt hd] using h
      · have h := hcolors (2 : Fin 13) (by decide)
        simpa [extended, show 2*d ≠ 0 by omega] using h
  · obtain ⟨t,ht,hne⟩ := interior b a d (by omega) hd hbound
    exact (hne (by simpa only [extended, if_neg (show a+t.val*d ≠ 0 by omega)] using hcolors t ht)).elim

end OMA.EndpointRed
'''
s='\n'.join(line.replace('Nat.mul 13 (Nat.mod','Nat.mul 14 (Nat.mod') if line.startswith('private def lineCode') else line for line in s.splitlines())+'\n'
s=s.replace('namespace OMA.EndpointRed\n','namespace OMA.EndpointRed\n\nset_option maxRecDepth 8000\nset_option maxHeartbeats 0\n')
(here/'Sound.lean').write_text(s)
z=(adj/'gencert.cpp').read_text();z=z[:z.index('FILE* shape;')]
z=re.sub(r'\b(184|14|13)\b',lambda m:{'184':'158','14':'13','13':'12'}[m[0]],z)
z=z.replace('(policy-3)*12','((policy-3)*12-18)')
z+='''int main(int argc,char**argv){init();policy=argc>1?atoi(argv[1]):11;cap=13;limit=30000000;B r,a;for(int p=0;p<158;p++)a.set(p);r.set(75);add(a,r,75);for(int p=76;p<=81;p++)a.drop(p);int n=dfs(r,a,0);if(fail){fprintf(stderr,"FAIL %d\\n",fail);return 2;}FILE*f=fopen("upper.tree","wb");fwrite(tree.data(),sizeof(Rec),tree.size(),f);fclose(f);printf("nodes %d\\n",n);}
'''
(here/'gencert.cpp').write_text(z)
z=(adj/'sym.cpp').read_text();z=z[:z.index('long long symc=0')]
z=re.sub(r'\b(184|14|13)\b',lambda m:{'184':'158','14':'13','13':'12'}[m[0]],z)
(here/'sym.cpp').write_text(z)
