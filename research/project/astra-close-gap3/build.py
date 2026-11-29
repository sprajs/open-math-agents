from pathlib import Path
import re, math
d=Path(__file__).resolve().parent
p=d.parent/'astra-green14-adjacent'
s=(p/'Sound.lean').read_text()
a=s.index('private lemma liftWindow');b=s.index('private def slots',a)
s=s[:a]+s[b:]
s=s.replace('_H1_R1_H1_R1','_H1_R1_H4_R1')
s=s.replace('AdjacentWindow','GapThreeCenter')
s=s.replace('184','186') if False else re.sub(r'(?<![a-zA-Z0-9_])184(?![a-zA-Z0-9_])','186',s)
s=s.replace('at 91 and 92','at 91 and 94').replace('through 183','through 185').replace('adjacent-window proof','central gap-three proof')
N=186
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
r=2**91+2**94;b=2**92+2**93
s=s.replace('end OMA.GapThreeCenter',f'''private lemma goalFromRoot (root : Impossible 186 ({hex(r)}, {hex(b)})) :
    OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1.H1 := by
  intro c h91 h94 gap
  by_contra hn
  apply root c hn
  constructor
  · intro x hx hb
    have hc : ∀ i : Fin 186, ({hex(r)} : Nat).testBit i.val = true → i.val = 91 ∨ i.val = 94 := by decide +kernel
    rcases hc ⟨x,hx⟩ (by simpa [AtBit,Bit] using hb) with e | e
    · simpa [show x=91 from e] using h91
    · simpa [show x=94 from e] using h94
  · intro x hx hb
    have hc : ∀ i : Fin 186, ({hex(b)} : Nat).testBit i.val = true → 91 < i.val ∧ i.val < 94 := by decide +kernel
    obtain ⟨l,u⟩ := hc ⟨x,hx⟩ (by simpa [AtBit,Bit] using hb)
    exact gap x l u

end OMA.GapThreeCenter''')
(d/'Sound.lean').write_text(s)
z=(p/'gencert.cpp').read_text().replace('184','186').replace('183','185').replace('q<92','q<93').replace('r.set(91);r.set(92);add(a,r,91);add(a,r,92);','r.set(91);r.set(94);add(a,r,91);add(a,r,94);a.drop(92);a.drop(93);')
z=z.replace('policy=11;symlimit=', 'policy=argc>2?atoi(argv[2]):11;symlimit=').replace('fprintf(shape,"%d\\n",n);','if(fail){fprintf(stderr,"fail %d nodes %d\\n",fail,total.nodes);exit(2);}fprintf(shape,"%d\\n",n);')
(d/'gencert.cpp').write_text(z)
z=(p/'sym.cpp').read_text().replace('184','186')
(d/'sym.cpp').write_text(z)
