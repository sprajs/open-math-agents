from pathlib import Path
import re,math
root=Path(__file__).resolve().parent
base=Path('.oma/astra-close-gap3/Sound.lean').read_text()
for N,L in [(180,86),(181,87)]:
 d=root/f'n{N}'
 s=base[:base.index('private lemma goalFromRoot')]
 s=s.replace('R_Green14_W_3_14_R1_H1_R1_H4_R1','R_Green14_W_3_14_R1_H1_R1_H2_R2').replace('GapThreeCenter',f'Middle{N}')
 s=re.sub(r'\b186\b',str(N),s)
 a=s.index('/-!');b=s.index(f'namespace OMA.Middle{N}')
 s=s[:a]+f'''/-!
# Centered red sites on {N} positions

The arithmetic-progression geometry and reflection proof adapt the checked
186-site three-gap certificate, following the adjacent-window proof by sprajs,
anmolspace's certificates and nijv's reflection proof.
-/
'''+s[b:]
 rows=[(i-1)*N+e for i in range(1,15) for e in range(13*i,N)]
 def sub(name,val):
  global s
  s=re.sub(r'(private def '+name+r' : Nat := )0x[0-9a-f]+',lambda m:m[1]+hex(val),s)
 def table(exps,vals,w):
  for mod in range(len(vals),4*len(vals)+500):
   if any(mod%k==0 for k in range(2,math.isqrt(mod)+1)):continue
   rr=[pow(2,k,mod) for k in exps]
   if len(set(rr))==len(rr):return mod,hex(sum(v<<(w*r) for v,r in zip(vals,rr)))
  raise RuntimeError
 sub('slots',sum(1<<(5*i) for i in rows));sub('high',sum(1<<(5*i+4) for i in rows));sub('cv',sum(1<<(5*((i-1)*N+i*j)) for i in range(1,15) for j in range(14)));sub('fm',sum(31<<(5*i) for i in rows))
 p1,t1=table([5*i for i in range(N)],list(range(N)),8)
 p2,t2=table([5*i+4 for i in rows],[(i//N)*1024+5*(i%N-13*(i//N+1)) for i in rows],14)
 for name,md,t in [('index',p1,t1),('lineCode',p2,t2)]:
  s=re.sub('(private def '+name+r'.*?Nat.shiftRight )0x[0-9a-f]+( .*?lowbit x\) )\d+',lambda m:m[1]+t+m[2]+str(md),s)
 s=re.sub(r'(private def initial : St := ⟨0,)0x[0-9a-f]+',lambda m:m[1]+hex(sum(1<<(5*i) for i in range(N))),s)
 r=2**L+2**93;b=sum(2**i for i in range(L+1,93))
 s+=f'''private theorem goalFromRoot (root : Impossible {N} ({hex(r)}, {hex(b)})) :
    ∀ c : Nat → Bool, c {L} = true → c 93 = true →
    (∀ q, {L} < q → q < 93 → c q = false) → Goal {N} c := by
  intro c hl hr gap
  by_contra hn
  apply root c hn
  constructor
  · intro x hx hb
    have hc : ∀ i : Fin {N}, ({hex(r)} : Nat).testBit i.val = true → i.val = {L} ∨ i.val = 93 := by decide +kernel
    rcases hc ⟨x,hx⟩ (by simpa [AtBit,Bit] using hb) with e | e
    · simpa [show x={L} from e] using hl
    · simpa [show x=93 from e] using hr
  · intro x hx hb
    have hc : ∀ i : Fin {N}, ({hex(b)} : Nat).testBit i.val = true → {L} < i.val ∧ i.val < 93 := by decide +kernel
    obtain ⟨l,u⟩ := hc ⟨x,hx⟩ (by simpa [AtBit,Bit] using hb)
    exact gap x l u

end OMA.Middle{N}
'''
 (d/'Sound.lean').write_text(s)
 z=Path('.oma/astra-close-gap3/assemble.py').read_text().replace('N=186',f'N={N}').replace('Impossible 186',f'Impossible {N}').replace('185-p',f'{N-1}-p').replace('GapThreeCenter',f'Middle{N}')
 z=z.replace('sy((1<<91)|(1<<94),(1<<92)|(1<<93))',f'sy((1<<{L})|(1<<93),{b})')
 z=z.replace("full+='\\nend OMA.Middle"+str(N)+"\\n\\nopen OMA.Middle"+str(N)+" in\\ntheorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1.H1 := goalFromRoot g0\\n'",f"full+='\\n theorem result : ∀ c : Nat → Bool, c {L} = true → c 93 = true → (∀ q, {L} < q → q < 93 → c q = false) → Goal {N} c := goalFromRoot g0\\nend OMA.Middle{N}\\n'")
 z=z.replace('assert offset*8==len(raw)','assert offset*8==len(raw)')
 (d/'assemble.py').write_text(z)
