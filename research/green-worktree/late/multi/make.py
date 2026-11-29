from pathlib import Path
import subprocess
d=Path(__file__).resolve().parent
for name,fromName in [('gen','gen'),('sym','portfolio')]:
 z=(d.parent/f'{fromName}.cpp').read_text()
 z=z.replace('int dfs(B r,B a,int dep){','int dfs(B r,B a,int dep,int hint=-1){',1)
 z=z.replace('for(int i=0;i<ends[cap];i++)','for(int i=hint<0?0:hint;i<(hint<0?ends[cap]:hint+1);i++)',1)
 z=z.replace('dfs(r,blue,dep+1)','dfs(r,blue,dep+1,id)')
 f=d/f'{name}.cpp';f.write_text(z)
 subprocess.run(['g++','-O3','-march=native',*(['-shared','-fPIC'] if name=='sym' else []),str(f),'-o',str(d/(name+('.so' if name=='sym' else '')))],check=True)
s=(d.parent/'base.lean').read_text()
i=s.index('private def check ');e=s.index('private def initial :',i)
s=s[:i]+'''-- Once a progression has been chosen, a blue branch keeps that same
-- progression. Its remaining sites still include a red site, so the expensive
-- scan for a new progression is needed only after placing a red site.
private def run (mask : Nat) : Nat → St → Nat → Bool
  | 0, _, _ => false
  | n+1, s, xs =>
    if xs = 0 then true else
    let p := pick mask xs
    let l := left s p
    if xs = pt p then run mask n l (rest l) else
      run mask n l (rest l) && run mask n (right s p) (Nat.xor xs (Nat.land xs (pt p)))

private def check (mask fuel : Nat) (s : St) := run mask fuel s (rest s)

private lemma viable {c : Nat → Bool} (hn : ¬Goal 185 c) {s : St} (f : Fits c s) :
    ∃ t, (rest s).testBit (5*t) = true ∧ Red c t := by
  obtain ⟨t,hb,hr⟩ := hits hn (lineCode (seek s.u slots 16 (Nat.sub high (Nat.land (Nat.mul s.a cv) fm))))
  exact ⟨t,by simp [rest, f.2 t hr]; exact hb,hr⟩

private lemma run_sound (mask fuel : Nat) (s : St) (xs : Nat)
    (ok : run mask fuel s xs = true) (c : Nat → Bool) (hn : ¬Goal 185 c) (f : Fits c s)
    (live : ∃ t, xs.testBit (5*t) = true ∧ Red c t) : False := by
  induction fuel generalizing s xs with
  | zero => simp [run] at ok
  | succ n ih =>
    simp only [run] at ok
    obtain ⟨t,hbit,hr⟩ := live
    split at ok
    · rename_i hz
      simp [hz] at hbit
    · split at ok
      · rename_i he
        rw [he,ptbit] at hbit
        have ht : t = pick mask xs := by have := of_decide_eq_true hbit; omega
        have fit := fitsL hn f (ht ▸ hr)
        exact ih _ _ ok fit (viable hn fit)
      · obtain ⟨ol,orr⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hp : Red c (pick mask xs)
        · have fit := fitsL hn f hp
          exact ih _ _ ol fit (viable hn fit)
        · apply ih _ _ orr (fitsR f hp)
          have hne : 5 * pick mask xs ≠ 5*t := by
            intro eq
            have : pick mask xs = t := by omega
            exact hp (this ▸ hr)
          exact ⟨t,by simp [Nat.testBit_xor,hbit,ptbit,hne],hr⟩

private lemma checked (mask fuel : Nat) (s : St) (ok : check mask fuel s = true) : Closed s :=
  fun c hn f => run_sound mask fuel s _ ok c hn f (viable hn f)

'''+s[e:]
(d/'base.lean').write_text(s)
