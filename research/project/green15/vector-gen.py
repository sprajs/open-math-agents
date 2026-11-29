from pathlib import Path
here=Path(__file__).resolve().parent
p=(here/'MaskCore.lean').read_text();p=p[:p.index('private def addBlue')]+(here/'vector').read_text()+p[p.index('private def Hit'):]
i=p.index('private def branches')
pre=p[:i]; q=p[i:]
q=q.replace('List Nat → Nat → Nat → Nat','Nat → Nat → Nat → Nat').replace('(tab : Nat → Nat → Nat)','(s : Board)').replace('(rs : List Nat)','(v : Nat)').replace('child (x::rs) (Nat.lor b (addBlue tab x rs))','child (Nat.lor v (row s x)) (Nat.lor b (cell s v x))').replace('branches child tab rs','branches child s v')
q=q.replace('{tab child}','{s child}').replace('(ht : SoundTab c tab)','(ht : ∀ x, c x = true → Compatible s c (row s x))').replace('(∀ y ∈ rs, c y = true)','(Compatible s c rs)').replace('{rs : List Nat} (hr : ∀ y ∈ rs, c y = true)','{v} (hr : Compatible s c v)')
i=q.index('      have hchild');j=q.index('\n      split',i)
q=q[:i]+'''      let x := (Nat.xor m (m-1)).log2
      have hchild := hc (Nat.lor v (row s x)) (Nat.lor b (cell s v x)) p
        (compatOr hr (ht x hx)) (blueOr hb (hr x hx))'''+q[j:]
i=q.index('private def walk')
q=q[:i]+'''private def walk (s : Board) (mask : Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel+1, v, b, p =>
    branches (walk s mask fuel) s v 15 (without (mask p) b) b (p+1)

private theorem walk_ok {s c} (ht : ∀ x, c x = true → Compatible s c (row s x))
    {mask : Nat → Nat} (hm : ∀ p, Hit c (mask p)) (fuel : Nat) (v b p)
    (hr : Compatible s c v) (hb : Blue c b) : walk s mask fuel v b p = 0 := by
  induction fuel generalizing v b p with
  | zero => rfl
  | succ fuel ih =>
    exact branches_ok ht ih hr _ _ b _ hb (hit_without (hm p) hb)
'''
(here/'Vector.lean').write_text(pre+q)
