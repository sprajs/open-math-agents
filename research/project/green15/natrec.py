from pathlib import Path
def rewrite(s):
 start=s.index('private def branches '); stop=s.index('private theorem branches_ok',start)
 rep='''private def branches (child : Nat → Nat → Nat → Nat) (s : Board) (v : Nat) :
    Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (fun m _ p => if m == 0 then p else 0) (fun _ rest m b p =>
    if m == 0 then p else
      let x := (Nat.xor m (m-1)).log2
      let q := child (Nat.lor v (row s x)) (Nat.lor b (cell s v x)) p
      if q == 0 then 0 else
        rest (without m (1 <<< x)) (Nat.lor b (1 <<< x)) q)

'''
 s=s[:start]+rep+s[stop:]
 start=s.index('private def walk ');stop=s.index('private theorem walk_ok',start)
 s=s[:start]+'''private def walk (s : Board) (mask : Nat → Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ child v b p =>
    branches child s v 15 (without (mask p) b) b (p+1))

'''+s[stop:]
 s=s.replace('rw [branches,if_neg (by simpa using hm)]','change (if m == 0 then p else _) = 0\n    rw [if_neg (by simpa using hm)]')
 return s
Path('RecBench.lean').write_text(rewrite(Path('VBench.lean').read_text()))
