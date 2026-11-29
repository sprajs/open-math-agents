from pathlib import Path
d=Path(__file__).resolve().parent
x='''
private def fast : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, rev, dbl, ev, od, allow, hits =>
    let sums := high - ((allow * convolution) &&& fieldMask)
    let rest := pattern (firstSlot (mask158 &&& (high - hits)) 14 sums) &&& allow
    if rest = 0 then true else
      let red := fun (p : Nat) =>
        let m := mark p
        let bad := ((rev <<< (10*p)) >>> 800) ||| (dbl >>> (5*p)) |||
          ((if p%2=0 then ev else od) <<< (5*((p+1)/2)))
        fast n (rev ||| m.rev) (dbl ||| m.dbl) (ev ||| m.ev) (od ||| m.od)
          ((allow ^^^ (allow &&& bad)) ||| (1 <<< (5*p))) (hits ||| pointHits p)
      let p := pointIndex rest
      if rest = 1 <<< (5*p) then red p else
        let q := choose rest
        red q && fast n rev dbl ev od (erase allow q) hits

private theorem fast_eq (n : Nat) (r d e o a h : Nat) :
    fast n r d e o a h = check n ((⟨r,d,e,o⟩,a),h) := by
  induction n generalizing r d e o a h with
  | zero => rfl
  | succ n ih =>
    rw [fast,check]
    simp only [selectSlot,leftStep,rightStep,addRed,join,forbidden]
    simp only [ih] <;> rfl

private theorem fastSound (s : State)
    (ok : fast 60 s.1.1.rev s.1.1.dbl s.1.1.ev s.1.1.od s.1.2 s.2 = true) : Closed s :=
  sound 60 s ((fast_eq ..).symm.trans ok)

'''
for nm in ['AutoFull','AutoBench']:
 t=(d/(nm+'.lean')).read_text()
 i=t.index('private def densePoint')
 t=t[:i]+x+t[i:];t=t.replace(':= sound 60 _ (by',':= fastSound _ (by')
 import re
 t=re.sub(r':= sound 60 (s\d+) \(by',r':= fastSound \1 (by',t)
 (d/(nm+'F.lean')).write_text(t)
