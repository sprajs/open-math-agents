from pathlib import Path
import re
d=Path(__file__).resolve().parent
S=(d/'Scalar.lean').read_text()
S=S[:S.index('private def check')]
S=S[S.index('private def slots'):]
# Separate the line decoder from the chosen arithmetic progression.
a=S.index('private def ap');b=S.index('private def seek',a)
orig=S[a:b]
head=orig.split('  let code := ')[1].split('\n')[0]
# The original decoder's lower ten bits are five times the start. Decoding every
# integer to a legitimate progression makes correctness independent of the table.
S=S[:a]+f'private def lineCode (x : Nat) := {head}\n'+'''private def base (di : Nat) := Nat.land (Nat.sub (Nat.shiftLeft 1 1024) 1)
  (Nat.shiftRight bases (Nat.mul 1024 di))
private def layout (code : Nat) : Nat :=
  let a := Nat.div (Nat.land code 1023) 5
  let i := Nat.shiftRight code 10
  if a + 13*(i+1) < 184 then Nat.shiftLeft (base i) (Nat.mul 5 a) else base 0
'''+S[b:]
core=(d/'Core.lean').read_text()
sym=core[core.index('private def SymMask'):core.index('private lemma liftWindow')]+core[core.index('private lemma liftWindow'):core.index('end OMA.AdjacentWindow')]
# Only a few lemmas about raw colors and reflection are needed by this checker.
sym=sym[:sym.index('private lemma sym_add_pair')]+sym[sym.index('private lemma liftWindow'):]
sym=sym.replace('bit_or.mp hb','bit_or.mp hb')
prefix='''import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H1_R1

/-!
# Adjacent red sites at 91 and 92

This certificate uses the symmetric window of positions zero through 183.
The arithmetic-progression masks and red-site geometry adapt @anmolspace's
PR #5642 and PR #9049. The reflection argument adapts @nijv's PR #8792.
The original formalization credits NickLeko, ZedingZhang, MrSeizy,
Vincent T. Mossman and PanPapag. The numerical result is due to Ahmed,
Kullmann and Snevily. The adjacent-window proof is by @sprajs.
-/
namespace OMA.AdjacentWindow

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < N ∧
    ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

private def Bit (m i : Nat) := m.testBit i = true
private def AtBit (j m x : Nat) := Bit m (256*j+x)
private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) :=
  ∀ x, x < N → AtBit j m x → c x = b
private def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : Nat × Nat) :=
  Fact N c true j s.1 ∧ Fact N c false j s.2
private def Impossible (N : Nat) (s : Nat × Nat) :=
  ∀ c, ¬Goal N c → Valid N c 0 s → False
'''+core[core.index('private lemma set_color'):core.index('private lemma join_left')]+sym
S=S[:S.index('private def tag')]+'''private def tag (p : Nat) : Nat :=
  (1 <<< (2760-5*p)) ||| ((1 <<< (4000+10*p)) |||
    (1 <<< ((if p%2=0 then 7000 else 9000)+5*(p/2))))
private def ban (m p : Nat) : Nat :=
  (m >>> (2760-10*p)) ||| ((m >>> (4000+5*p)) |||
    (m >>> ((if p%2=0 then 7000 else 9000)-5*((p+1)/2))))
'''
prefix=prefix.replace('private lemma set_color', 'private lemma bit_or {a b i : Nat} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by simp [Bit,Nat.testBit_or]\n\nprivate lemma set_color')
src=prefix+S+(d/'Sound.part').read_text()
(d/'Sound.lean').write_text(src+'\nend OMA.AdjacentWindow\n')
