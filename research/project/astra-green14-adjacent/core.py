import re
from pathlib import Path
d=Path(__file__).resolve().parent
src=d.parent.parent/'proofs/Green14.W_3_14.R1.H3.R1.H3.lean'
s=src.read_text();s=s[s.index('namespace OMA.'):s.index('private lemma goal_of_shift') if 'private lemma goal_of_shift' in s else s.index('private theorem prove_H3') if 'private theorem prove_H3' in s else s.index('theorem prove_H3')]
s=s[:s.index('private lemma sym_add_pair')]+s[s.index('private lemma sym_add_pair'):].split('\n\nprivate ',1)[0]+'\n'
s=s.replace('OMA.W314H3','OMA.AdjacentWindow').replace('182','184').replace('148','144').replace('74','72').replace('≤ 90','≤ 91').replace('72 16','72 19').replace('d ≤ 13','d ≤ 14').replace(') 13 s.1',') 14 s.1')
# exact theorem follows from the shorter window, with the last position unused
s+='''private lemma liftWindow (h : Impossible 184 (0x180000000000000000000000, 0)) :
    ∀ c : Nat → Bool, c 91 = true → c 92 = true →
      (∀ q : Nat, 91 < q → q < 92 → c q = false) → Goal 185 c := by
  intro c h91 h92 _
  have H : Goal 184 c := by
    by_contra hn
    apply h c hn
    constructor
    · intro x hx hb
      have hc : ∀ i : Fin 184, (0x180000000000000000000000 : Nat).testBit i.val = true →
          i.val = 91 ∨ i.val = 92 := by decide +kernel
      rcases hc ⟨x,hx⟩ (by simpa [AtBit, Bit] using hb) with h | h
      · rw [show x = 91 from h]; exact h91
      · rw [show x = 92 from h]; exact h92
    · intro x hx hb
      simp [AtBit, Bit] at hb
  obtain ⟨b,a,d,hd,hb, ht⟩ := H
  exact ⟨b,a,d,hd, Nat.lt_trans hb (by decide),ht⟩
'''
assert int('180000000000000000000000',16)==(1<<91)+(1<<92)
s='import FormalConjectures.GreensOpenProblems.«14»\n\n/-! The packed propagation and reflection lemmas adapt @nijv’s PR #8792, which builds on the Green14.W_3_12.R1.H4 certificate. The adjacent-window specialization is by @sprajs. -/\n\n'+s
(d/'Core.lean').write_text(s+'\nend OMA.AdjacentWindow\n')
