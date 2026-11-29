from pathlib import Path
from ast import literal_eval
here=Path(__file__).parent
reps=literal_eval((here/'reps.txt').read_text())
s=(here/'Base.lean').read_text().split('end Proof223732')[0]
s+='''private def valid (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1^2+t.2.1^2+t.2.2^2=n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1)

private lemma valid_sound {n : ℕ} {t : ℕ × ℕ × ℕ} (h : valid n t = true) : t ∈ reps n := by
  change 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1^2+t.2.1^2+t.2.2^2=n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1
  exact of_decide_eq_true h

set_option maxRecDepth 10000 in
private def witnesses : Array ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := #[
'''
s+=',\n'.join('('+','.join('('+','.join(map(str,t))+')' for t in (reps.get(n,[])[:2] if len(reps.get(n,[]))>=2 else [(0,0,0),(0,0,0)]))+')' for n in range(794,3001))
s+='''
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certificate : ∀ i : Fin 2207,
    let n := i.val + 794
    let pair := witnesses[i.val]!
    decide (n % 4 = 0 ∨ n % 8 = 7) ||
      (valid n pair.1 && valid n pair.2 && decide (pair.1 ≠ pair.2)) = true := by
  decide +kernel

private theorem notTerm {n : ℕ} (hlo : 793 < n) (hhi : n ≤ 3000) : ¬ IsTerm n := by
  have cert := certificate ⟨n-794, by omega⟩
  have index : n-794+794=n := by omega
  dsimp only at cert
  rw [index] at cert
  rcases Bool.or_eq_true_iff.mp cert with ex | pair
  · have he := excluded (of_decide_eq_true ex)
    intro h
    rw [IsTerm, he, Set.encard_empty] at h
    simpa using h.2
  · obtain ⟨both,neq⟩ := Bool.and_eq_true_iff.mp pair
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
    have mem1 : (witnesses[n-794]!).1 ∈ reps n := valid_sound first
    have mem2 : (witnesses[n-794]!).2 ∈ reps n := valid_sound second
    have larger : 1 < (reps n).encard := Set.one_lt_encard_iff.mpr
      ⟨_,_,mem1,mem2,of_decide_eq_true neq⟩
    intro h
    rw [h.2] at larger
    exact (lt_irrefl _ larger)

end Proof223732

#print axioms Proof223732.at793
#print axioms Proof223732.notTerm
'''
(here/'Full.lean').write_text(s)
