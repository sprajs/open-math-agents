from pathlib import Path
from collections import defaultdict
from math import gcd
h=Path(__file__).parent
r=defaultdict(list)
for x in range(1,64):
 for y in range(x,64):
  for z in range(y,64):
   n=x*x+y*y+z*z
   if n<=4000 and gcd(x,gcd(y,z))==1:r[n].append((x,y,z))
s=(h/'Base.lean').read_text().split('private theorem at793')[0].replace('S_oeis_a223732','S_oeis_a223733').replace('Proof223732','Proof223733')
s+='''private theorem at1885 : IsTerm 1885 := by
  refine ⟨by decide, ?_⟩
  have eqn : reps 1885 = {(12,29,30), (16,27,30)} := by
    ext t
    rcases t with ⟨x,y,z⟩
    constructor
    · rintro ⟨hx,hxy,hyz,he,hg⟩
      have xb : x < 26 := by nlinarith [Nat.pow_le_pow_left hxy 2, Nat.pow_le_pow_left hyz 2]
      have yb : y < 31 := by nlinarith [Nat.pow_le_pow_left hyz 2]
      have zb : z < 44 := by nlinarith
      have finite : ∀ (x : Fin 26) (y : Fin 31) (z : Fin 44), 0 < x.val → x.val ≤ y.val → y.val ≤ z.val →
          x.val^2+y.val^2+z.val^2=1885 → Nat.gcd x.val (Nat.gcd y.val z.val)=1 →
          (x.val=12 ∧ y.val=29 ∧ z.val=30) ∨ (x.val=16 ∧ y.val=27 ∧ z.val=30) := by
        intro x
        fin_cases x <;> decide +kernel
      obtain h | h := finite ⟨x,xb⟩ ⟨y,yb⟩ ⟨z,zb⟩ hx hxy hyz he hg
      · obtain ⟨rfl,rfl,rfl⟩ := h
        simp
      · obtain ⟨rfl,rfl,rfl⟩ := h
        simp
    · intro ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with ht | ht <;> cases ht <;> norm_num [reps]
  rw [eqn]
  exact Set.encard_pair (by decide)

private def valid (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1^2+t.2.1^2+t.2.2^2=n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1)

private lemma valid_sound {n : ℕ} {t : ℕ × ℕ × ℕ} (h : valid n t = true) : t ∈ reps n := by
  change 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1^2+t.2.1^2+t.2.2^2=n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1
  exact of_decide_eq_true h

set_option maxRecDepth 30000 in
private def witnesses : Array ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := #[
'''
s+=',\n'.join('('+','.join('('+','.join(map(str,t))+')' for t in (r[n][:3] if len(r[n])>=3 else [(0,0,0)]*3))+')' for n in range(1886,4001))
s+='''
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem certificate : ∀ i : Fin 2115,
    let n := i.val + 1886
    let triple := witnesses[i.val]!
    decide (n % 4 = 0 ∨ n % 8 = 7) ||
      (valid n triple.1 && valid n triple.2.1 && valid n triple.2.2 &&
       decide (triple.1 ≠ triple.2.1 ∧ triple.1 ≠ triple.2.2 ∧ triple.2.1 ≠ triple.2.2)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem notTerm {n : ℕ} (hlo : 1885 < n) (hhi : n ≤ 4000) : ¬ IsTerm n := by
  have cert := certificate ⟨n-1886, by omega⟩
  have index : n-1886+1886=n := by omega
  dsimp only at cert
  rw [index] at cert
  rcases Bool.or_eq_true_iff.mp cert with ex | triple
  · have he := excluded (of_decide_eq_true ex)
    intro h
    rw [IsTerm, he, Set.encard_empty] at h
    simpa using h.2
  · obtain ⟨both,neq⟩ := Bool.and_eq_true_iff.mp triple
    obtain ⟨both,third⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
    let a := (witnesses[n-1886]!).1
    let b := (witnesses[n-1886]!).2.1
    let c := (witnesses[n-1886]!).2.2
    have ma : a ∈ reps n := valid_sound first
    have mb : b ∈ reps n := valid_sound second
    have mc : c ∈ reps n := valid_sound third
    have ne : a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true neq
    have small : ({a,b,c} : Set (ℕ × ℕ × ℕ)).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp [ne.1,ne.2.1]), Set.encard_pair ne.2.2]
      rfl
    have subset : ({a,b,c} : Set (ℕ × ℕ × ℕ)) ⊆ reps n := by
      intro t ht
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with ht | ht | ht
      · exact ht.symm ▸ ma
      · exact ht.symm ▸ mb
      · exact ht.symm ▸ mc
    have larger := Set.encard_le_encard subset
    rw [small] at larger
    intro h
    rw [h.2] at larger
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) larger

end Proof223733

#print axioms Proof223733.at1885
#print axioms Proof223733.notTerm
'''
(h/'Full733.lean').write_text(s)
(h/'Native733.lean').write_text(s.replace('decide +kernel','native_decide'))
