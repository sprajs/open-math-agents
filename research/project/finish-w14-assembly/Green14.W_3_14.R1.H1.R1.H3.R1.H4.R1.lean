import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1

/-! Split the two odd distances from the red anchor at 91. -/
namespace OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 102 = true →
    (∀ q : Nat, 91 < q → q < 102 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 104 = true →
    (∀ q : Nat, 91 < q → q < 104 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H4 := by
  intro at102 at104 c p hp
  rcases hp with rfl | rfl
  · exact at102 c
  · exact at104 c

end OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1
