import OMAReductions.R_Green14_W_3_14_R1_H1_R1

namespace GreenGapThree

private def color (i : ℕ) : Bool :=
  (0x0050006080805008080310004c00a0804140088006100420 : ℕ).testBit i

-- The 185-site version with the red sites fixed at 91 and 94 is false.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem window185 : color 91 = true ∧ color 94 = true ∧
    (∀ q, 91 < q → q < 94 → color q = false) ∧
    ¬ (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → color (a+t.val*d) = b) := by
  refine ⟨by decide, by decide, fun q hq hq' => ?_, ?_⟩
  · interval_cases q <;> decide
  · rintro ⟨b, a, d, hd, hb, h⟩
    cases b
    · change a + 13*d < 185 at hb
      have forbids : ∀ (u : Fin 185) (k : Fin 15),
          0 < k.val → u.val + 13*k.val < 185 →
          ¬ ∀ t : Fin 14, color (u.val + t.val*k.val) = false := by decide +kernel
      exact forbids ⟨a, by omega⟩ ⟨d, by omega⟩ hd hb (fun t => h t (by change t.val ≤ 13; omega))
    · change a + 2*d < 185 at hb
      have forbids : ∀ (u : Fin 185) (k : Fin 93),
          0 < k.val → u.val + 2*k.val < 185 →
          ¬ ∀ t : Fin 3, color (u.val + t.val*k.val) = true := by decide +kernel
      exact forbids ⟨a, by omega⟩ ⟨d, by omega⟩ hd hb
        (fun t => h ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))

theorem eitherExtension (c : ℕ → Bool) (hc : ∀ i < 185, c i = color i) :
    (∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 13)*d < 186 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b) := by
  cases h185 : c 185
  · refine ⟨false, 3, 14, by decide, by decide, ?_⟩
    intro t _
    fin_cases t <;> first | exact h185 | exact (hc _ (by decide)).trans (by decide)
  · refine ⟨true, 39, 73, by decide, by decide, ?_⟩
    intro t ht
    fin_cases t <;> first | exact h185 | exact (hc _ (by decide)).trans (by decide) | contradiction

end GreenGapThree

#print axioms GreenGapThree.window185
#print axioms GreenGapThree.eitherExtension
