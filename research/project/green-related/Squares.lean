import Mathlib
example : ¬ IsSquare (2 : ℕ) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_nonsquares : ∀ n : Fin 197, ¬ IsSquare (∏ j ∈ Finset.Icc 1 (n.val + 4), (j ^ 2 + 1)) := by
  decide +kernel

#print axioms finite_nonsquares
