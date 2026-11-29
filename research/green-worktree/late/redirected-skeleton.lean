import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1
-- Credit: @sprajs
-- H2 := ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →     (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →     ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧       E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧       ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,         p ∣ M * (t + 1) - 1 - i →         (p ≤ 2 * i ∨ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H2 := by
  sorry

