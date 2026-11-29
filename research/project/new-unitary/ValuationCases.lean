import Mathlib
private theorem double_zero {m d : ℕ} (hm : m % d = 0)
    (hn : m % (2*d) ≠ d) : m % (2*d) = 0 := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
  have remainder : m % (2*d) = d * (t % 2) := by
    rw [ht, Nat.mul_comm 2 d, Nat.mul_mod_mul_left]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · simpa [h] using remainder
  · exact (hn (by simpa [h] using remainder)).elim

set_option maxHeartbeats 2000000 in
theorem valuation_cases (m : ℕ) (hd : 1048576 ∣ m)
    (blocked : ∀ level ∈ ({21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      m % (2*2^level) ≠ 2^level) :
    m % 2097152 = 1048576 ∨ m % 33554432 = 16777216 ∨ 2^33 ∣ m := by
  have c20 : m % 1048576 = 0 := Nat.mod_eq_zero_of_dvd hd
  by_cases l20 : m % 2097152 = 1048576
  · exact Or.inl l20
  have c21 : m % 2097152 = 0 := double_zero c20 l20
  have c22 : m % 4194304 = 0 := by
    apply double_zero c21
    simpa using blocked 21 (by decide)
  have c23 : m % 8388608 = 0 := by
    apply double_zero c22
    simpa using blocked 22 (by decide)
  have c24 : m % 16777216 = 0 := by
    apply double_zero c23
    simpa using blocked 23 (by decide)
  by_cases l24 : m % 33554432 = 16777216
  · exact Or.inr (Or.inl l24)
  have c25 : m % 33554432 = 0 := double_zero c24 l24
  have c26 : m % 67108864 = 0 := by
    apply double_zero c25
    simpa using blocked 25 (by decide)
  have c27 : m % 134217728 = 0 := by
    apply double_zero c26
    simpa using blocked 26 (by decide)
  have c28 : m % 268435456 = 0 := by
    apply double_zero c27
    simpa using blocked 27 (by decide)
  have c29 : m % 536870912 = 0 := by
    apply double_zero c28
    simpa using blocked 28 (by decide)
  have c30 : m % 1073741824 = 0 := by
    apply double_zero c29
    simpa using blocked 29 (by decide)
  have c31 : m % 2147483648 = 0 := by
    apply double_zero c30
    simpa using blocked 30 (by decide)
  have c32 : m % 4294967296 = 0 := by
    apply double_zero c31
    simpa using blocked 31 (by decide)
  have c33 : m % 8589934592 = 0 := by
    apply double_zero c32
    simpa using blocked 32 (by decide)
  exact Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero c33))
