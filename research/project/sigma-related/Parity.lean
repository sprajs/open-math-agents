import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1

namespace SigmaParity
open Finset
open scoped ArithmeticFunction.sigma

private theorem geometric_odd {p : ℕ} (hp : Odd p) (e : ℕ) :
    Odd (∑ k ∈ range (e+1), p^k) ↔ Even e := by
  rw [odd_sum_iff_odd_card_odd]
  simpa [hp.pow] using (Nat.odd_add_one : Odd (e + 1) ↔ ¬ Odd e) |>.trans Nat.not_odd_iff_even

private theorem exponents_even {n : ℕ} (hn : n ≠ 0) (hs : Odd (σ 1 n)) :
    ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p) := by
  intro p hp htwo
  have prime := Nat.prime_of_mem_primeFactors hp
  have odd := prime.odd_of_ne_two htwo
  have hprod : Odd (∏ q ∈ n.primeFactors, ∑ j ∈ range (n.factorization q + 1), q^j) := by
    rwa [← Nat.sum_divisors hn, ← ArithmeticFunction.sigma_one_apply]
  have dvd : (∑ j ∈ range (n.factorization p + 1), p^j) ∣
      ∏ q ∈ n.primeFactors, ∑ j ∈ range (n.factorization q + 1), q^j :=
    dvd_prod_of_mem _ hp
  obtain ⟨t, ht⟩ := dvd
  rw [ht] at hprod
  exact (geometric_odd odd _).mp (Nat.odd_mul.mp hprod).1

private theorem step_ge (n : ℕ) (hn : 1 < n) : n ≤ σ 1 n - 1 := by
  have members : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with h | h
    · rw [h]
      exact Nat.one_mem_divisors.mpr (by omega)
    · rw [h]
      exact Nat.mem_divisors_self n (by omega)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) members (by intros; omega)
  rw [sum_pair (by omega : (1 : ℕ) ≠ n), ← ArithmeticFunction.sigma_one_apply] at hsum
  omega

end SigmaParity
