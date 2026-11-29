import Mathlib

/-!
# Missing base-p carries in Erdős 396

If a power p^a divides n-j, then n has residue j modulo each of the first a
powers of p once the modulus exceeds j. Doubling n cannot carry across
those positions whose modulus exceeds 2j. This limits how large a can be
if p^a also divides the central binomial coefficient.
-/

namespace Erdos396CarryBound

open Finset

theorem carry_gap_bound {p n j a s : ℕ} (prime : p.Prime) (hj : j ≤ n)
    (shift : p ^ a ∣ n - j) (binomial : p ^ a ∣ n.centralBinom)
    (cutoff : 2 * j < p ^ (s + 1)) :
    2 * a ≤ Nat.log p (n + n) + s := by
  let L := Nat.log p (n + n)
  let carries := (Ico 1 (L + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i
  have val : n.centralBinom.factorization p = carries.card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' prime (show L < L + 1 by omega)
  have required : a ≤ carries.card := by
    rw [← val]
    exact (prime.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp binomial
  have basic : carries.card ≤ L := by
    have le := card_le_card (show carries ⊆ Ico 1 (L + 1) from filter_subset _ _)
    simpa using le
  have gap : carries ⊆ Ico 1 (s + 1) ∪ Ico (a + 1) (L + 1) := by
    intro i hi
    obtain ⟨range, hasCarry⟩ := mem_filter.mp hi
    obtain ⟨lower, upper⟩ := mem_Ico.mp range
    apply mem_union.mpr
    by_cases early : i ≤ s
    · exact Or.inl (mem_Ico.mpr ⟨lower, by omega⟩)
    by_cases late : a < i
    · exact Or.inr (mem_Ico.mpr ⟨by omega, upper⟩)
    have big : 2 * j < p ^ i := cutoff.trans_le
      (Nat.pow_le_pow_right prime.pos (by omega))
    have zero : (n - j) % p ^ i = 0 := Nat.dvd_iff_mod_eq_zero.mp
      ((pow_dvd_pow p (by omega : i ≤ a)).trans shift)
    have residue : n % p ^ i = j := by
      calc
        _ = ((n - j) + j) % p ^ i := by rw [Nat.sub_add_cancel hj]
        _ = j := by
          rw [Nat.add_mod, zero, Nat.mod_eq_of_lt (show j < p ^ i by omega), zero_add,
            Nat.mod_eq_of_lt (show j < p ^ i by omega)]
    rw [residue] at hasCarry
    omega
  have upper : carries.card ≤ s + (L + 1 - (a + 1)) := by
    exact (card_le_card gap).trans (by simpa using card_union_le (Ico 1 (s + 1)) (Ico (a + 1) (L + 1)))
  change 2 * a ≤ L + s
  omega

theorem witness_prime_power_bound {p n k j a : ℕ} (prime : p.Prime)
    (positive : 0 < n) (hj : j ≤ k) (hk : k ≤ n) (offset : 2 * j < p)
    (shift : p ^ a ∣ n - j) (witness : n.descFactorial (k + 1) ∣ n.centralBinom) :
    p ^ (2 * a) ≤ 2 * n := by
  have factor : n - j ∣ n.descFactorial (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem _ (mem_range.mpr (by omega))
  have logarithm := carry_gap_bound prime (hj.trans hk) shift
    (shift.trans (factor.trans witness)) (s := 0) (by simpa using offset)
  exact Nat.pow_le_of_le_log (by omega : 2 * n ≠ 0)
    (by simpa only [two_mul, Nat.add_zero] using logarithm)

end Erdos396CarryBound

#print axioms Erdos396CarryBound.carry_gap_bound
#print axioms Erdos396CarryBound.witness_prime_power_bound
