import Mathlib

/-!
Conditional reduction of Radcliffe's 0/1-multiple problem by removing powers of 2 and 5.
-/

namespace DecimalPadding

open Finset

private def ones (k : ℕ) : ℕ := ∑ i ∈ range k, 10^i

private theorem ones_eq (k : ℕ) : ones k = (10^k-1)/9 := by
  simpa [ones] using Nat.geomSum_eq (m := 10) (by decide) k

private theorem ones_add (s t : ℕ) : ones (s+t) = ones s + 10^s * ones t := by
  simp only [ones, sum_range_add, pow_add, mul_sum]

private theorem ones_mono {s t : ℕ} (h : s ≤ t) : ones s ≤ ones t :=
  sum_le_sum_of_subset (range_mono h)

private theorem ones_positive (s : ℕ) (h : 0 < s) : 0 < ones s := by
  unfold ones
  have mem : 0 ∈ range s := mem_range.mpr h
  have hh : 10^0 ≤ ∑ i ∈ range s, 10^i := single_le_sum (fun i _ => Nat.zero_le (10^i)) mem
  exact Nat.lt_of_lt_of_le (by decide : 0 < 10^0) hh

def Witness (n k : ℕ) : Prop :=
  ∃ m < (10^(9*k)-1)/9, 0 < m ∧ n ∣ m ∧
    ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

def WeakWitness (n k : ℕ) : Prop :=
  ∃ m ≤ (10^(9*k)-1)/9, 0 < m ∧ n ∣ m ∧
    ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

theorem pad {g r j k s : ℕ} (hg : g ∣ 10^s) (hpos : 0 < s) (hspace : s+9*j ≤ 9*k)
    (h : WeakWitness r j) : Witness (g*r) k := by
  obtain ⟨m, hsize, hm, hdiv, digits⟩ := h
  have hb : 10^s * m ≤ 10^s * ones (9*j) := Nat.mul_le_mul_left _ (by simpa [ones_eq] using hsize)
  have ht : 10^s * ones (9*j) < ones (s+9*j) := by
    rw [ones_add]
    have := ones_positive s hpos
    omega
  refine ⟨10^s*m, ?_, by positivity, Nat.mul_dvd_mul hg hdiv, ?_⟩
  · rw [← ones_eq]
    exact (hb.trans_lt ht).trans_le (ones_mono hspace)
  · intro d hd
    rw [Nat.digits_base_pow_mul (by decide) hm] at hd
    rcases List.mem_append.mp hd with h | h
    · exact Or.inl (List.mem_replicate.mp h).2
    · exact digits d h

theorem decadeGain (s : ℕ) (hs : 4 ≤ s) : 10^((s+8)/9) ≤ 2^s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases ht : s < 13
    · interval_cases s <;> decide
    · let t := s-9
      have ht4 : 4 ≤ t := by dsimp [t]; omega
      have hts : t < s := by dsimp [t]; omega
      have e1 : (s+8)/9 = (t+8)/9 + 1 := by dsimp [t]; omega
      have e2 : s = t+9 := by dsimp [t]; omega
      calc
        10^((s+8)/9) = 10^((t+8)/9)*10 := by rw [e1, pow_succ]
        _ ≤ 2^t * 2^9 := Nat.mul_le_mul (ih t hts ht4) (by decide)
        _ = 2^s := by rw [← pow_add, ← e2]

theorem quotient_small {g r k d : ℕ} (hd : d ≤ k) (hg : 10^d ≤ g)
    (hn : g*r < 10^k) : r ≤ 10^(k-d)-1 := by
  have h : 10^d*r < 10^d * 10^(k-d) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
    exact (Nat.mul_le_mul_right _ hg).trans_lt hn
  have hr : r < 10^(k-d) := Nat.lt_of_mul_lt_mul_left h
  omega

theorem factor_case {a b r k : ℕ} (s : ℕ) (hs : s = max a b) (hpos : 0 < s)
    (hl : 4 ≤ s ∨ 10 ≤ 2^a*5^b) (hn : (2^a*5^b)*r < 10^k) (hr : 0 < r) (hc : Nat.Coprime r 10)
    (bound : ∀ j r : ℕ, 0 < r → r ≤ 10^j-1 → Nat.Coprime r 10 → WeakWitness r j) :
    Witness ((2^a*5^b)*r) k := by
  let d := (s+8)/9
  have hg : 10^d ≤ 2^a*5^b := by
    by_cases large : 4 ≤ s
    · apply (decadeGain s large).trans
      rcases le_total a b with h | h
      · rw [hs, max_eq_right h]
        exact (Nat.pow_le_pow_left (by decide : 2 ≤ 5) b).trans (by
          have hp : 1 ≤ 2^a := Nat.one_le_pow a 2 (by decide)
          simpa using Nat.mul_le_mul_right (5^b) hp)
      · rw [hs, max_eq_left h]
        have hp : 1 ≤ 5^b := Nat.one_le_pow b 5 (by decide)
        simpa using Nat.mul_le_mul_left (2^a) hp
    · have he : d = 1 := by dsimp [d]; omega
      rw [he, pow_one]
      exact hl.resolve_left large
  have hd : d ≤ k := by
    by_contra! hbad
    have hp : 10^k ≤ 10^d := Nat.pow_le_pow_right (by decide) hbad.le
    have hlarge : 2^a*5^b ≤ (2^a*5^b)*r := by
      simpa using Nat.mul_le_mul_left (2^a*5^b) hr
    exact (hp.trans (hg.trans hlarge)).not_gt hn
  have hdvd : 2^a*5^b ∣ 10^s := by
    rw [show (10:ℕ) = 2*5 by decide, mul_pow]
    rw [hs]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (le_max_left _ _)) (pow_dvd_pow 5 (le_max_right _ _))
  apply pad hdvd (by omega) (j := k-d) (s := s)
  · dsimp [d] at *
    omega
  · exact bound _ r hr (quotient_small hd hg hn) hc

theorem small_powers {a b : ℕ} (hpos : 0 < max a b) (small : 2^a * 5^b < 10) :
    2^a * 5^b ∈ ([2,4,5,8] : List ℕ) := by
  have ha : a ≤ 3 := by
    by_contra! h
    have lower : 2^4 ≤ 2^a := Nat.pow_le_pow_right (by decide) h
    have hp : 1 ≤ 5^b := Nat.one_le_pow b 5 (by decide)
    have mul : 2^a ≤ 2^a*5^b := by simpa using Nat.mul_le_mul_left (2^a) hp
    omega
  have hb : b ≤ 1 := by
    by_contra! h
    have lower : 5^2 ≤ 5^b := Nat.pow_le_pow_right (by decide) h
    have hp : 1 ≤ 2^a := Nat.one_le_pow a 2 (by decide)
    have mul : 5^b ≤ 2^a*5^b := by simpa using Nat.mul_le_mul_right (5^b) hp
    omega
  interval_cases a <;> interval_cases b <;> norm_num at * 

end DecimalPadding

#print axioms DecimalPadding.factor_case

#print axioms DecimalPadding.small_powers
