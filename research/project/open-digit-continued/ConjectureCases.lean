import Blocks
import ComplementProduct
import ExactAnchor

/-! These constructions prove the strict inequality in `OeisA4290.conjecture`
for three families of moduli. -/

namespace DecimalConjectureCases

open OeisA4290

private theorem lt_record {k n : ℕ}
    (h : ∃ m < (10^(9*k)-1)/9, 0 < m ∧ n ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) :
    a n < a (10^k-1) := by
  rw [OMA.R_OeisA4290_conjecture_R1.a_ten_pow_sub_one]
  obtain ⟨m, hlt, hm⟩ := h
  exact (Nat.sInf_le (s := {v : ℕ | 0 < v ∧ n ∣ v ∧
    ∀ d ∈ Nat.digits 10 v, d = 0 ∨ d = 1}) hm).trans_lt hlt

theorem complement_mul_lt (l : List ℕ) (hbin : ∀ d ∈ l, d ≤ 1)
    (hpos : 0 < Nat.ofDigits 10 l) :
    a (10^l.length - 9 * Nat.ofDigits 10 l) < a (10^l.length-1) :=
  lt_record (DecimalComplementProduct.below_record l hbin hpos)

theorem repeated_mul_lt (d q k : ℕ) (hd : 0 < d) (hd9 : d ≤ 9) (hq : 0 < q)
    (hsize : q ≤ (10^k-1)/9) (hn : d*q < 10^k-1)
    (hbin : ∀ x ∈ Nat.digits 10 q, x = 0 ∨ x = 1) :
    a (d*q) < a (10^k-1) :=
  lt_record (DecimalBlocks.repeated_multiple d q k hd hd9 hq hsize hn hbin)

theorem three_block_mul_lt (l : List (Fin 3)) (hlen : 0 < l.length)
    (hsize : 1+9*DecimalComplementProduct.firstMask l < 10^l.length) :
    let h := l.length
    let n := 10^h * (1+9*DecimalComplementProduct.firstMask l) +
      (1+9*DecimalComplementProduct.secondMask l)
    a n < a (10^(2*h)-1) :=
  lt_record (DecimalComplementProduct.below_record_three_blocks_masks l hlen hsize).2.2

end DecimalConjectureCases

#print axioms DecimalConjectureCases.complement_mul_lt
#print axioms DecimalConjectureCases.repeated_mul_lt
#print axioms DecimalConjectureCases.three_block_mul_lt
