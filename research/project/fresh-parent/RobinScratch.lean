import Mathlib

open scoped ArithmeticFunction.sigma
open Finset

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    (n.primeFactorsList.dedup.map fun p =>
      ∑ j ∈ range (n.primeFactorsList.count p + 1), p ^ j).prod

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = σ 1 n := by
  by_cases h : n = 0
  · simp [sigmaFast, h]
  · have same : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
      change n.primeFactorsList.dedup.toFinset = n.primeFactorsList.toFinset
      ext p
      simp only [List.mem_toFinset, List.mem_dedup]
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h, ← same]
    rw [List.prod_toFinset _ (List.nodup_dedup _)]
    simp only [sigmaFast, if_neg h, Nat.primeFactorsList_count_eq]

private def bounds (start length : ℕ) : Bool :=
  (List.range' start length).all fun n =>
    decide ((sigmaFast n * 55440)^28 * 55440 < (232128 * n)^28 * n)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem sample : bounds 4961 80 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem refSigma : σ 1 55440 = 232128 := by
  rw [← sigmaFast_eq]
  decide +kernel
