import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1

/-! Kernel-checked divisor-sum orbits for all starting values from 2 to 300. -/

private def step (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ((n.primeFactorsList.dedup).map (fun p =>
      ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k)).prod - 1

private theorem step_eq (n : ℕ) : step n = ArithmeticFunction.sigma 1 n - 1 := by
  by_cases hn : n = 0
  · simp [step, hn]
  · have same : n.primeFactorsList.dedup.toFinset = n.primeFactors := by simp
    rw [step, if_neg hn, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn, ← same]
    rw [List.prod_toFinset _ (List.nodup_dedup _)]

private def hitsPrime : ℕ → ℕ → Bool
  | 0, n => decide n.Prime
  | j + 1, n => decide n.Prime || hitsPrime j (step n)

private theorem hitsPrime_sound (j n : ℕ) (h : hitsPrime j n = true) :
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime := by
  induction j generalizing n with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ j ih =>
    change (decide n.Prime || hitsPrime j (step n)) = true at h
    simp only [Bool.or_eq_true] at h
    rcases h with hp | hnext
    · exact ⟨0, of_decide_eq_true hp⟩
    · obtain ⟨i, hi⟩ := ih _ hnext
      exact ⟨i + 1, by simpa only [Function.iterate_succ_apply, step_eq] using hi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested : (List.range' 2 299).all (hitsPrime 6) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1.H1 := by
  intro n hn hu
  exact hitsPrime_sound 6 n (List.all_eq_true.mp tested _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
