import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1

private def step (n : ℕ) : ℕ := (n.divisorsAntidiagonalList.map Prod.fst).sum - 1

private theorem step_eq (n : ℕ) : step n = ArithmeticFunction.sigma 1 n - 1 := by
  let divs := n.divisorsAntidiagonalList.map Prod.fst
  have same : divs.toFinset = n.divisors := by
    rw [← Nat.image_fst_divisorsAntidiagonal, ← Nat.toFinset_divisorsAntidiagonalList]
    ext d
    simp [divs]
  have unique : divs.Nodup := Nat.sortedLT_map_fst_divisorsAntidiagonalList.nodup
  have sums : (∑ d ∈ divs.toFinset, d) = divs.sum := by
    simpa using List.sum_toFinset (fun d : ℕ => d) unique
  simpa [step, divs, ArithmeticFunction.sigma_one_apply] using
    congrArg (fun s : Nat => s - 1) ((same ▸ sums).symm)

private def hitsPrime : ℕ → ℕ → Bool
  | 0, n => decide n.Prime
  | j + 1, n => decide n.Prime || hitsPrime j (step n)

private theorem hitsPrime_sound (j n : ℕ) (h : hitsPrime j n = true) :
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime := by
  induction j generalizing n with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ j ih =>
    rcases Bool.or_eq_true.mp h with hp | hnext
    · exact ⟨0, of_decide_eq_true hp⟩
    · obtain ⟨i, hi⟩ := ih _ hnext
      exact ⟨i + 1, by simpa only [Function.iterate_succ_apply, step_eq] using hi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested : (List.range' 2 30).all (hitsPrime 6) = true := by
  decide +kernel

theorem goal (n : ℕ) (hn : 1 < n) (hu : n ≤ 31) :
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime :=
  hitsPrime_sound 6 n (List.all_eq_true.mp tested _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
