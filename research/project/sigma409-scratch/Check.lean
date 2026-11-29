import Mathlib

private def step (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n - 1

-- Each starting value from 2 to 300 reaches a prime within six iterations.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ n : Fin 299, ∃ i : Fin 7, (step^[i.val] (n.val + 2)).Prime := by
  decide +kernel

