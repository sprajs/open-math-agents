import Lean
set_option maxRecDepth 200 in
set_option maxHeartbeats 1000 in
example : (2^100000 : Nat).log2 = 100000 := by decide +kernel
