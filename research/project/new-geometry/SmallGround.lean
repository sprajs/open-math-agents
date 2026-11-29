import FormalConjectures.ErdosProblems.«643»

/-! Exact Erdős 643 threshold before two disjoint edges fit in the ground set. -/

namespace NewErdos643
open Finset
open scoped Classical

/-- On fewer than twice the edge size, every uniform family avoids the forbidden pattern. -/
theorem free_of_ground_lt_twice {n t : ℕ} (small : n < 2 * t)
    (H : Finset (Finset (Fin n))) (uniform : H.IsUniform t) :
    ¬ H.HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, disjoint, rest⟩
  have bound : (A ∪ B).card ≤ n := by
    simpa using card_le_card (subset_univ (A ∪ B))
  rw [card_union_of_disjoint disjoint, uniform A hA, uniform B hB] at bound
  omega

/-- In this range, one more than the complete uniform family would be required. -/
theorem forcingThreshold_eq_choose_succ {n t : ℕ} (small : n < 2 * t) :
    Erdos643.forcingThreshold n t = n.choose t + 1 := by
  classical
  let edges := (univ : Finset (Fin n)).powersetCard t
  have allUniform : edges.IsUniform t := fun e he => (mem_powersetCard.mp he).2
  obtain ⟨H, uniform, free, size⟩ := Erdos643.exists_avoiding_maximizer n t
  have upper : H.card ≤ n.choose t := by
    have sub : H ⊆ edges := fun e he => mem_powersetCard.mpr ⟨subset_univ _, uniform e he⟩
    simpa [edges] using card_le_card sub
  have lower : n.choose t < Erdos643.forcingThreshold n t := by
    by_contra! bound
    have repeated := (Erdos643.forcingThreshold_le_iff n t _).mp bound edges allUniform
      (by simp [edges])
    exact free_of_ground_lt_twice small edges allUniform repeated
  omega

/-- The complete uniform family is extremal whenever two disjoint edges cannot fit. -/
theorem extremal_eq_choose_of_lt_twice {n t : ℕ} (small : n < 2 * t) :
    Hypergraph.extremalNumber n t (fun H => ¬ H.HasRepeatedDisjointUnion) = n.choose t := by
  have h := forcingThreshold_eq_choose_succ small
  unfold Erdos643.forcingThreshold at h
  omega

#print axioms forcingThreshold_eq_choose_succ
end NewErdos643
