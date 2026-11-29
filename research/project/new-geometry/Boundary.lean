import FormalConjectures.ErdosProblems.«643»

/-! The exact Erdős 643 boundary at twice the edge size. -/

namespace NewErdos643Boundary
open Finset
open scoped Classical

private def compl {n : ℕ} (E : Finset (Fin n)) := univ \ E

private theorem compl_compl {n : ℕ} (E : Finset (Fin n)) : compl (compl E) = E := by
  simp [compl, Finset.sdiff_sdiff_eq_self (subset_univ E)]

private theorem compl_injective (n : ℕ) : Function.Injective (@compl n) := by
  intro E F h
  simpa only [compl_compl] using congrArg compl h

/-- Only one pair of complementary edges can be present in an avoiding family. -/
private theorem complementary_overlap_le_one {n : ℕ} (H : Finset (Finset (Fin n)))
    (free : ¬ H.HasRepeatedDisjointUnion) (v : Fin n) :
    ((H.filter (fun E => v ∈ E)) ∩
      ((H.filter (fun E => v ∉ E)).image compl)).card ≤ 1 := by
  apply card_le_one.mpr
  intro A hA C hC
  by_contra ne
  obtain ⟨hAH, hvA⟩ := mem_filter.mp (mem_inter.mp hA).1
  obtain ⟨B, hB, hBA⟩ := mem_image.mp (mem_inter.mp hA).2
  obtain ⟨hBH, hvB⟩ := mem_filter.mp hB
  obtain ⟨hCH, hvC⟩ := mem_filter.mp (mem_inter.mp hC).1
  obtain ⟨D, hD, hDC⟩ := mem_image.mp (mem_inter.mp hC).2
  obtain ⟨hDH, hvD⟩ := mem_filter.mp hD
  have AB : Disjoint A B := by rw [← hBA]; exact Finset.sdiff_disjoint
  have CD : Disjoint C D := by rw [← hDC]; exact Finset.sdiff_disjoint
  have unionEq : A ∪ B = C ∪ D := by
    rw [← hBA, ← hDC]
    simp [compl, sdiff_union_of_subset (subset_univ B), sdiff_union_of_subset (subset_univ D)]
  have BD : B ≠ D := fun h => ne (hBA.symm.trans ((congrArg compl h).trans hDC))
  apply free
  exact ⟨A, hAH, B, hBH, C, hCH, D, hDH, AB, CD, unionEq,
    (fun h => hvB (h ▸ hvA)), (fun h => hvD (h ▸ hvC)), ne,
    (fun h => hvD (h ▸ hvA)), (fun h => hvB (h ▸ hvC)), BD⟩

/-- An avoiding uniform family on exactly twice the edge size has at most a star plus one edge. -/
theorem card_le_star_plus_one {n t : ℕ} (size : n = 2 * t) (positive : 0 < t)
    (H : Finset (Finset (Fin n))) (uniform : H.IsUniform t)
    (free : ¬ H.HasRepeatedDisjointUnion) : H.card ≤ (n - 1).choose (t - 1) + 1 := by
  classical
  let v : Fin n := ⟨0, by omega⟩
  let Q := H.filter (fun E => v ∈ E)
  let R := H.filter (fun E => v ∉ E)
  let I := R.image compl
  let P := ((univ : Finset (Fin n)).powersetCard t).filter (fun E => {v} ⊆ E)
  have Qsub : Q ⊆ P := by
    intro E hE
    obtain ⟨hEH, hv⟩ := mem_filter.mp hE
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, uniform E hEH⟩,
      singleton_subset_iff.mpr hv⟩
  have Isub : I ⊆ P := by
    intro E hE
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hE
    obtain ⟨hFH, hv⟩ := mem_filter.mp hF
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · simpa [compl, card_sdiff_of_subset (subset_univ F), uniform F hFH, size] using
        (show 2 * t - t = t by omega)
    · simpa [compl] using hv
  have Pcard : P.card = (n - 1).choose (t - 1) := by
    simpa [P] using card_filter_powersetCard_subset ({v} : Finset (Fin n)) univ t
      (by simp) (by simp; omega)
  have Icard : I.card = R.card := card_image_of_injective _ (compl_injective n)
  have overlap : (Q ∩ I).card ≤ 1 := complementary_overlap_le_one H free v
  have covers := card_union_add_card_inter Q I
  have unionBound : (Q ∪ I).card ≤ P.card := card_le_card (union_subset Qsub Isub)
  have partition : Q.card + R.card = H.card := card_filter_add_card_filter_not (fun E => v ∈ E)
  omega

private theorem star_plus_one_free {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (E : Finset α) (v : α)
    (star : ∀ F ∈ S, v ∈ F) : ¬ (insert E S).HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, AB, CD, unionEq, neAB, neCD, neAC, neAD, neBC, neBD⟩
  have pick {X Y : Finset α} (hX : X ∈ insert E S) (hY : Y ∈ insert E S)
      (disj : Disjoint X Y) : X = E ∨ Y = E := by
    by_cases hXE : X = E
    · exact Or.inl hXE
    · refine Or.inr ?_
      by_contra hYE
      have hx := star X ((mem_insert.mp hX).resolve_left hXE)
      have hy := star Y ((mem_insert.mp hY).resolve_left hYE)
      exact disjoint_left.mp disj hx hy
  rcases pick hA hB AB with rfl | rfl <;>
    rcases pick hC hD CD with rfl | rfl <;> contradiction

/-- A full star and one extra edge attain the upper bound on twice the edge size. -/
theorem forcingThreshold_at_twice (t : ℕ) (positive : 0 < t) :
    Erdos643.forcingThreshold (2 * t) t = (2 * t - 1).choose (t - 1) + 2 := by
  classical
  let n := 2 * t
  let v : Fin n := ⟨0, by dsimp [n]; omega⟩
  let S := ((univ : Finset (Fin n)).powersetCard t).filter (fun E => {v} ⊆ E)
  have star (E : Finset (Fin n)) (he : E ∈ S) : v ∈ E :=
    singleton_subset_iff.mp (mem_filter.mp he).2
  have Ssize : S.card = (n - 1).choose (t - 1) := by
    simpa [S] using card_filter_powersetCard_subset ({v} : Finset (Fin n)) univ t
      (by simp) (by simp; omega)
  have enough : t ≤ (univ.erase v).card := by simp; dsimp [n]; omega
  obtain ⟨E, hE⟩ := powersetCard_nonempty.mpr enough
  obtain ⟨Esub, Esize⟩ := mem_powersetCard.mp hE
  have away : v ∉ E := fun h => (mem_erase.mp (Esub h)).1 rfl
  have notMem : E ∉ S := fun he => away (star E he)
  have uniform : (insert E S).IsUniform t := by
    intro F hF
    rcases mem_insert.mp hF with rfl | hF
    · exact Esize
    · exact (mem_powersetCard.mp (mem_filter.mp hF).1).2
  have free := star_plus_one_free S E v star
  have lower : S.card + 1 < Erdos643.forcingThreshold n t := by
    by_contra! bound
    apply free
    exact (Erdos643.forcingThreshold_le_iff n t _).mp bound (insert E S) uniform
      (by simp [card_insert_of_notMem notMem])
  obtain ⟨H, Huniform, Hfree, Hsize⟩ := Erdos643.exists_avoiding_maximizer n t
  have upper := card_le_star_plus_one (show n = 2 * t by rfl) positive H Huniform Hfree
  dsimp [n] at Ssize lower Hsize upper
  omega

#print axioms card_le_star_plus_one
#print axioms forcingThreshold_at_twice
end NewErdos643Boundary
