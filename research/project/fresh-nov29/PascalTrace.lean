import OMAReductions.R_oeis_a394957_R1

/-! The Pascal rows through 400 are certified by sorting the pairwise sums. -/

namespace OMA.PascalSums

private def coefficient (n i : ℕ) : ℕ := n.factorial / (i.factorial * (n-i).factorial)

private def row (n : ℕ) : List ℕ := (List.range (n/2+1)).map (coefficient n)

private def sums : List ℕ → List ℕ
  | [] => []
  | a :: as => ((a :: as).map (a + ·)) ++ sums as

private theorem mem_sums (l : List ℕ) (s : ℕ) :
    s ∈ sums l ↔ ∃ i j : ℕ, ∃ hij : i ≤ j, ∃ hj : j < l.length,
      l[i]'(lt_of_le_of_lt hij hj) + l[j] = s := by
  induction l with
  | nil => simp [sums]
  | cons a l ih =>
    rw [sums, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨b, hb, rfl⟩ | ⟨i, j, hij, hj, rfl⟩)
      · obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hb
        exact ⟨0, j, Nat.zero_le _, hj, by simpa using congrArg (a + ·) he⟩
      · exact ⟨i+1, j+1, by omega, by simpa using Nat.succ_lt_succ hj, by simp⟩
    · rintro ⟨i, j, hij, hj, h⟩
      cases i with
      | zero =>
        left
        exact ⟨_, List.getElem_mem (l := a :: l) (n := j) hj, h⟩
      | succ i =>
        right
        obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
        refine ⟨i, j, by omega, ?_, ?_⟩
        · simpa using hj
        · simpa using h

private theorem sums_length (l : List ℕ) : (sums l).length = (l.length+1).choose 2 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [sums, List.length_append, List.length_map, ih, List.length_cons,
      Nat.choose_succ_succ (l.length+1) 1, Nat.choose_one_right]

private theorem row_get (n i : ℕ) (h : i < (row n).length) : (row n)[i] = n.choose i := by
  have hi : i ≤ n := by simp [row] at h; omega
  simp [row, coefficient, Nat.choose_eq_factorial_div_factorial hi]

private theorem sumset_eq (n : ℕ) : (sums (row n)).toFinset = OMA.S_oeis_a394957.sumset n := by
  ext s
  simp only [List.mem_toFinset, mem_sums, OMA.S_oeis_a394957.sumset, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, hij, hj, h⟩
    rw [row_get, row_get] at h
    have hj' : j < n/2+1 := by simpa [row] using hj
    exact ⟨i, j, ⟨⟨by omega, hj'⟩, hij⟩, h⟩
  · rintro ⟨i, j, ⟨⟨_, hj⟩, hij⟩, h⟩
    exact ⟨i, j, hij, by simpa [row] using hj, by rwa [row_get, row_get]⟩

private def increasing : List ℕ → Bool
  | a :: b :: tail => decide (a < b) && increasing (b :: tail)
  | _ => true

private theorem increasing_pairwise (l : List ℕ) (h : increasing l = true) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b tail =>
      have hb := Bool.and_eq_true_iff.mp h
      have hab : a < b := of_decide_eq_true hb.1
      have ht := ih hb.2
      refine List.pairwise_cons.mpr ⟨?_, ht⟩
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hab
      · exact hab.trans (List.rel_of_pairwise_cons ht hx)

private theorem cardinal_of_increasing (n : ℕ)
    (h : increasing ((sums (row n)).mergeSort) = true) :
    (OMA.S_oeis_a394957.sumset n).card = (n/2+2).choose 2 := by
  have nd : (sums (row n)).Nodup := List.nodup_mergeSort.mp <|
    (increasing_pairwise _ h).imp (fun hlt => Nat.ne_of_lt hlt)
  rw [← sumset_eq, List.toFinset_card_of_nodup nd, sums_length]
  simp [row, Nat.add_assoc]


private def matchesSquare (n d : ℕ) : Bool :=
  decide (4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2))

private def exceptional (n : ℕ) : Bool :=
  ([6, 7, 19, 52] : List ℕ).contains n || (List.range 22).any (matchesSquare n)

private theorem exceptional_sound {n : ℕ} (h : exceptional n = true) :
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2) := by
  rcases Bool.or_eq_true_iff.mp h with hn | hd
  · have hm : n ∈ ([6, 7, 19, 52] : List ℕ) := List.contains_iff_mem.mp hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨d, _, h⟩ := List.any_eq_true.mp hd
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, of_decide_eq_true h⟩)))

private def verified (n : ℕ) : Bool :=
  exceptional n || increasing ((sums (row n)).mergeSort)

private theorem of_verified {n : ℕ} (ok : verified n = true)
    (h : (OMA.S_oeis_a394957.sumset n).card < (n/2+2).choose 2) :
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2) := by
  rcases Bool.or_eq_true_iff.mp ok with h₁ | h₂
  · exact exceptional_sound h₁
  · exact (h.ne (cardinal_of_increasing n h₂)).elim

set_option pp.maxSteps 3000
#reduce verified 3
#reduce verified 29
#reduce row 5
#reduce List.mergeSort [3,1,2]
end OMA.PascalSums
