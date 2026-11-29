import OMAReductions.R_oeis_a394957_R1

/-! The Pascal rows through 400 are certified by sorting the pairwise sums. -/

namespace OMA.PascalSums

private def rowRun (n i value : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => value :: rowRun n (i+1) (value * (n-i) / (i+1)) k

private theorem rowRun_eq (n i k : ℕ) :
    rowRun n i (n.choose i) k = (List.range' i k).map n.choose := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [rowRun, List.range'_succ, List.map_cons,
      ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega : 0 < i+1), ih]

private def row (n : ℕ) : List ℕ := rowRun n 0 1 (n/2+1)

private theorem row_eq (n : ℕ) : row n = (List.range (n/2+1)).map n.choose := by
  simpa [row, List.range_eq_range'] using rowRun_eq n 0 (n/2+1)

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
  simp [row_eq]

private theorem sumset_eq (n : ℕ) : (sums (row n)).toFinset = OMA.S_oeis_a394957.sumset n := by
  ext s
  simp only [List.mem_toFinset, mem_sums, OMA.S_oeis_a394957.sumset, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, hij, hj, h⟩
    rw [row_get, row_get] at h
    have hj' : j < n/2+1 := by simpa [row_eq] using hj
    exact ⟨i, j, ⟨⟨by omega, hj'⟩, hij⟩, h⟩
  · rintro ⟨i, j, ⟨⟨_, hj⟩, hij⟩, h⟩
    exact ⟨i, j, hij, by simpa [row_eq] using hj, by rwa [row_get, row_get]⟩

private def merge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x :: xs, y :: ys =>
    if x ≤ y then x :: merge k xs (y :: ys) else y :: merge k (x :: xs) ys

private theorem merge_perm (k : ℕ) (xs ys : List ℕ) :
    (merge k xs ys).Perm (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => simp [merge]
  | succ k ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        simp only [merge]
        split
        · exact (ih xs (y :: ys)).cons x
        · exact ((ih (x :: xs) ys).cons y).trans (List.perm_middle.symm)

private def sort : ℕ → List ℕ → List ℕ
  | _, [] => []
  | _, [x] => [x]
  | 0, xs => xs
  | k+1, x :: y :: rest =>
    let xs := x :: y :: rest
    let m := xs.length / 2
    merge xs.length (sort k (xs.take m)) (sort k (xs.drop m))

private theorem sort_perm (k : ℕ) (xs : List ℕ) : (sort k xs).Perm xs := by
  induction k generalizing xs with
  | zero =>
    rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> simp [sort]
  | succ k ih =>
    rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [sort]
    · simp [sort]
    · rw [sort]
      refine (merge_perm _ _ _).trans ?_
      simpa only [List.take_append_drop] using
        (ih ((x :: y :: rest).take ((x :: y :: rest).length / 2))).append
          (ih ((x :: y :: rest).drop ((x :: y :: rest).length / 2)))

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
    (h : increasing (sort 15 (sums (row n))) = true) :
    (OMA.S_oeis_a394957.sumset n).card = (n/2+2).choose 2 := by
  have nd : (sums (row n)).Nodup := (sort_perm 15 (sums (row n))).nodup_iff.mp <|
    (increasing_pairwise _ h).imp (fun hlt => Nat.ne_of_lt hlt)
  rw [← sumset_eq, List.toFinset_card_of_nodup nd, sums_length]
  simp [row_eq, Nat.add_assoc]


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
  exceptional n || increasing (sort 15 (sums (row n)))

private theorem of_verified {n : ℕ} (ok : verified n = true)
    (h : (OMA.S_oeis_a394957.sumset n).card < (n/2+2).choose 2) :
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2) := by
  rcases Bool.or_eq_true_iff.mp ok with h₁ | h₂
  · exact exceptional_sound h₁
  · exact (h.ne (cardinal_of_increasing n h₂)).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows0 : ∀ i : Fin 16, verified (0 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows16 : ∀ i : Fin 16, verified (16 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows32 : ∀ i : Fin 16, verified (32 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows48 : ∀ i : Fin 16, verified (48 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows64 : ∀ i : Fin 16, verified (64 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows80 : ∀ i : Fin 16, verified (80 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows96 : ∀ i : Fin 16, verified (96 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows112 : ∀ i : Fin 16, verified (112 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows128 : ∀ i : Fin 16, verified (128 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows144 : ∀ i : Fin 16, verified (144 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows160 : ∀ i : Fin 16, verified (160 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows176 : ∀ i : Fin 16, verified (176 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows192 : ∀ i : Fin 16, verified (192 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows208 : ∀ i : Fin 16, verified (208 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows224 : ∀ i : Fin 16, verified (224 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows240 : ∀ i : Fin 16, verified (240 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows256 : ∀ i : Fin 16, verified (256 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows272 : ∀ i : Fin 16, verified (272 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows288 : ∀ i : Fin 16, verified (288 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows304 : ∀ i : Fin 16, verified (304 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows320 : ∀ i : Fin 16, verified (320 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows336 : ∀ i : Fin 16, verified (336 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows352 : ∀ i : Fin 16, verified (352 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows368 : ∀ i : Fin 16, verified (368 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows384 : ∀ i : Fin 16, verified (384 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows400 : ∀ i : Fin 1, verified (400 + i.val) = true := by
  decide +kernel

end OMA.PascalSums

open OMA.PascalSums in
theorem OMA.solution : OMA.R_oeis_a394957_R1.H1 := by
  intro n hn hcard
  apply of_verified _ hcard
  by_cases h0 : n < 16
  · have h := rows0 ⟨n - 0, by omega⟩
    rwa [show 0 + (n - 0) = n by omega] at h
  by_cases h16 : n < 32
  · have h := rows16 ⟨n - 16, by omega⟩
    rwa [show 16 + (n - 16) = n by omega] at h
  by_cases h32 : n < 48
  · have h := rows32 ⟨n - 32, by omega⟩
    rwa [show 32 + (n - 32) = n by omega] at h
  by_cases h48 : n < 64
  · have h := rows48 ⟨n - 48, by omega⟩
    rwa [show 48 + (n - 48) = n by omega] at h
  by_cases h64 : n < 80
  · have h := rows64 ⟨n - 64, by omega⟩
    rwa [show 64 + (n - 64) = n by omega] at h
  by_cases h80 : n < 96
  · have h := rows80 ⟨n - 80, by omega⟩
    rwa [show 80 + (n - 80) = n by omega] at h
  by_cases h96 : n < 112
  · have h := rows96 ⟨n - 96, by omega⟩
    rwa [show 96 + (n - 96) = n by omega] at h
  by_cases h112 : n < 128
  · have h := rows112 ⟨n - 112, by omega⟩
    rwa [show 112 + (n - 112) = n by omega] at h
  by_cases h128 : n < 144
  · have h := rows128 ⟨n - 128, by omega⟩
    rwa [show 128 + (n - 128) = n by omega] at h
  by_cases h144 : n < 160
  · have h := rows144 ⟨n - 144, by omega⟩
    rwa [show 144 + (n - 144) = n by omega] at h
  by_cases h160 : n < 176
  · have h := rows160 ⟨n - 160, by omega⟩
    rwa [show 160 + (n - 160) = n by omega] at h
  by_cases h176 : n < 192
  · have h := rows176 ⟨n - 176, by omega⟩
    rwa [show 176 + (n - 176) = n by omega] at h
  by_cases h192 : n < 208
  · have h := rows192 ⟨n - 192, by omega⟩
    rwa [show 192 + (n - 192) = n by omega] at h
  by_cases h208 : n < 224
  · have h := rows208 ⟨n - 208, by omega⟩
    rwa [show 208 + (n - 208) = n by omega] at h
  by_cases h224 : n < 240
  · have h := rows224 ⟨n - 224, by omega⟩
    rwa [show 224 + (n - 224) = n by omega] at h
  by_cases h240 : n < 256
  · have h := rows240 ⟨n - 240, by omega⟩
    rwa [show 240 + (n - 240) = n by omega] at h
  by_cases h256 : n < 272
  · have h := rows256 ⟨n - 256, by omega⟩
    rwa [show 256 + (n - 256) = n by omega] at h
  by_cases h272 : n < 288
  · have h := rows272 ⟨n - 272, by omega⟩
    rwa [show 272 + (n - 272) = n by omega] at h
  by_cases h288 : n < 304
  · have h := rows288 ⟨n - 288, by omega⟩
    rwa [show 288 + (n - 288) = n by omega] at h
  by_cases h304 : n < 320
  · have h := rows304 ⟨n - 304, by omega⟩
    rwa [show 304 + (n - 304) = n by omega] at h
  by_cases h320 : n < 336
  · have h := rows320 ⟨n - 320, by omega⟩
    rwa [show 320 + (n - 320) = n by omega] at h
  by_cases h336 : n < 352
  · have h := rows336 ⟨n - 336, by omega⟩
    rwa [show 336 + (n - 336) = n by omega] at h
  by_cases h352 : n < 368
  · have h := rows352 ⟨n - 352, by omega⟩
    rwa [show 352 + (n - 352) = n by omega] at h
  by_cases h368 : n < 384
  · have h := rows368 ⟨n - 368, by omega⟩
    rwa [show 368 + (n - 368) = n by omega] at h
  by_cases h384 : n < 400
  · have h := rows384 ⟨n - 384, by omega⟩
    rwa [show 384 + (n - 384) = n by omega] at h
  have he : n = 400 := by omega
  subst n
  exact rows400 0
