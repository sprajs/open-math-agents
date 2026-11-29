import OMAReductions.R_OeisA232194_conjecture_6_R1

/-!
For each n from 6 through 1000, the table supplies q. The kernel checks that
q is positive, p = n - q is prime, and n * q² + 1 is prime.
-/

private def verify (first : ℕ) (values : List ℕ) : Bool :=
  (values.zipIdx first).all fun (q, n) =>
    decide (0 < q ∧ q ≤ n ∧ (n - q).Prime ∧ (n * q ^ 2 + 1).Prime)

private theorem verify_append {first : ℕ} {left right : List ℕ}
    (hLeft : verify first left = true) (hRight : verify (first + left.length) right = true) :
    verify first (left ++ right) = true := by
  simpa only [verify, List.zipIdx_append, List.all_append, Bool.and_eq_true] using And.intro hLeft hRight

private theorem verify_sound {first n : ℕ} {values : List ℕ} (h : verify first values = true)
    (lo : first ≤ n) (hi : n < first + values.length) :
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (n * q ^ 2 + 1).Prime := by
  have index : n - first < values.length := by omega
  let q := values[n - first]
  have mem : (q, n) ∈ values.zipIdx first :=
    List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, by simp [q, index]⟩
  obtain ⟨hpos, hle, hp, hprime⟩ := of_decide_eq_true (List.all_eq_true.mp h _ mem)
  exact ⟨n - q, q, hpos, Nat.sub_add_cancel hle, hp, hprime⟩
