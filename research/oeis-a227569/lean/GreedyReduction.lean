import PrefixReduction

namespace A227569.Greedy

abbrev Pair := ℕ × ℕ
def pick (D : ℕ) (seed : ℕ → Bool) (n : ℕ) (a b : Pair) : Bool :=
  if n < D then seed n
  else decide ((a.1 : ℤ) + b.1 ≤ (n+1 : ℕ) * deficit a b)

def orbit (D : ℕ) (seed : ℕ → Bool) : ℕ → Pair × Pair
  | 0 => ((1,0),(1,0))
  | n+1 =>
    let (a,b) := orbit D seed n
    if pick D seed n a b then (advance n a,b) else (a,advance n b)

def color (D : ℕ) (seed : ℕ → Bool) (n : ℕ) : Bool :=
  let (a,b) := orbit D seed n
  pick D seed n a b

private lemma tracks (D : ℕ) (seed : ℕ → Bool) (n : ℕ) :
    (acc (color D seed) true n, acc (color D seed) false n) = orbit D seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [orbit, ← ih]
    cases hc : color D seed n <;>
      simp_all [acc, color] <;> grind

def P (f : ℕ → Bool) (n : ℕ) : ℤ := (acc f true n).1
def Q (f : ℕ → Bool) (n : ℕ) : ℤ := (acc f false n).1
def R (f : ℕ → Bool) (n : ℕ) : ℤ := deficit (acc f true n) (acc f false n)

private lemma policy (D : ℕ) (seed : ℕ → Bool) {n : ℕ} (hn : D ≤ n) :
    let f := color D seed
    f n = true ↔ P f n + Q f n ≤ ((n:ℤ)+1) * R f n := by
  dsimp only
  conv_lhs => rw [color, ← tracks D seed n]
  simp [pick, Nat.not_lt.mpr hn,P,Q,R]

private lemma step (f : ℕ → Bool) (n : ℕ) :
    if f n then P f (n+1) = (n+1 : ℤ) * P f n ∧ Q f (n+1) = Q f n ∧
        R f (n+1) = (n+1 : ℤ)*R f n-Q f n
    else P f (n+1) = P f n ∧ Q f (n+1) = (n+1 : ℤ)*Q f n ∧
        R f (n+1) = (n+1 : ℤ)*R f n-P f n := by
  cases h : f n <;> simp [P,Q,R,deficit,acc,h,advance] <;> constructor <;> ring

private lemma pos (f : ℕ → Bool) (n : ℕ) : 0 < P f n ∧ 0 < Q f n := by
  induction n with
  | zero => simp [P,Q,acc]
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih
    have hs := step f n
    cases h : f n <;> simp [h] at hs <;> obtain ⟨ha,hb,_⟩ := hs <;> rw [ha,hb] <;>
      constructor <;> positivity

private lemma reserve {D : ℕ} {seed : ℕ → Bool} {f : ℕ → Bool}
    (hf : f = color D seed) (_hD : 0 < D)
    (init : P f D ≤ (D:ℤ)*R f D) {n : ℕ} (hn : D ≤ n) :
    P f n ≤ (n:ℤ)*R f n := by
  induction n, hn using Nat.le_induction with
  | base => exact init
  | succ n hn ih =>
    have hp := hf ▸ policy D seed hn
    have hs := step f n
    have ⟨pp,_⟩ := pos f n
    have rr : 0 ≤ R f n := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) h.le
      omega
    cases hc : f n
    · simp [hc] at hs
      rw [hs.1,hs.2.2]
      push_cast
      have hh : R f n ≤ ((n:ℤ)+1)*R f n-P f n := by linarith
      have hmul := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℤ)+1)
      linarith
    · have ht := hp.mp hc
      simp [hc] at hs
      rw [hs.1,hs.2.2]
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma low_allowed {D : ℕ} {seed : ℕ → Bool} {f : ℕ → Bool}
    (hf : f = color D seed) (hD : 0 < D)
    (init : P f D ≤ (D:ℤ)*R f D) {n : ℕ} (hn : D ≤ n)
    (hc : f n = false) : allowed f (n+1) := by
  have hp := hf ▸ policy D seed hn
  have hh : ((n:ℤ)+1)*R f n < P f n + Q f n := by
    by_contra! h
    simp [hc] at hp
    omega
  have hs := step f n
  simp [hc] at hs
  have hinv := reserve hf hD init (n:=n+1) (by omega)
  have ⟨pp,_⟩ := pos f (n+1)
  change 0 ≤ R f (n+1) ∧ ((n+1:ℕ):ℤ)*R f (n+1) ≤ P f (n+1)+Q f (n+1)
  constructor
  · by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (n+1)) h.le
    omega
  · rw [hs.1,hs.2.1,hs.2.2]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left (by linarith : ((n:ℤ)+1)*R f n-P f n ≤ Q f n)
      (show (0:ℤ) ≤ n+1 by positivity)
    have := (pos f n).1
    linarith

lemma disproof_of_dense {D : ℕ} {seed : ℕ → Bool} (hD : 0 < D)
    (init : P (color D seed) D ≤ (D:ℤ)*R (color D seed) D)
    (hd : ∀ k, ∃ n ≥ k, color D seed n = false) :
    ¬ (type_of% @OMA.S_oeis_a227569.main) := by
  apply disproof_of_prefixes
  intro N
  obtain ⟨n,hn,hc⟩ := hd (max D N)
  apply allowed_up_to (N:=n+1) _ (by omega)
  exact ⟨_,low_allowed rfl hD init (by omega) hc⟩

lemma dense_iff_product {D : ℕ} {seed : ℕ → Bool} (hD : 0 < D)
    (init : P (color D seed) D ≤ (D:ℤ)*R (color D seed) D) :
    let f := color D seed
    (∀ k, ∃ n ≥ k, f n = false) ↔ ∀ n ≥ D, P f n < (n:ℤ)*Q f n := by
  let f := color D seed
  change (∀ k, ∃ n ≥ k, f n = false) ↔ ∀ n ≥ D, P f n < (n:ℤ)*Q f n
  have pol (n : ℕ) (hn : D ≤ n) := policy D seed hn
  have per (n : ℕ) (hn : D ≤ n) (hl : (n:ℤ)*Q f n ≤ P f n) :
      f n = true ∧ ((n+1:ℕ):ℤ)*Q f (n+1) ≤ P f (n+1) := by
    have hi := reserve (f:=f) rfl hD init hn
    have nz : (0:ℤ)<n := by omega
    have qr : Q f n ≤ R f n := by
      by_contra! h
      have := mul_lt_mul_of_pos_left h nz
      omega
    have hc : f n = true := (pol n hn).mpr (by linarith)
    have hs := step f n
    simp [hc] at hs
    refine ⟨hc,?_⟩
    rw [hs.1,hs.2.1]
    push_cast
    have qp := (pos f n).2
    have qq : Q f n ≤ (n:ℤ)*Q f n := by
      have := mul_nonneg (by omega : (0:ℤ) ≤ (n:ℤ)-1) qp.le
      linarith
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  constructor
  · intro hd n hn
    by_contra! h
    have locked (m : ℕ) (hm : n ≤ m) : (m:ℤ)*Q f m ≤ P f m := by
      induction m, hm using Nat.le_induction with
      | base => exact h
      | succ m hm ih => exact (per m (by omega) ih).2
    obtain ⟨m,hm,hc⟩ := hd n
    have := (per m (by omega) (locked m hm)).1
    simp_all
  · intro h
    by_contra! hu
    obtain ⟨k,hk⟩ := hu
    have arr (n : ℕ) (hn : k ≤ n) : f n = true := by
      have := hk n hn
      cases hh : f n <;> simp_all
    have frozen (n : ℕ) (hn : k ≤ n) : Q f n = Q f k := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        have hs := step f n
        simp [arr n hn] at hs
        exact hs.2.1.trans ih
    let m := max (max D k) (Q f k).toNat
    have km : k ≤ m := by dsimp [m]; omega
    have dm : D ≤ m := by dsimp [m]; omega
    have big : Q f k ≤ (m:ℤ)+1 := by dsimp [m]; omega
    have h1 := step f m
    have h2 := step f (m+1)
    simp [arr m km] at h1
    simp [arr (m+1) (by omega)] at h2
    have hh := h (m+1+1) (by omega)
    rw [h2.1,h1.1,frozen _ (by omega)] at hh
    push_cast at hh
    have ap := (pos f m).1
    have a1 : (m:ℤ)+1 ≤ ((m:ℤ)+1)*P f m := by
      have := mul_nonneg (by positivity : (0:ℤ) ≤ (m:ℤ)+1) (by omega : 0 ≤ P f m-1)
      linarith
    have b1 := mul_le_mul_of_nonneg_left (big.trans a1)
      (show (0:ℤ) ≤ (m:ℤ)+1+1 by positivity)
    linarith

lemma disproof_of_product {D : ℕ} {seed : ℕ → Bool} (hD : 0 < D)
    (init : P (color D seed) D ≤ (D:ℤ)*R (color D seed) D)
    (h : ∀ n ≥ D, P (color D seed) n < (n:ℤ)*Q (color D seed) n) :
    ¬ (type_of% @OMA.S_oeis_a227569.main) :=
  disproof_of_dense hD init ((dense_iff_product hD init).mpr h)

/-- The branch starting with 3 as its only sparse digit in 1..8. -/
def seed3 (n : ℕ) : Bool := n == 2

abbrev path3 := color 8 seed3

lemma disproof_of_seed3 (h : ∀ n ≥ 8, P path3 n < (n:ℤ)*Q path3 n) :
    ¬ (type_of% @OMA.S_oeis_a227569.main) := by
  apply disproof_of_product (D:=8) (seed:=seed3) (by decide) _ h
  decide +kernel

end A227569.Greedy
