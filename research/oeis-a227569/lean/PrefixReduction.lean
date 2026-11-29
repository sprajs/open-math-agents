import OMAStatements.S_oeis_a227569
import Mathlib

namespace A227569

open Filter Topology
open OMA.S_oeis_a227569

/-- A pair stores the product of the selected digits and the numerator of their sum
over that product. Index n represents the positive integer n+1. -/
def advance (n : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (s.1 * (n+1), s.2 * (n+1) + 1)

def acc (f : ℕ → Bool) (b : Bool) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => if f n = b then advance n (acc f b n) else acc f b n

/-- Normalized tail required if this color is to have full sum x. -/
def remn (f : ℕ → Bool) (b : Bool) (x : ℝ) (n : ℕ) : ℝ :=
  (acc f b n).1 * x - (acc f b n).2

def fits (f : ℕ → Bool) (b : Bool) (x : ℝ) (n : ℕ) : Prop :=
  0 ≤ remn f b x n ∧ n * remn f b x n ≤ 1

abbrev Space := (ℕ → Bool) × Set.Icc (0 : ℝ) 2

def part (z : Space) (b : Bool) : ℝ := if b then z.2.val else 2 - z.2.val

def feasible (N : ℕ) : Set Space :=
  {z | ∀ n ≤ N, ∀ b, fits z.1 b (part z b) n}

private lemma acc_cont (n : ℕ) (b : Bool) : Continuous (fun f => acc f b n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    let g : Bool × (ℕ × ℕ) → ℕ × ℕ := fun p => if p.1 = b then advance n p.2 else p.2
    exact (continuous_of_discreteTopology (f := g)).comp ((continuous_apply n).prodMk ih)

private lemma closed_feasible (N : ℕ) : IsClosed (feasible N) := by
  change IsClosed {z : Space | ∀ n, ∀ _ : n ≤ N, ∀ b, fits z.1 b (part z b) n}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro b
  have hc := (acc_cont n b).comp (continuous_fst (X := ℕ → Bool) (Y := Set.Icc (0 : ℝ) 2))
  have hp : Continuous (fun z : Space => part z b) := by cases b <;> unfold part <;> simp <;> fun_prop
  have hr : Continuous (fun z : Space => remn z.1 b (part z b) n) :=
    ((continuous_of_discreteTopology (f := fun k : ℕ => (k : ℝ))).comp hc.fst).mul hp |>.sub
      ((continuous_of_discreteTopology (f := fun k : ℕ => (k : ℝ))).comp hc.snd)
  exact (isClosed_le continuous_const hr).inter (isClosed_le (continuous_const.mul hr) continuous_const)

/-- Compactness keeps the same coloring and the same proposed sum at every cutoff. -/
lemma infinite_path (h : ∀ N, (feasible N).Nonempty) :
    ∃ z : Space, ∀ n b, fits z.1 b (part z b) n := by
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    feasible (fun _ _ hz n hn => hz n (by omega)) h (closed_feasible 0).isCompact closed_feasible
  exact ⟨z, fun n => (Set.mem_iInter.mp hz n) n le_rfl⟩

private lemma acc_pos (f : ℕ → Bool) (b : Bool) (n : ℕ) : 0 < (acc f b n).1 := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => simp only [acc]; split <;> simp_all [advance]

private lemma rem_step (f : ℕ → Bool) (b : Bool) (x : ℝ) (n : ℕ) (h : f n = b) :
    remn f b x (n+1) = (n+1) * remn f b x n - 1 := by
  simp [remn,acc,h,advance]
  ring

private lemma grid_zero (f : ℕ → Bool) (b : Bool) (x : ℝ) (n q : ℕ) (u : ℤ)
    (hq : 0 < q) (hn : q < n) (hu : q*x = u) (h : fits f b x n) : remn f b x n = 0 := by
  let v : ℤ := ((acc f b n).1 : ℤ)*u - ((acc f b n).2 : ℤ)*q
  have hv : (v : ℝ) = q * remn f b x n := by
    dsimp [v,remn]
    push_cast
    rw [← hu]
    ring
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hn' : (q:ℝ) < n := by exact_mod_cast hn
  have hvnn : (0 : ℝ) ≤ v := hv ▸ mul_nonneg hq'.le h.1
  have hvlt : (v : ℝ) < 1 := by
    rw [hv]
    by_cases hr : remn f b x n = 0
    · simp [hr]
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hn' (lt_of_le_of_ne h.1 (Ne.symm hr))) h.2
  have hv0 : v = 0 := by
    have : 0 ≤ v := by exact_mod_cast hvnn
    have : v < 1 := by exact_mod_cast hvlt
    omega
  rw [hv0, Int.cast_zero] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_left hq'.ne'

/-- A finite color would have zero eventual tail and hence rational total. Both
totals would then have a common denominator. Past that denominator both tails
must be zero, which contradicts assigning the next digit to either color. -/
private lemma colors_infinite (z : Space) (h : ∀ n b, fits z.1 b (part z b) n) (b : Bool) :
    (Set.ofPred (fun n => z.1 n = b)).Infinite := by
  intro hf
  obtain ⟨N,hN⟩ := hf.bddAbove
  let M := N+1
  have hc (k : ℕ) : acc z.1 b (M+k) = acc z.1 b M := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hn : z.1 (M+k) ≠ b := by
        intro eq
        have := hN (show M+k ∈ Set.ofPred (fun n => z.1 n = b) from eq)
        dsimp [M] at this
        omega
      simpa [Nat.add_succ,acc,hn] using ih
  have hr (k : ℕ) : remn z.1 b (part z b) (M+k) = remn z.1 b (part z b) M := by
    simp [remn,hc]
  have hzero : remn z.1 b (part z b) M = 0 := by
    by_contra ne
    have pos := lt_of_le_of_ne (h M b).1 (Ne.symm ne)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / remn z.1 b (part z b) M)
    have hl := (div_lt_iff₀ pos).mp hk
    have hu := (h (M+k) b).2
    rw [hr] at hu
    push_cast at hu
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) pos.le]
  let q := (acc z.1 b M).1
  let u : ℤ := (acc z.1 b M).2
  have hq : 0 < q := acc_pos ..
  have hu : (q : ℝ)*part z b = (u : ℝ) := by simpa [remn,q,u,sub_eq_zero] using hzero
  have grid (c : Bool) : ∃ v : ℤ, (q : ℝ) * part z c = v := by
    by_cases hcb : c = b
    · exact ⟨u, hcb ▸ hu⟩
    · refine ⟨2*(q:ℤ)-u, ?_⟩
      have hp : part z c + part z b = 2 := by cases c <;> cases b <;> simp_all [part]
      push_cast
      linear_combination (q:ℝ) * hp - hu
  let n := q+1
  let c := z.1 n
  obtain ⟨v,hv⟩ := grid c
  have one := grid_zero z.1 c (part z c) n q v hq (by dsimp [n]; omega) hv (h n c)
  have two := grid_zero z.1 c (part z c) (n+1) q v hq (by dsimp [n]; omega) hv (h (n+1) c)
  have eq := rem_step z.1 c (part z c) n rfl
  simp [one,two] at eq

noncomputable def digits (f : ℕ → Bool) (b : Bool) (k : ℕ) : ℕ :=
  Nat.nth (fun n => f n = b) k + 1

def denom (a : ℕ → ℕ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (a i : ℝ)

noncomputable def total (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, 1 / denom a (i+1)

private lemma tally (f : ℕ → Bool) (b : Bool) (n : ℕ) :
    let k := Nat.count (fun j => f j = b) n
    ((acc f b n).1 : ℝ) = denom (digits f b) k ∧
    ((acc f b n).2 : ℝ) = (acc f b n).1 * total (digits f b) k := by
  induction n with
  | zero => simp [acc,denom,total]
  | succ n ih =>
    dsimp only at ih ⊢
    let k := Nat.count (fun j => f j = b) n
    have d := ih.1
    have s := ih.2
    by_cases h : f n = b
    · have hd : digits f b k = n+1 := congrArg (·+1) (Nat.nth_count h)
      have den : denom (digits f b) (k+1) = (acc f b n).1 * (n+1 : ℝ) := by
        rw [denom, Finset.prod_range_succ, hd]
        change denom _ _ * _ = _
        rw [← d]
        push_cast
        rfl
      have tot : total (digits f b) (k+1) = total (digits f b) k + 1 / denom (digits f b) (k+1) :=
        Finset.sum_range_succ ..
      simp only [Nat.count_succ, h, if_true,acc,advance, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      change _ = denom (digits f b) (k+1) ∧ _ = _ * total (digits f b) (k+1)
      rw [den,tot,den, s]
      constructor
      · rfl
      · have hp : (0 : ℝ) < (acc f b n).1 := by exact_mod_cast acc_pos f b n
        field_simp
        ring
    · simpa [acc,Nat.count_succ,h] using ih

private lemma realize (z : Space) (h : ∀ n b, fits z.1 b (part z b) n) (b : Bool) :
    F (digits z.1 b) = part z b := by
  let p := fun n => z.1 n = b
  let a := digits z.1 b
  let x := part z b
  have hi := colors_infinite z h b
  have hs := Nat.nth_strictMono hi
  have lower (j : ℕ) : 0 ≤ x - total a (j+1) := by
    let n := Nat.nth p j + 1
    have he : Nat.count p n = j+1 := Nat.count_nth_succ_of_infinite hi j
    obtain ⟨_,hm⟩ := tally z.1 b n
    change _ = _ * total a (Nat.count p n) at hm
    rw [he] at hm
    have hh := (h n b).1
    change 0 ≤ ((acc z.1 b n).1 : ℝ) * x - _ at hh
    rw [hm] at hh
    have hp : (0 : ℝ) < (acc z.1 b n).1 := by exact_mod_cast acc_pos ..
    nlinarith
  have upper (j : ℕ) : x - total a (j+1) ≤ 1 / (j+1 : ℝ) := by
    let n := Nat.nth p j + 1
    have he : Nat.count p n = j+1 := Nat.count_nth_succ_of_infinite hi j
    obtain ⟨_,hm⟩ := tally z.1 b n
    change _ = _ * total a (Nat.count p n) at hm
    rw [he] at hm
    have hh := (h n b).2
    change (n : ℝ) * (((acc z.1 b n).1 : ℝ) * x - _) ≤ 1 at hh
    rw [hm, ← mul_sub] at hh
    have hp : (1 : ℝ) ≤ (acc z.1 b n).1 := by exact_mod_cast acc_pos z.1 b n
    have hn : (j : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_succ (hs.id_le j)
    have hn' : (j : ℝ)+1 ≤ (n : ℝ)*(acc z.1 b n).1 :=
      hn.trans (le_mul_of_one_le_right (by positivity) hp)
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hn' (lower j)]
  have lim : Tendsto (fun j : ℕ => x - total a (j+1)) atTop (𝓝 0) :=
    squeeze_zero lower upper tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (total a) atTop (𝓝 x) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa using (tendsto_const_nhds (x := x)).sub lim
  apply HasSum.tsum_eq
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) _).2 ht

lemma disproof_of_feasible (h : ∀ N, (feasible N).Nonempty) :
    ¬ (type_of% @OMA.S_oeis_a227569.main) := by
  obtain ⟨z,hz⟩ := infinite_path h
  intro impossible
  apply impossible
  have hin := colors_infinite z hz
  have ran (b : Bool) : Set.range (digits z.1 b) = {k | ∃ n, z.1 n = b ∧ n+1 = k} := by
    ext k
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,Nat.nth_mem_of_infinite (hin b) i,rfl⟩
    · rintro ⟨n,hn,rfl⟩
      exact ⟨_, congrArg (·+1) (Nat.nth_count hn)⟩
  refine ⟨_,_,(Nat.nth_strictMono (hin true)).add_const 1,
    (Nat.nth_strictMono (hin false)).add_const 1, ?_, ?_, ?_⟩
  · change Disjoint (Set.range (digits z.1 true)) (Set.range (digits z.1 false))
    rw [ran,ran,Set.disjoint_left]
    rintro k ⟨i,hi,rfl⟩ ⟨j,hj,he⟩
    have : j = i := by omega
    simp_all
  · change Set.range (digits z.1 true) ∪ Set.range (digits z.1 false) = _
    rw [ran,ran]
    ext k
    cases k with
    | zero => simp
    | succ k => cases e : z.1 k <;> simp [e]
  · change F (digits z.1 true) + F (digits z.1 false) = 2
    rw [realize z hz, realize z hz]
    simp [part]


/-- The total still needed from both colors, multiplied by both prefix products. -/
def deficit (a b : ℕ × ℕ) : ℤ :=
  2 * (a.1 : ℤ) * b.1 - a.2 * b.1 - b.2 * a.1

def allowed (f : ℕ → Bool) (n : ℕ) : Prop :=
  let a := acc f true n
  let b := acc f false n
  0 ≤ deficit a b ∧ (n : ℤ) * deficit a b ≤ (a.1 : ℤ) + b.1

private lemma fits_prev (f : ℕ → Bool) (b : Bool) (x : ℝ) (n : ℕ)
    (h : fits f b x (n+1)) : fits f b x n := by
  obtain ⟨hl,hh⟩ := h
  push_cast at hh
  by_cases hc : f n = b
  · rw [rem_step f b x n hc] at hl hh
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    constructor
    · by_contra! e
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hn e.le]
    · by_contra! e
      change 1 < (n : ℝ) * remn f b x n at e
      have hp : 0 < remn f b x n := by
        by_contra! en
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hn en]
      nlinarith [mul_pos (a :=  (n:ℝ)+1) (by positivity)
        (sub_pos.mpr e)]
  · have he : remn f b x (n+1) = remn f b x n := by simp [remn,acc,hc]
    rw [he] at hl hh
    exact ⟨hl,by linarith⟩

private lemma feasible_of_allowed (f : ℕ → Bool) (N : ℕ) (ha : allowed f N) :
    (feasible N).Nonempty := by
  let a := acc f true N
  let b := acc f false N
  let P := (a.1 : ℝ)
  let Q := (b.1 : ℝ)
  let U := (a.2 : ℝ)
  let V := (b.2 : ℝ)
  let R := 2*P*Q-U*Q-V*P
  have hp : 0 < P := by dsimp [P,a]; exact_mod_cast acc_pos f true N
  have hq : 0 < Q := by dsimp [Q,b]; exact_mod_cast acc_pos f false N
  have hden : 0 < P+Q := by positivity
  have hr : 0 ≤ R := by
    have e := ha.1
    have ee := (Int.cast_le (R := ℝ)).mpr e
    simpa [deficit,R,P,Q,U,V,a,b] using ee
  have hn : (N : ℝ) * R ≤ P+Q := by
    have e := ha.2
    have ee := (Int.cast_le (R := ℝ)).mpr e
    simpa [deficit,R,P,Q,U,V,a,b] using ee
  let x := (2*Q+U-V)/(P+Q)
  have el : P*x - U = R/(P+Q) := by dsimp only [x,R]; field_simp; ring
  have er : Q*(2-x) - V = R/(P+Q) := by dsimp only [x,R]; field_simp; ring
  have pos := div_nonneg hr hden.le
  have hx : 0 ≤ x := by
    have : 0 ≤ U := Nat.cast_nonneg _
    nlinarith [el]
  have hy : x ≤ 2 := by
    have : 0 ≤ V := Nat.cast_nonneg _
    nlinarith [er]
  let z : Space := (f,⟨x,hx,hy⟩)
  refine ⟨z, fun n hle c => ?_⟩
  have e : remn f c (part z c) N = R/(P+Q) := by cases c <;> first | exact er | exact el
  have finalFit : fits f c (part z c) N := by
    unfold fits
    rw [e]
    exact ⟨pos, by rwa [← mul_div_assoc,div_le_one hden]⟩
  exact Nat.decreasingInduction (motive := fun i _ => fits f c (part z c) i)
    (fun i _ ih => fits_prev f c (part z c) i ih) finalFit hle

lemma disproof_of_prefixes (h : ∀ N, ∃ f, allowed f N) :
    ¬ (type_of% @OMA.S_oeis_a227569.main) := by
  apply disproof_of_feasible
  intro N
  obtain ⟨f,hf⟩ := h N
  exact feasible_of_allowed f N hf


private lemma fit_digits (f : ℕ → Bool) (b : Bool)
    (hi : (Set.ofPred (fun n => f n = b)).Infinite) (n : ℕ) :
    fits f b (F (digits f b)) n := by
  let a := digits f b
  let p := fun i => f i = b
  let k := Nat.count p n
  have dp (j : ℕ) : 0 < denom a j :=
    Finset.prod_pos (fun i _ => by dsimp [a,digits]; positivity)
  have terms (j : ℕ) : 0 ≤ 1/denom a (j+1) := (one_div_pos.mpr (dp _)).le
  rcases n.eq_zero_or_pos with rfl | hn
  · change 0 ≤ (acc f b 0).1 * F a - (acc f b 0).2 ∧ _
    simpa [acc,remn,F,denom] using tsum_nonneg terms
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have lb (m : ℕ) : (n : ℝ) + 1 ≤ a (k+m) := by
    have e := (Nat.count_le_iff_le_nth hi).mp (show Nat.count p n ≤ k+m by omega)
    exact_mod_cast Nat.succ_le_succ e
  let upper := fun j => total a j + 1/((n:ℝ)*denom a j)
  have bound (j : ℕ) : upper (k+j) ≤ upper k := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      apply le_trans _ ih
      let t := k+j
      have hd : denom a (t+1) = denom a t * (a t : ℝ) := Finset.prod_range_succ ..
      have ht : total a (t+1) = total a t + 1 / denom a (t+1) := Finset.sum_range_succ ..
      change total a (t+1) + 1/((n:ℝ)*denom a (t+1)) ≤ total a t + 1/((n:ℝ)*denom a t)
      rw [ht,hd,add_assoc,add_le_add_iff_left]
      have hr := lb j
      change (n:ℝ)+1 ≤ (a t:ℝ) at hr
      have hap : (0 : ℝ) < a t := by linarith
      have hdp := dp t
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) hdp.le]
  have mono : Monotone (total a) := monotone_nat_of_le_succ (fun j => by
    unfold total
    rw [Finset.sum_range_succ]
    linarith [terms j])
  have partialBound (j : ℕ) : total a j ≤ upper k := by
    apply (mono (show j ≤ k+j by omega)).trans
    apply le_trans _ (bound j)
    dsimp only [upper]
    apply le_add_of_nonneg_right
    have := dp (k+j)
    positivity
  have sm := summable_of_sum_range_le terms partialBound
  have lim : Tendsto (total a) atTop (𝓝 (F a)) := sm.tendsto_sum_tsum_nat
  have low : total a k ≤ F a := sm.sum_le_tsum _ (fun i _ => terms i)
  have high : F a ≤ upper k := le_of_tendsto' lim partialBound
  obtain ⟨hd,ht⟩ := tally f b n
  change _ = denom a k at hd
  change _ = _ * total a k at ht
  have hpos := dp k
  unfold fits remn
  change 0 ≤ _ * F a - _ ∧ _ * (_ * F a - _) ≤ 1
  rw [ht,hd,← mul_sub]
  refine ⟨mul_nonneg hpos.le (sub_nonneg.mpr low),?_⟩
  have hb : F a - total a k ≤ 1/((n:ℝ)*denom a k) := by dsimp only [upper] at high; linarith
  nlinarith [(le_div_iff₀ (mul_pos hn' hpos)).mp hb]

private lemma fits_allowed (f : ℕ → Bool) (x y : ℝ) (hs : x+y=2) (n : ℕ)
    (hx : fits f true x n) (hy : fits f false y n) : allowed f n := by
  let a := acc f true n
  let b := acc f false n
  have eq : (deficit a b : ℝ) =
      b.1 * remn f true x n + a.1 * remn f false y n := by
    simp only [deficit, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,remn,a,b]
    linear_combination -((acc f true n).1 : ℝ)*(acc f false n).1*hs
  have ea : (0 : ℝ) ≤ a.1 := by positivity
  have eb : (0 : ℝ) ≤ b.1 := by positivity
  constructor
  · have hz := add_nonneg (mul_nonneg eb hx.1) (mul_nonneg ea hy.1)
    rw [← eq] at hz
    exact_mod_cast hz
  · apply (Int.cast_le (R := ℝ)).mp
    change (((n:ℤ)*deficit a b:ℤ) : ℝ) ≤ (((a.1:ℤ)+b.1:ℤ) : ℝ)
    push_cast
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 eb,mul_le_mul_of_nonneg_left hy.2 ea]

private lemma digits_from_range (f : ℕ → Bool) (c : Bool) (a : ℕ → ℕ) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (hr : ∀ n, f n = c ↔ n+1 ∈ Set.range a) :
    (Set.ofPred (fun n => f n = c)).Infinite ∧ digits f c = a := by
  have hpre : Set.ofPred (fun n => f n = c) = Nat.succ ⁻¹' Set.range a := by
    ext n
    exact hr n
  have hi : (Set.ofPred (fun n => f n = c)).Infinite := by
    rw [hpre]
    apply (Set.infinite_range_of_injective ha.injective).preimage
    rintro _ ⟨j,rfl⟩
    exact ⟨a j - 1,by have := hp j; omega⟩
  refine ⟨hi, ((Nat.nth_strictMono hi).add_const 1 |>.range_inj ha).mp ?_⟩
  ext k
  constructor
  · rintro ⟨i,rfl⟩
    exact (hr _).mp (Nat.nth_mem_of_infinite hi i)
  · rintro ⟨i,rfl⟩
    obtain ⟨j,he⟩ : ∃ j, j+1 = a i := ⟨a i - 1,by have := hp i; omega⟩
    have hj := (hr j).mpr (he ▸ Set.mem_range_self i)
    exact ⟨_,(congrArg (·+1) (Nat.nth_count hj)).trans he⟩

lemma disproof_iff_prefixes :
    (¬ (type_of% @OMA.S_oeis_a227569.main)) ↔ ∀ n, ∃ f, allowed f n := by
  classical
  refine ⟨?_,disproof_of_prefixes⟩
  intro h n
  obtain ⟨a,b,ha,hb,hd,hu,he⟩ := Classical.byContradiction h
  let f := fun i : ℕ => decide (i+1 ∈ Set.range a)
  have allpos (k : ℕ) : k ∈ Set.range a ∨ k ∈ Set.range b ↔ 0 < k := by
    change k ∈ Set.range a ∪ Set.range b ↔ _
    rw [hu]
    rfl
  have la := digits_from_range f true a ha (fun i => (allpos _).mp (.inl (Set.mem_range_self i)))
    (fun i => by simp [f])
  have lb := digits_from_range f false b hb (fun i => (allpos _).mp (.inr (Set.mem_range_self i)))
    (fun i => by
      simp only [f,decide_eq_false_iff_not]
      constructor
      · exact ((allpos _).mpr (Nat.succ_pos i)).resolve_left
      · exact fun hB hA => Set.disjoint_left.mp hd hA hB)
  refine ⟨f,fits_allowed f (F a) (F b) he n ?_ ?_⟩
  · simpa [la.2] using fit_digits f true la.1 n
  · simpa [lb.2] using fit_digits f false lb.1 n


private lemma acc_eq_of_agree {f g : ℕ → Bool} (b : Bool) (n : ℕ)
    (h : ∀ i < n, f i = g i) : acc f b n = acc g b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [acc, h n (Nat.lt_succ_self n), ih (fun i hi => h i (by omega))]

def extendWord {n : ℕ} (w : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then w ⟨i,h⟩ else false

def survivor (n : ℕ) : Prop := ∃ w : Fin n → Bool, allowed (extendWord w) n

instance (n : ℕ) : Decidable (survivor n) := by
  unfold survivor allowed
  infer_instance

/-- A finite partition test characterizes the exact infinite conjecture. -/
lemma disproof_iff_survival :
    (¬ (type_of% @OMA.S_oeis_a227569.main)) ↔ ∀ n, survivor n := by
  rw [disproof_iff_prefixes]
  constructor
  · intro h n
    obtain ⟨f,hf⟩ := h n
    let w : Fin n → Bool := fun i => f i.val
    refine ⟨w,?_⟩
    have eq (b : Bool) : acc (extendWord w) b n = acc f b n :=
      acc_eq_of_agree b n (fun i hi => by simp [extendWord,w,hi])
    simpa only [allowed,eq] using hf
  · intro h n
    obtain ⟨w,hw⟩ := h n
    exact ⟨_,hw⟩


def appendDigit (s : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  (s.1 * d, s.2 * d + 1)

def legal (start stop : ℕ) : List ℕ → Bool
  | [] => decide (start ≤ stop)
  | k::rest => decide (start < k) && legal k stop rest

private lemma skip_block {f : ℕ → Bool} {start stop : ℕ} (hle : start ≤ stop)
    (h : ∀ i, start ≤ i → i < stop → f i ≠ true) :
    acc f true stop = acc f true start := by
  induction stop, hle using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [acc, if_neg (h j hj (by omega))]
    exact ih (fun i hi hi' => h i hi (by omega))

private lemma extend_sparse (base m N : ℕ) (l : List ℕ) (f : ℕ → Bool)
    (hbm : base ≤ m) (hl : legal m N l = true) :
    ∃ g : ℕ → Bool, acc g false base = acc f false base ∧
      acc g true N = l.foldl appendDigit (acc f true m) ∧ base ≤ N := by
  induction l generalizing m f with
  | nil =>
    have hm : m ≤ N := by simpa [legal] using hl
    let g := fun i : ℕ => if i < m then f i else false
    have agree (b : Bool) (j : ℕ) (hj : j ≤ m) : acc g b j = acc f b j :=
      acc_eq_of_agree b j (fun i hi => by simp [g,show i < m by omega])
    exact ⟨g,agree false base hbm, (skip_block hm (fun i hi _ => by simp [g,not_lt.mpr hi])).trans
      (agree true m le_rfl),hbm.trans hm⟩
  | cons k rest ih =>
    have ⟨hm,hr⟩ : m < k ∧ legal k N rest = true := by simpa [legal] using hl
    let g := fun i : ℕ => if i < m then f i else decide (i+1=k)
    have agree (b : Bool) (j : ℕ) (hj : j ≤ m) : acc g b j = acc f b j :=
      acc_eq_of_agree b j (fun i hi => by simp [g,show i < m by omega])
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hk : m ≤ d := by omega
    have before : acc g true d = acc f true m :=
      (skip_block hk (fun i hi hi' => by simp [g,not_lt.mpr hi,hi'.ne])).trans
        (agree true m le_rfl)
    have after : acc g true (d+1) = appendDigit (acc f true m) (d+1) := by
      have hg : g d = true := by simp [g,not_lt.mpr hk]
      rw [acc,if_pos hg,before]
      rfl
    obtain ⟨w,hw,hs,hN⟩ := ih (d+1) g (by omega) hr
    exact ⟨w,hw.trans (agree false base hbm),by simpa only [List.foldl_cons,after] using hs,hN⟩

private noncomputable def value (s : ℕ × ℕ) : ℝ := (s.2 : ℝ) / s.1

private lemma dense_budget (f : ℕ → Bool) (b : Bool) {D N : ℕ} (hD : 0 < D) (hle : D ≤ N) :
    value (acc f b D) ≤ value (acc f b N) ∧
    value (acc f b N) + 1 / (acc f b N).1 ≤ value (acc f b D) + 1 / (acc f b D).1 := by
  induction N, hle using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ n hn ih =>
    by_cases hb : f n = b
    · rw [acc, if_pos hb]
      have hp : (0:ℝ) < (acc f b n).1 := by exact_mod_cast acc_pos f b n
      have hd : (1 : ℝ) ≤ n := by exact_mod_cast hD.trans_le hn
      refine ⟨ih.1.trans ?_,le_trans ?_ ih.2⟩ <;> dsimp only [value,advance] <;> push_cast <;>
        field_simp <;> nlinarith [mul_nonneg (sub_nonneg.mpr hd) hp.le]
    · simpa [acc,hb] using ih

/-- Certify a distant cutoff using only the sparse digits after D. Their complement
can add at most the reciprocal of its product at D. The two integer inequalities
allow the entire interval of uncertainty from that dense tail. -/
private lemma check_sparse {D N : ℕ} (hD : 0 < D) (f : ℕ → Bool) (l : List ℕ)
    (hl : legal D N l = true)
    (check : let a := l.foldl appendDigit (acc f true D)
             let b := acc f false D
             (a.1 : ℤ) ≤ deficit a b ∧ (N : ℤ) * deficit a b ≤ b.1) :
    ∃ g, allowed g N := by
  obtain ⟨g,hB,hA,hDN⟩ := extend_sparse D D N l f le_rfl hl
  let A := acc g true N
  let B := acc g false D
  let Q := (B.1:ℝ)
  let P := (A.1:ℝ)
  let v := value B
  let y := value (acc g false N)
  let x := 2-y
  have hq : 0 < Q := by dsimp [Q,B]; exact_mod_cast acc_pos g false D
  have hp : 0 < P := by dsimp [P,A]; exact_mod_cast acc_pos g true N
  have hy : v ≤ y ∧ y ≤ v+1/Q := by
    obtain ⟨hl,hu⟩ := dense_budget g false hD hDN
    have hpos : (0:ℝ) < (acc g false N).1 := by exact_mod_cast acc_pos g false N
    exact ⟨hl, (le_add_of_nonneg_right (one_div_pos.mpr hpos).le).trans hu⟩
  have raw : (A.1:ℤ) ≤ deficit A B ∧ (N:ℤ)*deficit A B ≤ B.1 := by
    simpa only [A,B,hA,hB] using check
  have iden : (deficit A B : ℝ) = Q * (P*(2-v)-A.2) := by
    dsimp [Q,P,v,value,deficit]
    push_cast
    have pos : (0:ℝ)< B.1 := hq
    field_simp
    ring
  have hlo : P ≤ Q*(P*(2-v)-A.2) := by
    rw [← iden]
    simpa [P] using ((Int.cast_le (R := ℝ)).mpr raw.1)
  have hhi : (N:ℝ)*(Q*(P*(2-v)-A.2)) ≤ Q := by
    rw [← iden]
    simpa [Q] using ((Int.cast_le (R := ℝ)).mpr raw.2)
  refine ⟨g,fits_allowed g x y (by dsimp only [x]; ring) N ?_ ?_⟩
  · change 0 ≤ P*(2-y)-A.2 ∧ (N:ℝ)*(P*(2-y)-A.2) ≤ 1
    have ey : (y-v)*Q ≤ 1 := (le_div_iff₀ hq).mp (by linarith [hy.2])
    constructor
    · apply nonneg_of_mul_nonneg_right (a := Q) _ hq
      nlinarith [mul_le_mul_of_nonneg_left ey hp.le]
    · apply (le_of_mul_le_mul_right (a := Q) _ hq)
      have ed := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (mul_nonneg hp.le hq.le))
        (sub_nonneg.mpr hy.1)
      nlinarith
  · have hval : remn g false y N = 0 := by
      dsimp [remn,y,value]
      have hpos : (0:ℝ)<(acc g false N).1 := by exact_mod_cast acc_pos g false N
      field_simp
      ring
    simp [fits,hval]

private def startColor (i : ℕ) : Bool :=
  [3,29,36,42,183,773].contains (i+1)

/-- Generate candidate sparse digits. The proof checks their order and verifies
their final deficit independently of how they were generated. -/
private def nextDigits (q N : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, r =>
    let d := q/r+1
    if d > N then [] else d :: nextDigits q N fuel (d*r-q)

private def certificate (D N fuel : ℕ) : List ℕ :=
  let a := acc startColor true D
  let b := acc startColor false D
  nextDigits b.1 N fuel (deficit a b).toNat

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private lemma reached : ∃ f, allowed f (10^180) := by
  apply check_sparse (D := 12000) (by decide) startColor (certificate 12000 (10^180) 500)
  · decide +kernel
  · decide +kernel

lemma allowed_up_to {N : ℕ} (h : ∃ f, allowed f N) {n : ℕ} (hn : n ≤ N) :
    ∃ g, allowed g n := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨z,hz⟩ := feasible_of_allowed f N hf
  exact ⟨z.1,fits_allowed z.1 _ _ (by simp [part] : part z true + part z false = 2) n
    (hz n hn true) (hz n hn false)⟩

lemma reaches_bound {n : ℕ} (hn : n ≤ 10^180) : ∃ f, allowed f n :=
  allowed_up_to reached hn

end A227569
