import OMAReductions.R_Green14_W_3_15_R2

/- A branch certificate for the two palindromic obstructions in the reduction.
Each node gives a 15-term progression. Unless it is entirely blue, one of
its reflected half-board positions must be red. Two red positions forbid
a third whenever the three positions form an arithmetic progression. -/
namespace OMA.Pal15

private def Wins (n : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < n ∧
    ∀ t ≤ (if b then 2 else 14), c (a+t*d) = b

private def foldPos (n x : Nat) := min x (n-1-x)

private theorem reflectAt {n : Nat} {c : Nat → Bool} (hs : ∀ x < n, c (n-1-x) = c x) {x} (hx : x < n) :
    c (foldPos n x) = c x := by
  unfold foldPos
  rcases le_total x (n-1-x) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hs _ hx]

private def Blue (c : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → c i = false

private theorem blueZero (c : Nat → Bool) : Blue c 0 := by simp [Blue]
private theorem blueOr {c u v} (hu : Blue c u) (hv : Blue c v) : Blue c (u ||| v) := by
  intro i hi
  simp only [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (hu i) (hv i)

private theorem blueSingle {c x} (hx : c x = false) : Blue c (1 <<< x) := by
  intro i hi
  have : x = i := by simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm] using hi
  simpa [← this] using hx

private structure Rule where
  x : Nat
  y : Nat
  z : Nat

private def Rule.Good (c : Nat → Bool) (r : Rule) :=
  c r.x = true → c r.y = true → c r.z = false

private def implications (x y z : Nat) : List Rule :=
  [⟨x,y,z⟩, ⟨y,x,z⟩] ++ (if y == z then [⟨x,x,z⟩] else []) ++
    (if x == z then [⟨y,y,z⟩] else [])

private theorem implications_good {c : Nat → Bool} {x y z}
    (no : ¬(c x = true ∧ c y = true ∧ c z = true))
    {r} (hr : r ∈ implications x y z) : r.Good c := by
  unfold implications at hr
  by_cases hy : y = z <;> by_cases hx : x = z <;>
    simp [hy, hx] at hr <;> rcases hr with h | h <;>
    repeat' first | cases h | intro <;> simp_all [Rule.Good] | contradiction

private def triples (n : Nat) : List Rule :=
  (List.range n).flatMap fun a =>
    (List.range ((n-1-a)/2)).flatMap fun k =>
      let x := foldPos n a
      let y := foldPos n (a+(k+1))
      let z := foldPos n (a+2*(k+1))
      implications x y z ++ implications y z x ++ implications z x y

private theorem triples_good {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {r} (hr : r ∈ triples n) : r.Good c := by
  simp only [triples, List.mem_flatMap, List.mem_range, List.mem_append] at hr
  obtain ⟨a,ha,k,hk,hr⟩ := hr
  have hEnd : a + 2*(k+1) < n := by omega
  have no : ¬(c (foldPos n a) = true ∧ c (foldPos n (a+(k+1))) = true ∧
      c (foldPos n (a+2*(k+1))) = true) := by
    rw [reflectAt hs ha, reflectAt hs (by omega), reflectAt hs hEnd]
    rintro ⟨h0,h1,h2⟩
    apply hw
    refine ⟨true,a,k+1,by omega,hEnd,?_⟩
    intro t ht
    change t ≤ 2 at ht
    interval_cases t <;> simp_all
  rcases hr with (hr | hr) | hr
  · exact implications_good no hr
  · apply implications_good _ hr
    tauto
  · apply implications_good _ hr
    tauto

private def lookup (tab : Array Nat) (x y : Nat) := (tab[Nat.pair x y]?).getD 0

private def insertRule (tab : Array Nat) (r : Rule) :=
  tab.setIfInBounds (Nat.pair r.x r.y) (lookup tab r.x r.y ||| (1 <<< r.z))

private def SoundTab (c : Nat → Bool) (tab : Array Nat) :=
  ∀ x y, c x = true → c y = true → Blue c (lookup tab x y)

private theorem insertRule_ok {c tab r} (ht : SoundTab c tab) (hr : r.Good c) :
    SoundTab c (insertRule tab r) := by
  intro x y hx hy
  by_cases he : Nat.pair r.x r.y = Nat.pair x y
  · obtain ⟨ex,ey⟩ := Nat.pair_eq_pair.mp he
    subst x; subst y
    simp only [lookup, insertRule, Array.getD_getElem?_setIfInBounds]
    split
    · exact blueOr (ht _ _ hx hy) (blueSingle (hr hx hy))
    · exact blueZero c
  · simpa only [lookup, insertRule, Array.getElem?_setIfInBounds_ne he] using ht x y hx hy

private def table (n : Nat) :=
  (triples n).foldl insertRule (Array.replicate ((n+1)^2+1) 0)

private theorem table_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c) :
    SoundTab c (table n) := by
  apply List.foldlRecOn (motive := SoundTab c)
  · intro x y _ _
    simp only [lookup, Array.getElem?_replicate]; split <;> exact blueZero c
  · intro tab ht r hr
    exact insertRule_ok ht (triples_good hs hw hr)

private def addBlue (tab : Array Nat) (x : Nat) (reds : List Nat) : Nat :=
  reds.foldl (fun acc y => acc ||| lookup tab x y) (lookup tab x x)

private theorem addBlue_ok {c tab x reds} (ht : SoundTab c tab) (hx : c x = true)
    (hr : ∀ y ∈ reds, c y = true) : Blue c (addBlue tab x reds) := by
  apply List.foldlRecOn (motive := Blue c)
  · exact ht x x hx hx
  · intro acc hacc y hy
    exact blueOr hacc (ht x y hx (hr _ hy))

private def points (n a d : Nat) :=
  (((List.range 15).map fun t => foldPos n (a+t*d)).mergeSort)

private theorem red_in_points {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {a d : Nat} (hd : 0 < d) (he : a+14*d<n) :
    ∃ x ∈ points n a d, c x = true := by
  by_contra! h
  apply hw
  refine ⟨false,a,d,hd,he,?_⟩
  intro t ht
  change t ≤ 14 at ht
  have hx : a+t*d<n := by have := Nat.mul_le_mul_right d ht; omega
  rw [← reflectAt hs hx]
  have hm : foldPos n (a+t*d) ∈ points n a d := by
    simp only [points, List.mem_mergeSort, List.mem_map, List.mem_range]
    exact ⟨t,by omega,rfl⟩
  simpa using h _ hm

private def branches (child : List Nat → Nat → Nat → Nat) (tab : Array Nat)
    (reds : List Nat) : List Nat → Nat → Nat → Nat
  | [], _, pos => pos
  | x::xs, blue, pos =>
    if blue.testBit x then branches child tab reds xs blue pos
    else
      let q := child (x::reds) (blue ||| addBlue tab x reds) pos
      if q == 0 then 0 else branches child tab reds xs (blue ||| (1 <<< x)) q

private theorem branches_ok {c : Nat → Bool} {tab child}
    (ht : SoundTab c tab)
    (hc : ∀ rs b p, (∀ y ∈ rs, c y = true) → Blue c b → child rs b p = 0)
    {reds : List Nat} (hr : ∀ y ∈ reds, c y = true) (xs : List Nat) (b p : Nat)
    (hb : Blue c b) (hw : ∃ x ∈ xs, c x = true) :
    branches child tab reds xs b p = 0 := by
  induction xs generalizing b p with
  | nil => simp at hw
  | cons x xs ih =>
    rw [branches]
    by_cases hbit : b.testBit x = true
    · rw [if_pos hbit]
      exact ih b p hb (by simpa [hb x hbit] using hw)
    · rw [if_neg hbit]
      cases hx : c x with
      | false =>
        split
        · rfl
        · apply ih _ _ (blueOr hb (blueSingle hx))
          simpa [hx] using hw
      | true =>
        have hchild := hc (x::reds) (b ||| addBlue tab x reds) p
          (by simpa [hx] using hr) (blueOr hb (addBlue_ok ht hx hr))
        simp [hchild]

private def walk (n : Nat) (tab : Array Nat) (get : Nat → Nat × Nat) :
    Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel+1, reds, blue, pos =>
    let (a,d) := get pos
    if 0 < d && a+14*d<n then
      branches (walk n tab get fuel) tab reds (points n a d) blue (pos+1)
    else 0

private theorem walk_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {tab} (ht : SoundTab c tab) (get : Nat → Nat × Nat) (fuel : Nat) (rs b p)
    (hr : ∀ y ∈ rs, c y = true) (hb : Blue c b) : walk n tab get fuel rs b p = 0 := by
  induction fuel generalizing rs b p with
  | zero => rfl
  | succ fuel ih =>
    simp only [walk]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact branches_ok ht ih hr _ b _ hb (red_in_points hs hw h.1 h.2)
    · rfl

private theorem certified {n} (get : Nat → Nat × Nat)
    (hc : walk n (table n) get 17 [] 0 0 ≠ 0) (c : Nat → Bool)
    (hs : ∀ x < n, c (n-1-x) = c x) : Wins n c := by
  by_contra hw
  exact hc (walk_ok hs hw (table_ok hs hw) get 17 [] 0 0 (by simp) (blueZero c))
