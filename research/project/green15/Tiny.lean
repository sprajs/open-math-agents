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

private def SoundTab (c : Nat → Bool) (tab : Nat → Nat → Nat) :=
  ∀ x y, c x = true → c y = true → Blue c (tab x y)

private def forced (n z : Nat) := 1 <<< foldPos n z

private theorem force_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x)
    {z : Nat} (hz : z<n) (hc : c z = false) : Blue c (forced n z) := by
  apply blueSingle
  rwa [reflectAt hs hz]

private theorem no_ap {n c} (hw : ¬ Wins n c) (a d : Nat) (hd : 0<d)
    (he : a+2*d<n) : ¬ (c a=true ∧ c (a+d)=true ∧ c (a+2*d)=true) := by
  rintro ⟨h0,h1,h2⟩
  apply hw
  refine ⟨true,a,d,hd,he,?_⟩
  intro t ht
  change t ≤ 2 at ht
  interval_cases t <;> simp_all

private def extend (n u v : Nat) :=
  if u<v then
    let d := v-u
    (if d≤u then forced n (u-d) else 0) |||
    (if v+d<n then forced n (v+d) else 0) |||
    (if d%2==0 then forced n (u+d/2) else 0)
  else 0

private theorem extend_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {u v : Nat} (hv : v<n) (hu' : c u=true) (hv' : c v=true) :
    Blue c (extend n u v) := by
  unfold extend
  split
  · rename_i huv
    dsimp only
    apply blueOr
    · apply blueOr
      · split
        · rename_i hlo
          apply force_ok hs (by omega)
          have h := no_ap hw (u-(v-u)) (v-u) (by omega) (by omega)
          simpa [show u-(v-u)+(v-u)=u by omega, show u-(v-u)+2*(v-u)=v by omega,
            hu',hv'] using h
        · exact blueZero c
      · split
        · rename_i he
          apply force_ok hs he
          have h := no_ap hw u (v-u) (by omega) (by omega)
          simpa [show u+(v-u)=v by omega,show u+2*(v-u)=v+(v-u) by omega,hu',hv'] using h
        · exact blueZero c
    · split
      · rename_i he
        have hm : (v-u)%2=0 := by simpa using he
        apply force_ok hs (by omega)
        have h := no_ap hw u ((v-u)/2) (by omega) (by omega)
        simpa [show u+2*((v-u)/2)=v by omega,hu',hv'] using h
      · exact blueZero c
  · exact blueZero c

private def pairBan (n x y : Nat) := extend n (min x y) (max x y)

private theorem pairBan_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {x y : Nat} (hx : x<n) (hy : y<n) (hxc : c x=true) (hyc : c y=true) :
    Blue c (pairBan n x y) := by
  rcases le_total x y with h | h
  · simpa [pairBan,min_eq_left h,max_eq_right h] using extend_ok hs hw hy hxc hyc
  · simpa [pairBan,min_eq_right h,max_eq_left h] using extend_ok hs hw hx hyc hxc

/- If the two remaining terms reflect into one another, their common color
alone completes the red triple. The central point is the second exceptional
case and excludes every other reflected pair. -/
private def singleEnd (n x : Nat) :=
  let z := (x+n-1)/3
  if (x+n-1)%3==0 && z≠x && z<n then forced n z else 0

private theorem singleEnd_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {x : Nat} (hx : x<n) (hr : c x=true) : Blue c (singleEnd n x) := by
  unfold singleEnd
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    let z := (x+n-1)/3
    have hz : z<n := h.2
    have hz' : 3*z=x+n-1 := by dsimp [z]; omega
    apply force_ok hs hz
    cases hc : c z with
    | false => rfl
    | true =>
      have hc' : c (n-1-z)=true := (hs z hz).trans hc
      by_cases hlt : x<z
      · have hn := no_ap hw x (z-x) (by omega) (by omega)
        exact (hn ⟨hr,by rwa [show x+(z-x)=z by omega],by rwa [show x+2*(z-x)=n-1-z by omega]⟩).elim
      · have hxz : x≠z := Ne.symm h.1.2
        have hn := no_ap hw (n-1-z) (x-z) (by omega) (by omega)
        exact (hn ⟨hc',by rwa [show n-1-z+(x-z)=z by omega],by rwa [show n-1-z+2*(x-z)=x by omega]⟩).elim
  · exact blueZero c

private def centerBan (n x : Nat) :=
  if 2*x+1=n then (1 <<< x)-1 else 0

private theorem centerBan_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    {x : Nat} (hr : c x=true) : Blue c (centerBan n x) := by
  unfold centerBan
  split
  · rename_i h
    intro i hi
    have hl : i<x := by simpa [Nat.shiftLeft_eq] using hi
    cases hc : c i with
    | false => rfl
    | true =>
      have hn := no_ap hw i (x-i) (by omega) (by omega)
      exact (hn ⟨hc, by rwa [show i+(x-i)=x by omega],
        by rw [show i+2*(x-i)=n-1-i by omega, hs i (by omega),hc]⟩).elim
  · exact blueZero c

private def geometry (n x y : Nat) :=
  if x<n && y<n then
    let m := n-1-y
    pairBan n x y ||| pairBan n x m ||| (if x==y then
      singleEnd n x ||| singleEnd n m ||| centerBan n x else 0)
  else 0

private theorem geometry_ok {n c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c) :
    SoundTab c (geometry n) := by
  intro x y hxc hyc
  unfold geometry
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    dsimp only
    have hm : n-1-y < n := by omega
    have hmc := (hs y h.2).trans hyc
    apply blueOr (blueOr (pairBan_ok hs hw h.1 h.2 hxc hyc)
      (pairBan_ok hs hw h.1 hm hxc hmc))
    split
    · exact blueOr (blueOr (singleEnd_ok hs hw h.1 hxc) (singleEnd_ok hs hw hm hmc))
        (centerBan_ok hs hw hxc)
    · exact blueZero c
  · exact blueZero c
private def addBlue (tab : Nat → Nat → Nat) (x : Nat) (reds : List Nat) : Nat :=
  reds.foldl (fun acc y => acc ||| tab x y) (tab x x)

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

private def branches (child : List Nat → Nat → Nat → Nat) (tab : Nat → Nat → Nat)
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
        dsimp only
        split
        · rfl
        · apply ih _ _ (blueOr hb (blueSingle hx))
          simpa [hx] using hw
      | true =>
        have hchild := hc (x::reds) (b ||| addBlue tab x reds) p
          (by simpa [hx] using hr) (blueOr hb (addBlue_ok ht hx hr))
        simp [hchild]

private def walk (n : Nat) (tab : Nat → Nat → Nat) (get : Nat → Nat × Nat) :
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
    (hc : walk n (geometry n) get 17 [] 0 0 ≠ 0) (c : Nat → Bool)
    (hs : ∀ x < n, c (n-1-x) = c x) : Wins n c := by
  by_contra hw
  exact hc (walk_ok hs hw (geometry_ok hs hw) get 17 [] 0 0 (by simp) (blueZero c))
example : points 201 2 1 = (List.range 15).map (·+2) := by decide +kernel
example : geometry 201 3 7 > 0 := by decide +kernel
example : branches (fun _ _ _ => 1) (geometry 201) [] (points 201 2 1) 0 1 = 1 := by decide +kernel
example : walk 201 (geometry 201) (fun _ => (2,1)) 2 [] 0 0 = 0 := by decide +kernel
end OMA.Pal15
