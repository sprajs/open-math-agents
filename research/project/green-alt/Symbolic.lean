import OMAReductions.R_Green14_W_3_15_R2

/-! A branch certificate for the two palindromic obstructions in the reduction.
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
private structure Board where
  width : Nat
  rows : Nat → Nat
  initial : Nat

private def cell (s : Board) (v x : Nat) :=
  if x < s.width then (v >>> (s.width*x)) &&& ((1 <<< s.width)-1) else 0

private def row (s : Board) (x : Nat) := if x < s.width then s.rows x else 0

private def checkedRow (n : Nat) (s : Board) (x : Nat) :=
  (List.range s.width).all fun y =>
    let m := cell s (s.rows x) y
    (m &&& geometry n x y) == m

private def checkedInitial (n : Nat) (s : Board) :=
  (List.range s.width).all fun x =>
    let m := cell s s.initial x
    (m &&& geometry n x x) == m

private def Compatible (s : Board) (c : Nat → Bool) (v : Nat) :=
  ∀ x, c x = true → Blue c (cell s v x)

private theorem blue_sub {c m g} (h : m &&& g = m) (hg : Blue c g) : Blue c m := by
  intro i hi
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hg i hi.2

private theorem row_compatible {n s c} (ht : SoundTab c (geometry n))
    (h : ∀ x < s.width, checkedRow n s x = true) {x} (hx : c x = true) :
    Compatible s c (row s x) := by
  intro y hy
  by_cases h1 : x<s.width
  · by_cases h2 : y<s.width
    · have hm := List.all_eq_true.mp (h x h1) y (List.mem_range.mpr h2)
      simpa only [row,if_pos h1] using blue_sub (beq_iff_eq.mp hm) (ht x y hx hy)
    · simp [cell,h2,blueZero]
  · simp [row,h1,cell,blueZero]

private theorem initial_compatible {n s c} (ht : SoundTab c (geometry n))
    (h : checkedInitial n s = true) : Compatible s c s.initial := by
  intro x hx
  by_cases h1 : x<s.width
  · have hm := List.all_eq_true.mp h x (List.mem_range.mpr h1)
    exact blue_sub (beq_iff_eq.mp hm) (ht x x hx hx)
  · simp [cell,h1,blueZero]

private theorem compatOr {s c a b} (ha : Compatible s c a) (hb : Compatible s c b) :
    Compatible s c (a ||| b) := by
  intro x hx
  by_cases h : x<s.width
  · simpa only [cell,if_pos h,Nat.shiftRight_or_distrib,Nat.and_or_distrib_right] using
      blueOr (ha x hx) (hb x hx)
  · simp [cell,h,blueZero]
private def Hit (c : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ c i = true

private def without (m b : Nat) := Nat.xor m (Nat.land m b)

private theorem hit_without {c m b} (h : Hit c m) (hb : Blue c b) : Hit c (without m b) := by
  obtain ⟨i,hi,hc⟩ := h
  have hf : b.testBit i = false := by
    cases hx : b.testBit i <;> simp_all [Blue]
  exact ⟨i,by simp [without,Nat.testBit_xor,Nat.testBit_and,hi,hf],hc⟩

private def validMove (n v : Nat) :=
  let a := v % 256
  let d := (v >>> 8) % 16
  let m := v >>> 12
  0 < d && a+14*d < n && (List.range 15).all (fun t => m.testBit (foldPos n (a+t*d)))

private theorem validMove_hit {n v c} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    (hv : validMove n v = true) : Hit c (v >>> 12) := by
  let a := v%256
  let d := (v >>> 8)%16
  have h : (0 < d ∧ a+14*d<n) ∧ ∀ t < 15, (v >>> 12).testBit (foldPos n (a+t*d)) = true := by
    simpa [validMove, a, d, List.all_eq_true] using hv
  by_contra! bad
  apply hw
  refine ⟨false,a,d,h.1.1,h.1.2,?_⟩
  intro t ht
  change t ≤ 14 at ht
  have hx : a+t*d<n := by have := Nat.mul_le_mul_right d ht; omega
  rw [← reflectAt hs hx]
  cases hc : c (foldPos n (a+t*d)) with
  | false => rfl
  | true => exact (bad ⟨_,h.2 t (by omega),hc⟩).elim

private def branchesB (child : Nat → Nat → Nat → Bool) (s : Board)
    (v : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, m, _, _ => m == 0
  | k+1, m, b, p =>
    if m == 0 then true else
      let x := (Nat.xor m (m-1)).log2
      child (Nat.lor v (row s x)) (Nat.lor b (cell s v x)) p &&
        branchesB child s v k (without m (1 <<< x)) (Nat.lor b (1 <<< x)) (p+1)

private theorem branchesB_ok {c : Nat → Bool} {s child}
    (ht : ∀ x, c x = true → Compatible s c (row s x))
    (hc : ∀ rs b p, Compatible s c rs → Blue c b → child rs b p = false)
    {v} (hr : Compatible s c v) (k m b p : Nat)
    (hb : Blue c b) (hw : Hit c m) : branchesB child s v k m b p = false := by
  have nz : m ≠ 0 := by rintro rfl; simpa [Hit] using hw
  induction k generalizing m b p with
  | zero => simp [branchesB,nz]
  | succ k ih =>
    simp only [branchesB, beq_iff_eq, nz, ↓reduceIte]
    let x := (Nat.xor m (m-1)).log2
    cases hx : c x with
    | false =>
      have hw' := hit_without hw (blueSingle hx)
      have hz := ih _ _ (p+1) (blueOr hb (blueSingle hx)) hw'
       (by rintro he; rw [he] at hw'; simpa [Hit] using hw')
      simp [x] at hz
      simp_all [x]
    | true =>
      have he := hc (v ||| row s x) (b ||| cell s v x) p
        (compatOr hr (ht x hx)) (blueOr hb (hr x hx))
      simp [x] at he
      simp_all [x]

private def walkB (s : Board) (mask children : Nat → Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, v, b, p =>
    branchesB (walkB s mask children fuel) s v 15 (without (mask p) b) b (children p)

private theorem walkB_ok {s c} (ht : ∀ x, c x = true → Compatible s c (row s x))
    {mask : Nat → Nat} (hm : ∀ p, Hit c (mask p)) (children : Nat → Nat)
    (fuel : Nat) (v b p) (hr : Compatible s c v) (hb : Blue c b) :
    walkB s mask children fuel v b p = false := by
  induction fuel generalizing v b p with
  | zero => rfl
  | succ fuel ih => exact branchesB_ok ht ih hr _ _ b _ hb (hit_without (hm p) hb)

private def stripe (step len : Nat) := ((1 <<< (step*len))-1) / ((1 <<< step)-1)
private def stripes (width : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d =>
    let u := (d >>> 14) % 8
    let step := if u=0 then width-1 else if u=1 then width+1 else if u=2 then width-2
      else if u=3 then width+2 else if u=4 then 2*width-1 else if u=5 then 2*width+1
      else if u=6 then width else 1
    let m := stripe step ((d >>> 17)%128)
    Nat.lor (m <<< (d%16384)) (stripes width k (d >>> 24))

private def rows201 (x : Nat) := (if x<50 then (if x<25 then (if x<12 then (if x<6 then (if x<3 then (if x<1 then stripes 101 6 0x13608312d07f4f40cb4ec06764941e670064 else (if x<2 then stripes 101 9 0x200ca0200a8020002211b7b209482409b154300c963413162c0cd else stripes 101 9 0x2270f02006302000104013004000461419760c133629483670065)) else (if x<4 then stripes 101 9 0x227100200c80400670601960600066141fd60c1996094e7630193 else (if x<5 then stripes 101 14 0x201d802006202000204e6aa0480ca0400cd0801fc0800081f1be11e954b3e9b7b4101f861426360c1ff else stripes 101 13 0x201300200680540c704e6ab0401330a02620a000a1360eb12d1af4b42c94ac2655e954c61025d))) else (if x<9 then (if x<7 then stripes 101 10 0x7406107400306e64506c12f0c02c80c000c5d432f5cc2cb5e954d6102c2 else (if x<8 then stripes 101 13 0x203080740c607406906e64606c1950e032e0e000e1f1c471e95b13c9be13f03275d43955cc331 else stripes 101 10 0x9406009400408e5e008c1941003941000105b43fb5ac3975c95b25f038c)) else (if x<10 then stripes 101 10 0x940c509406a08e5e108c1fa1203fa1200125b44615ac3fd5a96165d03f1 else (if x<11 then stripes 101 15 0x204380b405f0b40050ae57b0ac1f9140460140014171341169c471d1cad1c967a22a0eb2504565b44c75ac463 else stripes 101 10 0xb40c40b406b0ae57c0ac25f1604c616001659452d58c4c958967b5b04bb)))) else (if x<18 then (if x<15 then (if x<13 then stripes 101 10 0xd405e0d40060ce5160cc25e18052c18001857459356c52f58967c5b0520 else (if x<14 then stripes 101 13 0x205680d40c30d406c0ce5170cc2c41a05921a001a1d1d131c96e0389cad3b05855745f956c595 else stripes 101 10 0xf405d0f40070ee4b10ec2c31c05f81c001c55465f54c5fb5696e15905ea)) else (if x<16 then stripes 101 12 0xf40c20f406d0ee4b20ec3291161bb10d40f1e065e1e001e4346c542c66154974557064f else (if x<17 then stripes 101 13 0x2069811405c11400810e44c10c3281b1d791a97a92006c4200020369d133906b455472b54c6c7 else stripes 101 10 0x1140c111406e10e44d10c38e22072a22002253479152c72d5297aa550719))) else (if x<21 then (if x<19 then stripes 101 10 0x13405b13400912e3e712c38d2407902400245147f750c7935297ab55077e else (if x<20 then stripes 101 13 0x207c81340c013406f12e3e812c3f31b1ddf1a980f2607f6260026349d793707e351485d50c7f9 else stripes 101 12 0xf62230ed53f15405a15400a14e38214c3f228085c2800283f48c33ec85f509810530848)) else (if x<23 then (if x<22 then stripes 101 10 0x1540bf15407014e38314c4582a08c22a002a4f49294ec8c54e98745108ad else stripes 101 13 0x208f817405917400b16e31d16c457191e451898d82c09282c002c329ddf3509124f498f4ec92b) else (if x<24 then stripes 101 10 0x1740be17407116e31e16c4bd2e098e2e002e4d49f54cc9914c98d94f0977 else stripes 101 10 0x19405819400c18e2b818c4bc3009f43000304b4a5b4ac9f74c98da4f09dc))))) else (if x<37 then (if x<31 then (if x<28 then (if x<26 then stripes 101 15 0x20a281316d1129e451940bd194072191eab18e2b918c52218993e1ca2231f0a41320a5a3200324b4ac14aca5d else (if x<27 then stripes 101 10 0x1b40571b400d1ae2531ac521340ac0340034494b2748cac34a993f4d0aa6 else stripes 101 10 0x1b40bc1b40731ae2541ac587360b26360036494b8d48cb294899a34b0b0b)) else (if x<29 then stripes 101 13 0x20b58171f11169a071d40561d400e1ce1ee1cc5862e9eab310b70380b8c380038494bf348cb8f else (if x<30 then stripes 101 10 0x1d40bb1d40741ce1ef1cc5ec3a0bf23a003a474c5946cbf5469a08490bd5 else stripes 101 12 0xd62f30cd79f1f40551f400f1ee1891ec5eb374cbf36cc5b3c0c583c003c469a09490c3a))) else (if x<34 then (if x<32 then stripes 101 13 0x20c88171f77169a6d1f40ba1f40751ee18a1ec6512c9f112f0c9f3e0cbe3e003e454d2544ccc1 else (if x<33 then stripes 101 10 0x21405421401020e12420c650400d24400040434d8b42cd27449a6e470d04 else stripes 101 10 0x2140b921407620e12520c6b6434df142cd8d429ad2420d8a420042450d69)) else (if x<35 then stripes 101 13 0x20db8151fdd149b3623405323401122e0bf22c6b52a9f772d0dce434e5742cdf3440df0440044 else (if x<36 then stripes 101 12 0xd635b0cd8cf2340b823407722e0c022c71b334ebd32ce59409b37430e33460e56460046 else stripes 101 10 0x25405225401224e05a24c71a3f4f233ecebf409b38430e98480ebc480048)))) else (if x<43 then (if x<40 then (if x<38 then stripes 101 13 0x20ee8152043149b9c2540b725407824e05b24c780289fdd2b0efd3f4f893ecf254a0f224a004a else (if x<39 then stripes 101 10 0x27405127401326dff526c77f3d4fef3ccf8b3e9b9d410f624c0f884c004c else stripes 101 10 0x2740b627407926dff626c7e53d50553ccff13c9c013f0fc74e0fee4e004e)) else (if x<41 then stripes 101 15 0x210180f1a610ea0431320a9129c651710f516a35b26dff729411b29401428c7e43d50bb3cd057501054500050 else (if x<42 then stripes 101 10 0x2940b529407a28df9128c84a3b51213ad0bd3a9c663d10915210ba520052 else stripes 101 10 0x2b404f2b40152adf2b2ac84939518738d1233a9c673d10f6541120540054))) else (if x<46 then (if x<44 then stripes 101 15 0x211480540b404df2c13210f129ccb25431524e06124a0a927115b2b407b2ac8af3951ed38d189561186560056 else (if x<45 then stripes 101 10 0x2d404e2d40162cdec62cc8ae37525336d1ef389ccc3b11c05811ec580058 else stripes 101 12 0xb642b0adb2f2b52b92ad2552d40b32d407c2cdec72cc914369d303912255a12525a005a)) else (if x<48 then (if x<47 then stripes 101 15 0x212780b404d0ade61112175109d9423450f22e0cb22a10f25128a2f40172ec91337531f36d2bb5c12b85c005c else stripes 101 10 0x2f40b22f407d2ede622ec97935538534d321349d953712ef5e131e5e005e) else (if x<49 then stripes 101 10 0x31404c31401830ddfc30c9783353eb32d387349d96371354601384600060 else stripes 101 15 0x213a80f40b10eddfd1121db109dfa21470920e13520a1752313b931407e30c9de33545132d3ed6213ea620062)))))) else (if x<75 then (if x<62 then (if x<56 then (if x<53 then (if x<51 then stripes 101 12 0x9649308dc5f2754b726d45333404b33401932dd9732c9dd329dfb35141e641450640064 else (if x<52 then stripes 101 12 0x466aa04406231551d31154c30d4b9309e5f33407f32dd9832ca433540b06214b662012e else stripes 101 17 0x214d80865e00840600f22410e9ec315404a14dd321f49031ee19f1ea1db2114e831558330d51f35401a34ca4260151c6001f8)) else (if x<54 then stripes 101 12 0xc65160c405e2f55e92f16162ed5852e9ec435408034dd3334caa83740af5e15825e02c2 else (if x<55 then stripes 101 12 0x10644c10405c2d564f2cd5eb2f167b2e9ec537401b36dccd36caa73940495c15e85c038c else stripes 101 19 0x216080b1df10aa2410f22a70e9f291116e010a49314638214405a1940ae18dcce1ce2091f4afd2d56b52cd65137408136cb0d5a164e5a0456))) else (if x<59 then (if x<57 then stripes 101 12 0x1862b81840582b571b2ad6b72d17452c9f2a39401c38dc6838cb0c3b40485816b4580520 else (if x<58 then stripes 101 12 0x1c61ee1c40562b57812b17aa2ad71d2a9f8e39408238dc6938cb723b40ad56171a5605ea else stripes 101 17 0x217380d230d0c9ff21b4cf71ae2731aa2a71d17461f40471edc032061242040542b57e72ad7833b401d3acb715417805406b4)) else (if x<60 then stripes 101 12 0x24605a24405229584d29187428d7e9289ff33b40833adc043acbd73d40ac5217e652077e else (if x<61 then stripes 101 14 0x7656306debf1f58b31ed84f2918d9289ff4285f902840503d401e3cdb9e3ccbd63f404650184c500848 else stripes 101 17 0x218680d23730ca058194ef118e2dd18a30d1b18752340ab22db9f27591926d8b52c5ec62c404e3d40843ccc3c4e18b24e0912)))) else (if x<68 then (if x<65 then (if x<63 then stripes 101 12 0x25597f24d91b2719a326a059305dfc30404c3f401f3edb393ecc3b4140454c19184c09dc else (if x<64 then stripes 101 12 0x2559e5251a0824d98124a0bd345d3234404a3f40853edb3a3ecca14140aa4a197e4a0aa6 else stripes 101 17 0x219980b23d90aa121151b3616e34716a3731950eb255a4b24d9e72940442ada6d385c6838404841402040cca04819e4480b70)) else (if x<66 then stripes 101 14 0x765cb0d1ad21520511b5ab122da4d22a1223c5b9e3c404641408640dad540cd064340a9461a4a460c3a else (if x<67 then stripes 101 12 0x215b1720dab3231b3722a1233e4044405ad443402142da6f45404344cc9e441ab0440d04 else stripes 101 18 0x21ac80200420b243f0aa1871552e514e3b114a3d9171ad3215b7d20db192b41732adad740410e401b1643408742cd6b420dce465a0a))) else (if x<71 then (if x<69 then stripes 101 15 0x5404204da0a0840401f5be31edb7f211c0120a1883edb3f3e423e3e1b7c4142a3400e9845402244cd6a4a5940 else (if x<70 then stripes 101 15 0x740a706da0b0e403e1f5c491f1c661edbe51ea1ec3cdba73c436e3c1be23f43d33e0f6245408844cdd04e5876 else stripes 101 22 0x21bf807218106a43f0924a508a2500b40410b1ccb0ad9a50aa5cb12e41b1554df14403c1f5caf1edc4b27450326dc0f3a449e3a1c483c102c47402346cdcf5257ac)) else (if x<73 then (if x<72 then stripes 101 15 0xd40a60cd9a61a403a1d5d151d1d301cdcb11ca25138dc773845ce381cae3b46333a10f647408946ce355656e2 else stripes 101 15 0x11404010d9401b5d7b1add171d1d951ca25220403836dcdf3646fe361d143947633811c049402448ce345a5618) else (if x<74 then stripes 101 20 0x21d2809250b08a2b61156d910e48510a4a51340a5131d3112d9411b5de11add7d23489322dd4726403634482e341d7a36128a49408a48ce9a5e554e else stripes 101 15 0x17403f16d8db195e4718dde31b1e5f1aa2b72c403432ddaf32495e321de03549c33413544b40254ace99625484))))) else (if x<88 then (if x<81 then (if x<78 then (if x<76 then stripes 101 17 0x5669b091ec40f22b1135ead1940a418de4918d8dc18a31b30de17304a8e301e46334af332403232141e4b408b4aceff6653ba else (if x<77 then stripes 101 20 0x21e5807257106a37f0f58d30ee4ef0ea50b111e60195f1318deaf1d403e1cd8761f4c231ede7f2e4bbe2e1eac3014e83840304d40264ccefe6a52f0 else stripes 101 15 0x175f79171f8e16df1516a3801f40a31ed8772cdee72c4cee2c1f122f4d532e15b23e402e4d408c4ccf646e5226)) else (if x<79 then stripes 101 15 0x155fdf14df7b171ff316a38123403d22d8112adf4f2a4e1e2a1f782d4e832c167c44402c4f40274ecf6372515c else (if x<80 then stripes 101 20 0x21f880725d706a3e50d5acd0ce5590ca5710f1f8f15604514dfe11b4fb31adfb72540a224d812284f4e281fde2a17464a402a4f408d4ecfc9765092 else stripes 101 17 0x2270302237f0f60ab0ee0471520bd14a3e626e01f26d81326507e2620442950e329403c2a17ac4f40f34ed02f5040287a4fc8))) else (if x<84 then (if x<82 then stripes 101 17 0x5408e04d02e13611113212212e0ad12a44a24e0872451ae2420aa2752132618da2b40a12ad7ad4b42ef4ad1635640267e4efe else (if x<83 then stripes 101 22 0x220b805263d04a4ae0b5cc70b40290ae5c30ad02d0aa5d70d20be13617712e11317534316e0ef2252de2221102419a42f403b2ed7474744eb46d2975c4024824e34 else stripes 101 17 0xf408f0ed0931161dd1121ec10e17910a4af20e15720540e202176235473221a6e3140a030d7484346e742d3cb624022864d6a)) else (if x<86 then (if x<85 then stripes 101 17 0xf62430ee1df11225110a4b015402a14d0921ee1bf1e553e1e21dc2155a3201b3835403a34d6e23f48e33ed4ff6840208a4ca0 else stripes 101 24 0x2276c0225140221e80522b604a70304663d04651108e62d0b5ec10f62a90ee2451356d312e22719409018d0f81c566e1c22421e1c0237409f36d6e33b4adf3ad6336e401e8e4bd6) else (if x<87 then stripes 101 17 0xd630f0ce2ab0f231b0ea5151ae28f1a579e1a22a81d58031c1ccc1f402b1ed0f7374cdb36d7673b40393ad67d74401c924b0c else stripes 101 17 0xd63750d23800ce3110ca57918e2f71858ce18230e1b59331a1d9623409122d15d334ed732d89b3d409e3cd67e7a401a964a42)))) else (if x<94 then (if x<91 then (if x<89 then stripes 101 22 0x227090225dd0223180760bb06e69706a6a309231c0d63db0ce3770f5a630ee35f1659fe162374181e6029402c28d15c2f50d32ed9cf41403840d6188040189a4978 else (if x<90 then stripes 101 17 0xb64410b244a0ae3dd0aa5de14e3c7145b2e1423da175b93161f2a2b52cf2adb032d40922cd1c243409d42d6198640169e48ae else stripes 101 17 0x764a706e4430b24af0aa5df12e42f125c5e122440155cc3141ff42754cb26dc3733402d32d1c147403746d5b38c4014a247e4)) else (if x<92 then stripes 101 22 0x2276c0226430224480562b504e70104670907244b09650d08e4a90b5df30ae497105d8e1024a61220be2356c722dd6b37409336d22749409c48d5b4924012a6471a else (if x<93 then stripes 101 17 0x7657306e50f09257908a6440ee4ff0e5ebe0e250c115f231021881f58c31ede9f3d402e3cd2264d40364cd54e984010aa4650 else stripes 101 21 0x2277002276e0226a80226a40225de0225dc0425750826430ce5670c5fee0c25720f60530e22521b5abf1adfd341409440d28c4f409b4ed54f9e400eae4586))) else (if x<97 then (if x<95 then stripes 101 19 0x2276f02276b05257a0524af07663f07618306e5db06e5cf0a611e0a25d80c231c175cbb16e10747402f46d28b53403552d4e9a4400cb244bc else (if x<96 then stripes 101 17 0x227700226a804270d04264108e63708624e08263e0b62b30a23e6135eb712e23b4b40954ad2f155409a54d4eaaa400ab643f2 else stripes 101 17 0x227d602270e04270d0426a706e69f06637e0626a40963e30824b00f60b30ee36f51403050d2f059403458d484b04008ba4328)) else (if x<99 then (if x<98 then stripes 101 15 0x227070226a80225130464ae04270a0626a906257a0b62af0ae4a355409654d3565b40995ad485b64006be425e else stripes 101 13 0x2270e02264405e76f04277307a5de0764ab06e5d75b40315ad3555f40335ed41fbc4004c24194) else (if x<100 then stripes 101 8 0x5a70e0426a75f40975ed3bb61409860d420c24002c640ca else stripes 101 3 0x65403264d3bac9e774)))))))

private def board201 : Board := ⟨101,rows201,0xfffffffffffffffffffffffff90000000000000000000000004100000000000000000000000301000000000000000000000010010000000000000000000000800100000000000000000000050001000000000000000000002000010000000000000000000100000100000000000000000009000001000000000000000000400000010000000000000000020000000100000000000000001100000001000000000000000080000000010000000000000004000000000100000000000000210000000001000000000000010000000000010000000000000800000000000100000000000041000000000001000000000002000000000000010000000000100000000000000100000000008100000000000001000000000400000000000000010000000020000000000000000100000001010000000000000001000000080000000000000000010000004000000000000000000100000201000000000000000001000010000000000000000000010000800000000000000000000100040100000000000000000001002000000000000000000000010100000000000000000000000108010000000000000000000001400000000000000000000000020000000000000000000000001001000000000000000000000080000000000000000000000004000000000000000000000000200100000000000000000000010000000000000000000000000800000000000000000000000040010000000000000000000002000000000000000000000000100000000000000000000000008001000000000000000000000400000000000000000000000020000000000000000000000001000100000000000000000000080000000000000000000000004000000000000000000000000200010000000000000000000010000000000000000000000000800000000000000000000000040001000000000000000000002000000000000000000000000100000000000000000000000008000100000000000000000000400000000000000000000000020000000000000000000000001000010000000000000000000080000000000000000000000004000000000000000000000000200001000000000000000000010000000000000000000000000800000000000000000000000040000100000000000000000002000000000000000000000000100000000000000000000000008000010000000000000000000400000000000000000000000020000000000000000000000001000001000000000000000000080000000000000000000000004000000000000000000000000200000100000000000000000010000000000000000000000000800000000000000000000000040000010000000000000000002000000000000000000000000100000000000000000000000008000001000000000000000000400000000000000000000000020000000000000000000000001000000100000000000000000080000000000000000000000004000000000000000000000000200000010000000000000000010000000000000000000000000800000000000000000000000040000001000000000000000002000000000000000000000000100000000000000000000000008000000100000000000000000400000000000000000000000020000000000000000000000001000000010000000000000000080000000000000000000000004000000000000000000000000200000001000000000000000010000000000000000000000000⟩

private def rows206 (x : Nat) := (if x<51 then (if x<25 then (if x<12 then (if x<6 then (if x<3 then (if x<1 then stripes 103 6 0x1561f62900cd3d119e5140cf66c069669551 else (if x<2 then stripes 103 7 0x2290a02000204406665413764c0d1670134669552 else stripes 103 11 0x2290b020113040136040004060001211cd52095b843019b429c6d65419f64c139)) else (if x<4 then stripes 103 9 0x5406504e8a304006906019e06000663420762c1a16502026495b9 else (if x<5 then stripes 103 11 0x200cc0200020500ce04e8a40400d108020608000863426f63026962c20962961f else stripes 103 16 0x2024902013602006a04013907406406e83c0a026e0a000a1912d4189cd5211d3d2096202702d026a1f66142d760c271))) else (if x<9 then (if x<7 then stripes 103 10 0x740cb07400306e83d06c1350c02d60c000c61433f61033760c2d9609686 else (if x<8 then stripes 103 10 0x7406b06c19d09406308e7d50e033e0e000e5f43a75ec34161039e609687 else stripes 103 13 0x2037f0940ca09400408e7d608c19c1003a61000101f1da51e96ed3f04053e9d3d5f440f5ec3a9)) else (if x<10 then stripes 103 10 0x9406c08c2040b40620ae76e12040e1200125d44775cc4115f046c5e96ee else (if x<11 then stripes 103 12 0xb40c90b40050ae76f0ac2031362ca1404761400142504d337140a4944df5cc4795c9754 else stripes 103 13 0x204b50b406d0ac26b0d40610ce7071604de1600161f1e0d1e97553d053a3c9da55b45475ac4e1)))) else (if x<18 then (if x<15 then (if x<13 then stripes 103 10 0xd40c80d40060ce7080cc26a1805461800185b45af5b05a15ac5495a97bb else (if x<14 then stripes 103 10 0xd406e0cc2d20f40600ee6a01a05ae1a001a59461758c5b15b06085a97bc else stripes 103 13 0x205eb0f40c70f40070ee6a10ec2d11d1e751c98221c06161c001c3b066f3a9e0d59467f58c619)) else (if x<16 then stripes 103 12 0xf406f0ec33911633411405f10e63910d4dc1e067e1e001e4546e744c6815906d6589823 else (if x<17 then stripes 103 10 0x1140c611400810e63a10c3382006e620002057474f57073d56c6e9569889 else stripes 103 13 0x2072111407010c3a013405e12e5d21d1edd1c988a22074e2200223907a4389e755547b754c751))) else (if x<21 then (if x<19 then stripes 103 10 0x1340c513400912e5d312c39f2407b624002455481f55080b54c7b95498f0 else (if x<20 then stripes 103 10 0x13407112c40715405d14e56b26081e26002653488752c8215508725498f1 else stripes 103 15 0x208571540c415400a15167614e56c14c406149edd1b1f451a99572108d920a3342808862800285348ef52c889)) else (if x<23 then (if x<22 then stripes 103 10 0x15407214c46e17405c16e5042a08ee2a002a51495750c8f1530940529958 else stripes 103 10 0x1740c317400b16e50516c46d2c09562c002c5149bf5109a750c9595099be) else (if x<24 then stripes 103 13 0x2098d17407316c4d519405b18e49d1b1fad1a99bf2e09be2e002e350a0e349f454f4a274ec9c1 else stripes 103 10 0x1940c219400c18e49e18c4d4300a263000304f4a8f4f0a754eca294e9a25))))) else (if x<38 then (if x<31 then (if x<28 then (if x<26 then stripes 103 12 0xf64080ed74819407418c53c1b405a1ae436320a8e3200323d4af73cca914f0adc4e9a26 else (if x<27 then stripes 103 13 0x20ac3192015189a8c1b40c11b400d1ae4371ac53b330b43329fad340af63400344d4b5f4ccaf9 else stripes 103 10 0x1b40751ac5a31d40591ce3cf360b5e3600364b4bc74acb614d0baa4c9a8d)) else (if x<29 then stripes 103 10 0x1d40c01d400e1ce3d01cc5a2380bc63800384b4c2f4b0c114acbc94a9af3 else (if x<30 then stripes 103 13 0x20bf919207d189af41d40761cc60a1f40581ee368310c7830a0153a0c2e3a003a494c9748cc31 else stripes 103 12 0xf64721d0cdf1f40bf1f400f1ee3691ec6092b18e2394cff3c0c963c003c48cc99489b5a))) else (if x<34 then (if x<32 then stripes 103 10 0x1f40771ec67121405720e3013e0cfe3e003e474d6746cd01490d46489b5b else (if x<33 then stripes 103 13 0x20d2f1720e5169bc12140be21401020e30220c6702f0dad2ea07d400d66400040474dcf46cd69 else stripes 103 10 0x21407820c6d823405622e29a420dce420042454e3744cdd1470e14469bc2)) else (if x<36 then (if x<35 then stripes 103 10 0x2340bd23401122e29b22c6d742ce39429c8d454e9f450e7b440044480e36 else stripes 103 15 0x20e65111a1810a0e517214d169c291b0ee21aa47223407922c73f25405524e233434f0742cea1460e9e460046) else (if x<37 then stripes 103 10 0x2540bc25401224e23424c73e434f6f430f4942cf09429c8f480f06480048 else stripes 103 10 0x25407a24c7a627405426e1cc414fd740cf71430fb0429c904a0f6e4a004a)))) else (if x<44 then (if x<41 then (if x<39 then stripes 103 13 0x20f9b1521b5149cf62740bb27401326e1cd26c7a52b10172aa14d41503f40cfd94c0fd64c004c else (if x<40 then stripes 103 10 0x27407b26c80d29405328e1653f50a73ed04141107e409cf74e103e4e004e else stripes 103 12 0xd65461910e5251b4e2940ba29401428e16628c80c31510f3ed0a93e9d5d5010a6500050)) else (if x<42 then stripes 103 13 0x210d115221d149d5e29412129407c29114c28e16728c87428a1b53d51773cd11152110e520052 else (if x<43 then stripes 103 10 0x2b40b92b40152ae0ff2ac8733d51df3d11b33cd1793c9dc4541176540054 else stripes 103 10 0x2b407d2ac8db2d40512ce0973b52473ad1e13d121a3c9dc55611de560056))) else (if x<47 then (if x<45 then stripes 103 15 0x212070540b804e098132285129e2b27432527128126e1d326a21d2d40162cc8da3b52af3ad249581246580058 else (if x<46 then stripes 103 12 0xb65b00adc202d53172d407e2cd2b12cc9422f40502ee0303b12e83a9e2c5a12ae5a005a else stripes 103 10 0x2f40b72f40172ee0312ec94139537f39134f38d319389e925c13165c005c)) else (if x<49 then (if x<48 then stripes 103 15 0x2133d0b404f0adfc91322ed129e932545292513b624e23f24a2852f407f2ec9a93753e736d3815e137e5e005e else stripes 103 10 0x3140b631401830dfca30c9a837544f37141d36d3e9369ef96013e6600060) else (if x<50 then stripes 103 10 0x31408030ca1033404e32df623554b734d451371484369efa62144e620062 else stripes 103 16 0x214730d1dba0ca2ed0f40b5112355109f601514eb14a5b01e22a823472d33401932ca0f35551f4414b664006466d4b9)))))) else (if x<77 then (if x<64 then (if x<57 then (if x<54 then (if x<52 then stripes 103 10 0x33558733408132d52132ca7735404d35155234defb349f6166151e660066 else (if x<53 then stripes 103 12 0x468a30440653355ef3315b932d589329fc73540b435401a34defc34ca76641586640134 else stripes 103 17 0x215a90867d50840631123bd109fc815404c14de9421493121162020e31720a35531565730d5f135408234cade6215ee620202)) else (if x<55 then stripes 103 12 0xc67070c40613156bf31168730d65930a02e3740b337401b36de9536cadd6016566002d0 else (if x<56 then stripes 103 14 0x9668408de8c10663910405f25572724d6c13116ee30a02f37408336cb4539404b38de2d5e16be5e039e else stripes 103 17 0x216df0f24250ea09514656b14405d1940b218de2e1f4b351f17551ee3831ea3bd2f578f2ed72939401c38cb445c17265c046c))) else (if x<60 then (if x<58 then stripes 103 12 0x18649d18405b2d57f72cd7912f17bc2ea09639408438cbac3b404a3addc65a178e5a053a else (if x<59 then stripes 103 12 0x1c63cf1c40592d585f2d18232cd7f92ca0fc3b40b13b401d3addc73acbab5817f6580608 else stripes 103 17 0x218150f248d0ea0fd1d4d391d188a1ce3ef1ca4251f40491edd5f2063012040572b58c72ad8613b40853acc1356185e5606d6)) else (if x<62 then (if x<61 then stripes 103 14 0x966ee1118f119202621592f2462332440552ad8c92aa1633d40b03d401e3cdd603ccc125418c65407a4 else stripes 103 12 0x2661cd2959972840532b19582ad9312aa1643d40863ccc7a3f40483edcf852192e520872) else (if x<63 then stripes 103 17 0x2194b0d24f50ca1ca1b4f3d1b19bf1ae45b1aa48d2340af22dcf92959ff28d9992c60972c40513f401f3ecc79501996500940 else stripes 103 12 0x275a6726da01291a2628a1cb305fc930404f3f40873ecce141404740dc914e19fe4e0a0e)))) else (if x<70 then (if x<67 then (if x<65 then stripes 103 12 0x275acf271a8d26da6926a231345efb34404d4140ae41402040dc9240cce04c1a664c0adc else (if x<66 then stripes 103 20 0x21af4021a8109215c08a4f50b1c8e0d255d0ca2320ea6ee19514118e4c7255b3724dad12940462adbc1385e2d38404b41408840cd484a1ace4a0baa else stripes 103 12 0x255b9f251b5b24db3924a2983c5d5f3c40494340ad43402142dc2b42cd47481b36480c78)) else (if x<68 then stripes 103 12 0x235c0722dba1251bc224a299405c9140404743408942dc2c42cdaf474045461b9e460d46 else (if x<69 then stripes 103 17 0x21bb70b25c50aa2ff155345171c2916e53316a55d235c6f22dc092d40ac2cdbc442ce17454022444045441c06465b5b460dae else stripes 103 15 0x21b5c020044044043215cd720dc71231c9022a3004341e242dc2e42417b421c6e420ee245408a44ce16485af5))) else (if x<73 then (if x<71 then stripes 103 17 0x540ab04db5d0767c20a40410d1cf7132292195d3f20dcd920a36641431840dc984042b1401cd6400fb047402346ce154c5a27 else (if x<72 then stripes 103 20 0x21ced09404308daf50b262d0aa36710403f155549151d5e14e59f14a5c51f5da71edd4129444e28dd023e43e73e1d3e3e107e47408b46ce7d505959 else stripes 103 15 0xb40aa0adaf616403d1f5e0f1f1dc51edda91ea3cd3d45843cdd6c3c451d3c1da63c114c49402448ce7c54588b)) else (if x<75 then (if x<74 then stripes 103 15 0xf40420eda8e1d5e771cde111c403b1f1e2c1ea3ce3b46ba3addd63a46533a1e0e3a121a49408c48cee45857bd else stripes 103 20 0x21e2309269508a4341140a910da8f13574d131e9312e60b12a62d1d5edf1cde792240392547f024de40384789381e763812e84b40254acee35c56ef) else (if x<76 then stripes 103 17 0x5682c04e364155f4715404114dee114da271d1efa1ca43528403737492636deaa3648bf361ede3613b64b408d4acf4b605621 else stripes 103 15 0x1740a816da281b5faf1b1f611adf491aa49b2e4035354a5c34df143449f5341f463414844d40264ccf4a645553))))) else (if x<90 then (if x<83 then (if x<80 then (if x<78 then stripes 103 20 0x21f590926fd08a49c115951111fc810e67710a69519601718dfb11b40401ad9c0214b9220df7e324b2b321fae3215523440334d408e4ccfb2685485 else (if x<79 then stripes 103 15 0x19607f19202f18e01918a5021d40a71cd9c1314cc830dfe8304c613020163016203a40314f40274ecfb16c53b7 else stripes 103 15 0x1760e716e08119209618a50321403f20d9592f4dfe2ee0522e4d972e207e2e16ee40402f4f408f4ed0197052e9)) else (if x<81 then stripes 103 22 0x2208f0524fe04a6fd07276506a5690920fd08a82c0f5b550ee6e317614f16e0e91d4f341ce0bc2340a622d95a2c4ecd2c20e62c17bc46402d51402850d01874521b else (if x<82 then stripes 103 15 0x1561b714e15117216416a56a27403e26d8f22b506a2ae1262a50032a214e2a188a4c402b51409050d08078514d else stripes 103 15 0x15621f1521cb14e1b914a5d02951a02940a528e19028d8f32851392821b62819585140f850d0e85240297c507f))) else (if x<86 then (if x<84 then stripes 103 22 0x221c505409104d0e70727cd06a5d10d5d590d22320ce74f0ca76513628712e2211952d618e1fa26526f26221e261a262d403d2cd88b4d42fe4cd222584027804fb1 else (if x<85 then stripes 103 17 0xb402a0ad0e61362ef13229912e28912a63725540c24e2642453a5242286241af42f40a42ed88c49450448d35c5e4025844ee3 else stripes 103 19 0x229000225d00d63570ce2f10f40920ed14e13230012a63823554222e2ce2254db2222ee221bc233403c32d82445470a44d496644023884e15)) else (if x<88 then (if x<87 then stripes 103 22 0x222fb05283504a69e0b5f5d0b23670ae7bb0aa7cd1163bf10e35915567815402b14e33814d14d205611202356201c903540a334d82541491040d5d06a40218c4d47 else stripes 103 17 0xf64270ee3c11123ce10a69f19409318d1b51f57ae1ee3a21e57471e23be1e1d5e39403b38d7bd3d4b163cd70a70401f904c79) else (if x<89 then stripes 103 17 0xf648f0f24350ee4290ea7051d58e41ce40c1c587d1c24261c1e2c1f402c1ed1b4394d1c38d8443b40a23ad7be76401d944bab else stripes 103 22 0x2243105289d04a70609616109249c08e82708a8350d64f70ce491115a1a10e4761a59b31a248e1a1efa23409422d21c354f2234d97e3f403a3ed7567c401b984add)))) else (if x<96 then (if x<93 then (if x<91 then stripes 103 19 0x2296a05250307276a09655f0ce4f90ca76c195b5018e4e0185ae91824f6181fc829402d28d21b31512830dab84140a140d7578240199c4a0f else (if x<92 then stripes 103 17 0xb65c70ae5610d256a0ca76d175c8616e54a165c1f16255e1620962d532e2d40952cdbf22cd28345403944d6ef884017a04941 else stripes 103 22 0x229050227d30225670763650725d106e89306a89d0b662f0ae5c90d5dbc0ce5b4145d551425c614216429553428dd2c33402e32d2824740a046d6f08e4015a44873)) else (if x<94 then stripes 103 17 0x9669708e6310b26380aa7d4135ef212e61e125e8b12262e12223225573a24de6637409636d2ea4b40384ad688944013a847a5 else (if x<95 then stripes 103 17 0x966ff09269f08e69908a83a11602810e688105fc110269610230021594020dfa03d402f3cd2e94d409f4cd6899a4011ac46d7 else stripes 103 22 0x2296d02296a02283b02270602256904e8ff04a63807676706e70109615e08e6f20e60f70e26fe0e23ce1d5b461ce0da41409740d35151403750d621a0400fb04609))) else (if x<99 then (if x<97 then stripes 103 19 0x2296b02276d04689e0467d204276908283b0d62940ce75c0c622d0c27660c249c195d4c18e21447403046d35053409e52d622a6400db4453b else (if x<98 then stripes 103 18 0x2290602283a0427d10727d406a8a20b63ca0ae7c60a63630a27ce0a256a155f5214e34e4b40984ad3b857403656d5baac400bb8446d else stripes 103 17 0x2296b05e96d05a83b05650004e83008649908283608276d08263811615810e48851403150d3b759409d58d5bbb24009bc439f)) else (if x<101 then (if x<100 then stripes 103 16 0x5663604e89a0429090727d406a8a20665cf06289e0627060d635e0ce5c255409954d41f5d40355cd553b84007c042d1 else stripes 103 14 0x2283a05a70504e90404290904290607a76d09656408e6fc5b40325ad41e5f409c5ed554be4005c44203) else (if x<102 then stripes 103 11 0x2296e02283602276a04283907a83b5f409a5ed48663403462d4ecc44003c84135 else stripes 103 6 0x65409b65403364d4ed64d485ca4001cc4067)))))))

private def board206 : Board := ⟨103,rows206,0x800000000000000000000000022000000000000000000000000008000000000000000000000000020000000000000000000000080080000000000000000000000000200000000000000000000000000800000000000000000000200002000000000000000000000000008000000000000000000000000020000000000000000000800000080000000000000000000000000200000000000000000000000000800000000000000002000000002000000000000000000000000008000000000000000000000000020000000000000008000000000080000000000000000000000000200000000000000000000000000800000000000020000000000002000000000000000000000000008000000000000000000000000020000000000080000000000000080000000000000000000000000200000000000000000000000000800000000200000000000000002000000000000000000000000008000000000000000000000000020000000800000000000000000080000000000000000000000000200000000000000000000000000800002000000000000000000002000000000000000000000000008000000000000000000000000020008000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000⟩

private structure Trial where
  x : Nat
  blue : Nat
  pos : Nat

private def trialCheck (s : Board) (children get : Nat → Nat) (t : Trial) :=
  walkB s (fun p => get p >>> 12) children 17 (s.initial ||| row s t.x)
    (t.blue ||| cell s s.initial t.x) t.pos

private theorem trial_sound {n c get s children} (hs : ∀ x < n, c (n-1-x) = c x) (hw : ¬ Wins n c)
    (hrow : ∀ x < s.width, checkedRow n s x = true) (hinit : checkedInitial n s = true)
    (valid : ∀ p, validMove n (get p) = true) {t : Trial} (h : trialCheck s children get t = true)
    (hb : Blue c t.blue) : c t.x = false := by
  cases hx : c t.x with
  | false => rfl
  | true =>
    have ht := @row_compatible n s c (geometry_ok hs hw) hrow
    have init := initial_compatible (geometry_ok hs hw) hinit
    have he := walkB_ok (fun x => @ht x) (fun p => validMove_hit hs hw (valid p))
      children 17 (s.initial ||| row s t.x) _ t.pos (compatOr init (ht hx)) (blueOr hb (init t.x hx))
    simp [trialCheck,he] at h

private def accumulate (b : Nat) (t : Trial) :=
  if (t.blue &&& b) == t.blue then Nat.lor b (1 <<< t.x) else b

private theorem by_trials {n} (s : Board) (children get : Nat → Nat) {k : Nat} (trial : Fin k → Trial)
    (hrow : ∀ x < s.width, checkedRow n s x = true) (hinit : checkedInitial n s = true)
    (valid : ∀ p, validMove n (get p) = true)
    (hchecks : ∀ i, trialCheck s children get (trial i) = true) (finalMove : Nat)
    (hvalid : validMove n finalMove = true)
    (hfinal : ((finalMove >>> 12) &&& ((List.finRange k).map trial).foldl accumulate 0) =
      finalMove >>> 12) (c : Nat → Bool) (hs : ∀ x < n, c (n-1-x) = c x) : Wins n c := by
  by_contra hw
  have hb : Blue c (((List.finRange k).map trial).foldl accumulate 0) := by
    apply List.foldlRecOn (motive := Blue c)
    · exact blueZero c
    · intro b hb t ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      unfold accumulate
      split
      · rename_i he
        exact blueOr hb (blueSingle (trial_sound hs hw hrow hinit valid (hchecks i)
          (blue_sub (beq_iff_eq.mp he) hb)))
      · exact hb
  obtain ⟨i,hi,hc⟩ := validMove_hit hs hw hvalid
  have hh := blue_sub hfinal hb i hi
  simp_all


end OMA.Pal15
