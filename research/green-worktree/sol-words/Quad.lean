import OMAStatements.S_oeis_a224292

open scoped List
namespace OMA.Unique1243
open OMA.S_oeis_a224292
private abbrev IsPerm (n : ℕ) (l : List ℕ) := l.Perm (List.range n)

private lemma perm_size {n : ℕ} {l : List ℕ} (h : IsPerm n l) : l.length=n := by
  simpa using h.length_eq

private lemma perm_mem {n : ℕ} {l : List ℕ} (h : IsPerm n l) {x : ℕ} :
    x ∈ l ↔ x < n := h.mem_iff.trans List.mem_range

private lemma perm_of_bounds {n : ℕ} {l : List ℕ} (nd : l.Nodup) (hl : l.length=n)
    (hh : ∀ x ∈ l, x < n) : IsPerm n l := by
  classical
  have hs : l.toFinset ⊆ Finset.range n := by
    simpa [Finset.subset_iff] using hh
  have eq : l.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le hs
    simp [List.toFinset_card_of_nodup nd,hl]
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro x
  simpa using show x ∈ l.toFinset ↔ x ∈ Finset.range n by rw [eq]

private def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (σ i).val

private lemma perm_word_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsPerm n (permWord σ) := by
  apply perm_of_bounds
  · rw [permWord,List.ofFn_eq_map]
    exact (List.nodup_finRange _).map (fun a b h => σ.injective (Fin.val_injective h))
  · simp [permWord]
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (σ i).isLt

private lemma perm_word_injective (n : ℕ) : Function.Injective (@permWord n) := by
  intro a b h
  have e := List.ofFn_injective h
  ext i
  exact congrFun e i

private lemma perm_word_exists {n : ℕ} {l : List ℕ} (hl : IsPerm n l) :
    ∃ σ : Equiv.Perm (Fin n), permWord σ=l := by
  classical
  have len := perm_size hl
  let idx (i : Fin n) : Fin l.length := Fin.cast len.symm i
  let f (i : Fin n) : Fin n :=
    ⟨l.get (idx i),(perm_mem hl).mp (List.get_mem _ _)⟩
  have inject : Function.Injective f := by
    intro i j eq
    have h := (hl.nodup_iff.mpr List.nodup_range).get_inj_iff.mp (congrArg Fin.val eq :
      l.get (idx i)=l.get (idx j))
    exact Fin.val_injective (congrArg (fun x : Fin l.length => x.val) h)
  let σ := Equiv.ofBijective f inject.bijective_of_finite
  refine ⟨σ,?_⟩
  apply List.ext_getElem
  · simp [permWord,len]
  · intro i hi hj
    simp only [permWord,List.getElem_ofFn]
    rfl

private def Ins (w : List ℕ) (r : ℕ) : List ℕ :=
  (w.take r).map Nat.succ ++ 0 :: (w.drop r).map Nat.succ

private lemma sub_pivot {α : Type*} {s p q : List α} {a : α} :
    s <+ p ++ a :: q ↔ s <+ p ++ q ∨
      ∃ u v, s = u++a::v ∧ u <+ p ∧ v <+ q := by
  constructor
  · intro h
    obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp h
    rcases List.sublist_cons_iff.mp hv with hv | ⟨v',rfl,hv'⟩
    · exact Or.inl (hu.append hv)
    · exact Or.inr ⟨u,v',rfl,hu,hv'⟩
  · rintro (h | ⟨u,v,rfl,hu,hv⟩)
    · exact h.trans ((List.Sublist.refl p).append (List.Sublist.cons _ (List.Sublist.refl q)))
    · exact hu.append (List.Sublist.cons_cons _ hv)

private lemma ins_take_drop (w : List ℕ) (r : ℕ) :
    (w.take r).map Nat.succ ++ (w.drop r).map Nat.succ = w.map Nat.succ := by
  rw [←List.map_append,List.take_append_drop]

private lemma ins_length (w : List ℕ) (r : ℕ) : (Ins w r).length = w.length+1 := by
  have h := congrArg List.length (List.take_append_drop r w)
  simp only [List.length_append] at h
  simp only [Ins,List.length_append,List.length_map,List.length_cons]
  omega

private lemma ins_zero_index {w : List ℕ} {r : ℕ} (h : r≤w.length) :
    (Ins w r).idxOf 0 = r := by
  rw [Ins,List.idxOf_append_of_notMem (by rw [List.mem_map]; simp),List.idxOf_cons_self]
  simp [h]

private lemma ins_filter (w : List ℕ) (r : ℕ) :
    (Ins w r).filter (fun a => decide (0<a)) = w.map Nat.succ := by
  have h (l : List ℕ) : (l.map Nat.succ).filter (fun a => decide (0<a)) = l.map Nat.succ := by
    apply List.filter_eq_self.mpr
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    simp
  simpa only [Ins,List.filter_append,List.filter_cons,Nat.lt_irrefl,decide_false,Bool.false_eq_true,if_false,h]
    using ins_take_drop w r

private lemma ins_inj {w v : List ℕ} {r s : ℕ} (hr : r≤w.length) (hs : s≤v.length)
    (eq : Ins w r = Ins v s) : w=v ∧ r=s := by
  constructor
  · apply (List.map_injective_iff.mpr Nat.succ_injective)
    rw [←ins_filter w r,←ins_filter v s,eq]
  · rw [←ins_zero_index hr,←ins_zero_index hs,eq]

private lemma ins_perm {n : ℕ} {w : List ℕ} (hp : IsPerm n w) (r : ℕ) :
    IsPerm (n+1) (Ins w r) := by
  have hperm : (Ins w r).Perm (0::w.map Nat.succ) := by
    simpa only [Ins,ins_take_drop] using
      (List.perm_middle : ((w.take r).map Nat.succ ++ 0 :: (w.drop r).map Nat.succ).Perm
        (0 :: ((w.take r).map Nat.succ ++ (w.drop r).map Nat.succ)))
  apply hperm.trans
  apply perm_of_bounds
  · have hn := hp.nodup_iff.mpr List.nodup_range
    exact List.nodup_cons.mpr ⟨by simp,hn.map Nat.succ_injective⟩
  · simp [perm_size hp]
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      have := (perm_mem hp).mp ha
      omega

private lemma split_min {n : ℕ} {w : List ℕ} (hp : IsPerm (n+1) w) :
    ∃ v r, IsPerm n v ∧ r≤v.length ∧ w=Ins v r := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ((perm_mem hp).mpr (by omega : 0 < n+1))
  have hn := hp.nodup_iff.mpr List.nodup_range
  have p0 : 0 ∉ p := fun h => List.disjoint_of_nodup_append hn h (by simp)
  have q0 : 0 ∉ q := (List.nodup_cons.mp hn.of_append_right).1
  let v := (p++q).map Nat.pred
  have back : v.map Nat.succ = p++q := by
    unfold v
    rw [List.map_map]
    conv_rhs => rw [←List.map_id (p++q)]
    apply List.map_congr_left
    intro a ha
    have e : a ≠ 0 := by
      intro e
      subst a
      exact (List.mem_append.mp ha).elim p0 q0
    exact Nat.succ_pred_eq_of_ne_zero e
  have vlen : v.length=n := by
    have e := perm_size hp
    simp [v] at *
    omega
  refine ⟨v,p.length,?_,by simp [v],?_⟩
  · refine perm_of_bounds ?_ vlen ?_
    · exact List.Nodup.of_map _ (back.symm ▸
        hn.sublist ((List.Sublist.refl p).append (List.Sublist.cons _ (List.Sublist.refl q))))
    · intro a ha
      have hm : a.succ ∈ p++q := back ▸ List.mem_map_of_mem ha
      have hm' : a.succ ∈ p++0::q :=
        ((List.Sublist.refl p).append (List.Sublist.cons _ (List.Sublist.refl q))).subset hm
      have := (perm_mem hp).mp hm'
      omega
  · simp only [Ins,List.map_take,List.map_drop,back,List.take_left,List.drop_left]

private def reversed {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := (permWord σ).reverse

private lemma reversed_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsPerm n (reversed σ) :=
  (List.reverse_perm (permWord σ)).trans (perm_word_perm σ)

private lemma reversed_inj {n : ℕ} : Function.Injective (@reversed n) :=
  List.reverse_injective.comp (perm_word_injective n)

private lemma reversed_surj {n : ℕ} {w : List ℕ} (hw : IsPerm n w) :
    ∃ σ : Equiv.Perm (Fin n), reversed σ = w := by
  obtain ⟨σ,hσ⟩ := perm_word_exists ((List.reverse_perm w).trans hw)
  exact ⟨σ,by simp [reversed,hσ]⟩


private def Pat (up : Bool) : ℕ → List ℕ → Prop
  | 0, [a,b] => if up then a<b else b<a
  | 0, _ => False
  | m+1, s => ∃ p x, s=p++[x] ∧ Pat up m p ∧ ∀ a∈p, x<a

private lemma pat_length {up : Bool} {m : ℕ} {s : List ℕ} (h : Pat up m s) :
    s.length = m+2 := by
  induction m generalizing s with
  | zero => rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c,s⟩⟩⟩ <;> simp_all [Pat]
  | succ m ih =>
    obtain ⟨p,x,rfl,h,_⟩ := h
    simp [ih h]
    omega

private lemma pat_snoc (up : Bool) (m : ℕ) (p : List ℕ) (x : ℕ) :
    Pat up (m+1) (p++[x]) ↔ Pat up m p ∧ ∀ a∈p, x<a := by
  constructor
  · rintro ⟨q,y,eq,h,hlt⟩
    obtain ⟨rfl,hxy⟩ := List.append_inj' eq (by simp)
    simpa using hxy ▸ (show Pat up m q ∧ ∀ a∈q, x<a from ⟨h, by simpa using hlt⟩)
  · rintro ⟨h,hlt⟩
    exact ⟨p,x,rfl,h,hlt⟩

private lemma pat_map (up : Bool) (m : ℕ) (s : List ℕ) :
    Pat up m (s.map Nat.succ) ↔ Pat up m s := by
  induction m generalizing s with
  | zero =>
    rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c,s⟩⟩⟩ <;> cases up <;> simp [Pat]
  | succ m ih =>
    induction s using List.reverseRecOn with
    | nil => simp [Pat]
    | append_singleton p x _ =>
      rw [List.map_append,List.map_singleton,pat_snoc,pat_snoc,ih]
      simp

private noncomputable def hits (up : Bool) (m : ℕ) (w : List ℕ) : Finset (List ℕ) :=
  open Classical in
  (w.sublistsLen (m+2)).toFinset.filter (Pat up m)

private lemma mem_hits {up : Bool} {m : ℕ} {s w : List ℕ} :
    s∈hits up m w ↔ s <+ w ∧ Pat up m s := by
  classical
  simp only [hits,Finset.mem_filter,List.mem_toFinset,List.mem_sublistsLen]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,pat_length h.2⟩,h.2⟩⟩

private noncomputable def count (up : Bool) (m : ℕ) (w : List ℕ) : ℕ := (hits up m w).card

private lemma count_mono (up : Bool) (m : ℕ) {u w : List ℕ} (h : u <+ w) :
    count up m u ≤ count up m w :=
  Finset.card_le_card fun _ hs => mem_hits.mpr ⟨(mem_hits.mp hs).1.trans h,(mem_hits.mp hs).2⟩

private lemma count_small (up : Bool) (m : ℕ) {w : List ℕ} (h : w.length < m+2) :
    count up m w = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have le := (mem_hits.mp hs).1.length_le
  rw [pat_length (mem_hits.mp hs).2] at le
  omega

private lemma succ_list_inj : Function.Injective (List.map Nat.succ) :=
  List.map_injective_iff.mpr Nat.succ_injective

private lemma hit_map (up : Bool) (m : ℕ) (w : List ℕ) :
    hits up m (w.map Nat.succ) = (hits up m w).image (List.map Nat.succ) := by
  ext s
  simp only [mem_hits,Finset.mem_image]
  constructor
  · rintro ⟨hs,hp⟩
    obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨t,mem_hits.mpr ⟨ht,(pat_map _ _ _).mp hp⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    have h := mem_hits.mp ht
    exact ⟨h.1.map _,(pat_map _ _ _).mpr h.2⟩

private lemma count_map (up : Bool) (m : ℕ) (w : List ℕ) :
    count up m (w.map Nat.succ) = count up m w := by
  unfold count
  rw [hit_map,Finset.card_image_of_injective _ succ_list_inj]

private def addZero (w : List ℕ) : List ℕ := w.map Nat.succ ++ [0]

private lemma addZero_inj : Function.Injective addZero := by
  intro s t h
  apply succ_list_inj
  exact List.append_inj_left' h rfl

private lemma hit_ins (up : Bool) (m : ℕ) (w : List ℕ) (r : ℕ) :
    hits up (m+1) (Ins w r) =
      (hits up (m+1) w).image (List.map Nat.succ) ∪
        (hits up m (w.take r)).image addZero := by
  ext s
  simp only [Finset.mem_union,mem_hits,Finset.mem_image,Ins,sub_pivot,ins_take_drop]
  constructor
  · rintro ⟨hs,hp⟩
    rcases hs with hs | ⟨u,v,huv,hu,hv⟩
    · left
      obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
      exact ⟨t,mem_hits.mpr ⟨ht,(pat_map _ _ _).mp hp⟩,rfl⟩
    · right
      obtain ⟨p,a,hpa,hpat,hlt⟩ := hp
      have h0 : 0 ∈ s := by rw [huv]; simp
      have ha : a=0 := by
        rw [hpa] at h0
        rcases List.mem_append.mp h0 with h | h
        · have := hlt 0 h
          omega
        · simpa [eq_comm] using h
      subst a
      have vnil : v=[] := by
        cases v with
        | nil => rfl
        | cons b v =>
          have h : 0 ∈ p := by
            have hd : (u++0::b::v).dropLast = p := by rw [←huv,hpa]; simp
            rw [←hd,List.dropLast_append_cons]
            exact List.mem_append_right _ (by simp)
          have := hlt 0 h
          omega
      subst v
      have e : u=p := List.append_inj_left' (huv.symm.trans hpa) rfl
      subst p
      obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hu
      exact ⟨t,mem_hits.mpr ⟨ht,(pat_map _ _ _).mp hpat⟩,huv⟩
  · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · have h := mem_hits.mp ht
      exact ⟨Or.inl (h.1.map _),(pat_map _ _ _).mpr h.2⟩
    · have h := mem_hits.mp ht
      refine ⟨Or.inr ⟨t.map Nat.succ,[],rfl,h.1.map _,List.nil_sublist _⟩,
        (pat_snoc ..).mpr ⟨(pat_map _ _ _).mpr h.2,?_⟩⟩
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      omega

private lemma count_ins (up : Bool) (m : ℕ) (w : List ℕ) (r : ℕ) :
    count up (m+1) (Ins w r) = count up (m+1) w + count up m (w.take r) := by
  unfold count
  rw [hit_ins,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ succ_list_inj,
    Finset.card_image_of_injective _ addZero_inj]
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp ht
  have h : 0 ∈ t.map Nat.succ := hu ▸ (show 0∈addZero u by simp [addZero])
  rw [List.mem_map] at h
  obtain ⟨x,_,hx⟩ := h
  omega

private lemma take_ins_short {w : List ℕ} {r j : ℕ} (hr : r≤w.length) (hj : j≤r) :
    (Ins w r).take j = (w.take j).map Nat.succ := by
  have h : j ≤ ((w.take r).map Nat.succ).length := by simpa [hr] using hj
  rw [Ins,List.take_append_of_le_length h,←List.map_take,List.take_take,min_eq_left hj]

private lemma take_ins_long {w : List ℕ} {r j : ℕ} (hr : r≤j) :
    (Ins w r).take (j+1) = Ins (w.take j) r := by
  have e : ((w.take r).map Nat.succ).length ≤ j := by simp; omega
  rw [Ins,List.take_append (show ((w.take r).map Nat.succ).length ≤ j+1 from e.trans (by omega))]
  rw [List.take_succ_cons]
  · rw [←List.map_take,List.length_map,List.length_take,List.take_drop,List.drop_take]
    simp [Ins,List.take_take,min_eq_left hr,Nat.sub_min_sub_right]
  · omega
