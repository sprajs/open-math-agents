import Wagner

namespace AstraErdos23
open Finset SimpleGraph
open scoped Classical

def Adj11 (i j : Fin 11) : Prop := j=i+4 ∨ j=i+5 ∨ j=i+6 ∨ j=i+7
instance (i j : Fin 11) : Decidable (Adj11 i j) := by unfold Adj11; infer_instance
def fold11 (i j : Fin 11) : Fin 8 := ![0,0,1,2,2,3,4,5,5,6,7] (j-i)
private theorem fold11_ok : ∀ i j k : Fin 11, j ≠ i → k ≠ i → Adj11 j k →
    Adj8 (fold11 i j) (fold11 i k) := by decide +kernel

private def bit (p i : Fin 11) : ℕ := if p=i then 1 else 0
private def shape (p i : Fin 11) : ℕ := 2 + bit p (i-4) + bit p i + bit p (i+4)
-- Use natural-number subtraction after adding one whole period.
private def paint11 (p i : Fin 11) : Bool := decide ((i.val+22-p.val-3)%11 < 5)

private theorem cut11 : ∀ p : Fin 11, (∑ i,∑ j, shape p i * shape p j *
    (if Adj11 i j ∧ paint11 p i = paint11 p j then 1 else 0)) = 36 := by decide +kernel

private theorem profile (w : Fin 11 → ℕ) (total : (∑ i, w i) = 25)
    (lower : ∀ i : Fin 11, 9 ≤ ∑ j, if Adj11 i j then w j else 0) :
    ∃ p : Fin 11, ∀ i, w i = shape p i := by
  let d (i : Fin 11) := ∑ j, if Adj11 i j then w j else 0
  let e (i : Fin 11) := d i - 9
  have de (i) : d i = 9 + e i := by have hh : 9 ≤ d i := lower i; dsimp [e]; omega
  have regular : ∀ j : Fin 11, (∑ i : Fin 11, if Adj11 i j then 1 else (0:ℕ)) = 4 := by
    decide +kernel
  have sumD : (∑ i, d i) = 100 := calc
    _ = ∑ j, (∑ i : Fin 11, if Adj11 i j then 1 else (0:ℕ)) * w j := by
      dsimp [d]; rw [sum_comm]; simp only [sum_mul,ite_mul,one_mul,zero_mul]
    _ = _ := by simp_rw [regular]; rw [← mul_sum,total]; decide
  have sumE : (∑ i, e i) = 1 := by
    simp only [de,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sumD
    omega
  obtain ⟨p,hp⟩ : ∃ p, e p ≠ 0 := by
    by_contra! h; simp [h] at sumE
  have parts := sum_erase_add _ e (mem_univ p)
  rw [sumE] at parts
  have zero : (∑ i ∈ univ.erase p, e i) = 0 := by omega
  have hb (i) : e i = bit p i := by
    by_cases h : p=i
    · subst i; simp [bit]; omega
    · simpa [bit,h] using (sum_eq_zero_iff.mp zero i (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩))
  have cover : ∀ i j : Fin 11,
      (if Adj11 (i-4) j then 1 else (0:ℕ)) + (if Adj11 i j then 1 else 0) +
      (if Adj11 (i+4) j then 1 else 0) = 1 + (if i=j then 1 else 0) := by decide +kernel
  refine ⟨p,fun i => ?_⟩
  have deg3 : d (i-4) + d i + d (i+4) = 25 + w i := by
    dsimp only [d]
    rw [←sum_add_distrib,←sum_add_distrib]
    have terms (j) := congrArg (fun z : ℕ => z * w j) (cover i j)
    simp only [add_mul,ite_mul,one_mul,zero_mul] at terms
    simp_rw [terms]
    simp [total, sum_add_distrib]
  simp only [de,hb] at deg3
  unfold shape; omega

theorem andrasfai4_cut (G : SimpleGraph (Fin 25))
    (hard : ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
        g u+1=g v ∨ g v+1=g u)
    (mindeg : ∀ u, 9 ≤ G.degree u) (f : Fin 25 → Fin 11)
    (hom : ∀ u v, G.Adj u v → Adj11 (f u) (f v)) :
    ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u=c v then 1 else 0) ≤ (44:ℕ) := by
  classical
  by_cases hit : Function.Surjective f
  · let W : Finset (Fin 25) := univ
    let w (i : Fin 11) := (W.filter (fun u => f u = i)).card
    have hw : (∑ i, w i) = 25 := by
      simpa [W,w] using (weighted_sum W f (fun _ => 1)).symm
    have degw (i : Fin 11) : 9 ≤ ∑ j, if Adj11 i j then w j else 0 := by
      obtain ⟨u, rfl⟩ := hit i
      calc
        9 ≤ G.degree u := mindeg u
        _ ≤ (W.filter (fun v => Adj11 (f u) (f v))).card := by
          rw [← G.card_neighborFinset_eq_degree]; apply card_le_card
          intro v hv; exact mem_filter.mpr ⟨mem_univ _,hom _ _ ((G.mem_neighborFinset _ _).mp hv)⟩
        _ = ∑ j, if Adj11 (f u) j then w j else 0 := by
          rw [card_filter,weighted_sum W f (fun j => if Adj11 (f u) j then 1 else 0)]
          simp [w,mul_ite]
    obtain ⟨p, hp⟩ := profile w hw degw
    let charge (i j : Fin 11) : ℕ := if Adj11 i j ∧ paint11 p i = paint11 p j then 1 else 0
    refine ⟨fun u => paint11 p (f u),?_⟩
    calc
      _ ≤ ∑ u ∈ W, ∑ v ∈ W, charge (f u) (f v) := by
        apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
        by_cases h : G.Adj u v ∧ paint11 p (f u) = paint11 p (f v)
        · simp [charge,h,hom u v h.1]
        · simp [h]
      _ = ∑ i, ∑ j, w i * w j * charge i j := by
        rw [weighted_sum W f (fun i => ∑ v ∈ W, charge i (f v))]
        simp_rw [weighted_sum W f (charge _), mul_sum, mul_assoc]; rfl
      _ = 36 := by simp_rw [hp]; exact cut11 p
      _ ≤ 44 := by decide
  · obtain ⟨i,hi⟩ : ∃ i, ∀ u, f u ≠ i := by simpa [Function.Surjective] using hit
    exact wagner_cut G hard (fun u => fold11 i (f u))
      (fun u v h => fold11_ok i _ _ (hi _) (hi _) (hom u v h))
#print axioms andrasfai4_cut
end AstraErdos23
