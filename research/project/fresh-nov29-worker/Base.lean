import OMAStatements.S_oeis_a223732

namespace Proof223732
open OMA.S_oeis_a223732

private lemma excluded {n : ℕ} (hn : n % 4 = 0 ∨ n % 8 = 7) : reps n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y,z⟩ ⟨hx,hxy,hyz,hs,hg⟩
  rcases hn with hn | hn
  · have residues : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=0 →
        a.val%2=0 ∧ b.val%2=0 ∧ c.val%2=0 := by decide +kernel
    have eqn : (x%4)^2+(y%4)^2+(z%4)^2 ≡ n [MOD 4] := by
      rw [Nat.ModEq, ← hs]
      simp [Nat.add_mod, Nat.pow_mod]
    change ((x%4)^2+(y%4)^2+(z%4)^2)%4 = n%4 at eqn
    rw [hn] at eqn
    have ev := residues ⟨x%4, Nat.mod_lt _ (by decide)⟩
      ⟨y%4, Nat.mod_lt _ (by decide)⟩ ⟨z%4,Nat.mod_lt _ (by decide)⟩ eqn
    have dx : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using ev.1)
    have dy : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by simpa using ev.2.1)
    have dz : 2 ∣ z := Nat.dvd_of_mod_eq_zero (by simpa using ev.2.2)
    have hdiv : 2 ∣ 1 := by rw [← hg]; exact Nat.dvd_gcd dx (Nat.dvd_gcd dy dz)
    norm_num at hdiv
  · have residues : ∀ a b c : Fin 8, (a.val^2+b.val^2+c.val^2)%8 ≠ 7 := by decide +kernel
    apply residues ⟨x%8,Nat.mod_lt _ (by decide)⟩
      ⟨y%8,Nat.mod_lt _ (by decide)⟩ ⟨z%8,Nat.mod_lt _ (by decide)⟩
    change ((x%8)^2+(y%8)^2+(z%8)^2)%8=7
    simpa [Nat.add_mod, Nat.pow_mod, ← hs] using hn

private theorem at793 : IsTerm 793 := by
  refine ⟨by decide, Set.encard_eq_one.mpr ⟨(6,9,26), ?_⟩⟩
  ext t
  rcases t with ⟨x,y,z⟩
  constructor
  · rintro ⟨hx,hxy,hyz,he,hg⟩
    have xb : x < 17 := by nlinarith [Nat.pow_le_pow_left hxy 2, Nat.pow_le_pow_left hyz 2]
    have yb : y < 20 := by nlinarith [Nat.pow_le_pow_left hyz 2]
    have zb : z < 29 := by nlinarith
    have finite : ∀ (x : Fin 17) (y : Fin 20) (z : Fin 29), 0 < x.val → x.val ≤ y.val → y.val ≤ z.val →
        x.val^2+y.val^2+z.val^2=793 → Nat.gcd x.val (Nat.gcd y.val z.val)=1 →
        x.val=6 ∧ y.val=9 ∧ z.val=26 := by
      intro x
      fin_cases x <;> decide +kernel
    obtain ⟨rfl,rfl,rfl⟩ := finite ⟨x,xb⟩ ⟨y,yb⟩ ⟨z,zb⟩ hx hxy hyz he hg
    rfl
  · intro ht
    have ht' : (x,y,z) = (6,9,26) := ht
    cases ht'
    norm_num [reps]

end Proof223732
