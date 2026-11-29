from pathlib import Path
p=Path(__file__).parent
s=(p/'Sound.lean').read_text()
s=s[:s.index('private lemma endpointForces')]+'''private lemma interiorForces (root : Closed (initialCase [75] [76,77,78,79,80,81])) :
    ∀ c : ℕ → Bool, c 75 = true →
    (∀ i, 75 < i → i < 82 → c i = false) → Goal 158 c := by
  intro c h75 gap
  by_contra hn
  apply root c hn
  apply clearFits
  · apply paintFits hn [75] initial (initialFits c)
    intro p hp
    have he : p = 75 := by simpa using hp
    subst p
    exact ⟨by decide,h75⟩
  · intro p hp red
    have bp : 75 < p ∧ p < 82 := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
      omega
    exact Bool.false_ne_true ((gap p bp.1 bp.2).symm.trans red.2)

private theorem proveTarget (root : Closed (initialCase [75] [76,77,78,79,80,81])) :
    OMA.R_Green14_W_3_13_R1_H2_R1.H1 := by
  intro c anchor gap
  let inside : ℕ → Bool := fun i => c (i+1)
  have h75 : inside 75 = true := anchor
  have hb (i : ℕ) (lo : 75 < i) (hi : i < 82) : inside i = false :=
    gap (i+1) (by omega) (by omega)
  obtain ⟨b,a,d,hd,hbound,hcolors⟩ := interiorForces root inside h75 hb
  refine ⟨b,a+1,d,by omega,hd,?_,?_⟩
  · change a + (if b then 2 else 12)*d < 158 at hbound
    omega
  · intro t ht
    simpa only [inside,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcolors t ht

end OMA.EndpointRed
'''
s=s.replace('# A red extension at the left endpoint','# Six interior blue sites after the red anchor')
s=s.replace('in the 159-site window with red sites 0 and 77 and blue sites 78 through 81.','in the 158-site window with red site 75 and blue sites 76 through 81.')
(p/'Sound.lean').write_text(s)
s=(p/'assemble.py').read_text().replace('N=159','N=158')
a=s.index('r=(1<<0)|(1<<77);a=(1<<N)-1');b=s.index("lib=C.CDLL",a)
s=s[:a]+'''r=1<<75;a=(1<<N)-1
for p in [75]:a=add(a,r,p)
for p in range(76,82):a&=~(1<<p)
root=split(0,r,a,'initialCase [75] [76,77,78,79,80,81]')
'''+s[b:]
s=s.replace('R_Green14_W_3_13_R1_H2_R1.H2','R_Green14_W_3_13_R1_H2_R1.H1').replace('Green14.W_3_13.R1.H2.R1.H2.lean','Green14.W_3_13.R1.H2.R1.H1.lean')
(p/'assemble.py').write_text(s)
