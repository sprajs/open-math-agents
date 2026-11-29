from pathlib import Path
parent='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3'
rid=parent+'.R1'
ns='OMA.R_'+rid.replace('.','_')
target='OMA.R_'+parent.rsplit('.',1)[0].replace('.','_')+'.H3'
src=Path('.oma/new-unitary/FermatLevels.lean').read_text()
body=src[src.index('namespace UnitaryFermatLevels'):].replace('#print axioms excluded_levels\n','')
out=[f'import OMAReductions.R_{parent.rsplit(".",1)[0].replace(".","_")}', '',
'/-! Extend the known Fermat-level obstructions for the sole repeated odd prime 3.',
'All levels 21 through 32 except 24 are excluded by explicit prime-factor chains.',
'The remaining exponent tail splits into levels 20, 24 and exponents divisible by 2^33.',
'Force and square lemmas follow @adammcarter’s reduction; Fermat factors follow',
'the Keller factor table as recorded in oeis-a000215.R2. -/','',
f'namespace {ns}',body]
for i,condition in [(1,'padicValNat 2 n % 2^21 = 2^20'),(2,'padicValNat 2 n % 2^25 = 2^24'),(3,'2^33 ∣ padicValNat 2 n')]:
 out += [f'def H{i} : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →',
 '    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →',
 f'    n.factorization 3 = 5 → {condition} → padicValNat 2 n ≤ A','']
out += [f'theorem main : H1 → H2 → H3 → {target} := by',
'  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩',
'  refine ⟨max A1 (max A2 A3), fun n h hiff he hd => ?_⟩',
'  have hn0 : n ≠ 0 := h.2.ne\'',
'  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by',
'    intro r hr hr2 hr3',
'    have prime := Nat.prime_of_mem_primeFactors hr',
'    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)',
'    have upper : ¬ 2 ≤ n.factorization r := fun htwo =>',
'      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)',
'    omega',
'  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr',
'    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩',
'  obtain ⟨hP, balance⟩ :=',
'    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h three (by decide) simple',
'  rw [he, Nat.factorization_def n Nat.prime_two] at balance',
'  have blocked := UnitaryFermatLevels.excluded_levels hP balance',
'  let m := padicValNat 2 n',
'  change 1048576 ∣ m at hd',
'  have c20 : m % 1048576 = 0 := Nat.mod_eq_zero_of_dvd hd',
'  by_cases l20 : m % 2097152 = 1048576',
'  · have bound := h1 n h hiff he (by change m % 2097152 = 1048576; exact l20)',
'    exact bound.trans (le_max_left _ _)',
'  have c21 : m % 2097152 = 0 := by omega']
for k in [21,22,23]:
 out += [f'  have c{k+1} : m % {2**(k+1)} = 0 := by',
 f'    have excluded := blocked {k} (by decide)',
 '    change m % _ ≠ _ at excluded',
 '    norm_num at excluded',
 '    omega']
out += ['  by_cases l24 : m % 33554432 = 16777216',
'  · have bound := h2 n h hiff he (by change m % 33554432 = 16777216; exact l24)',
'    exact bound.trans ((le_max_left _ _).trans (le_max_right _ _))',
'  have c25 : m % 33554432 = 0 := by omega']
for k in range(25,33):
 out += [f'  have c{k+1} : m % {2**(k+1)} = 0 := by',
 f'    have excluded := blocked {k} (by decide)',
 '    change m % _ ≠ _ at excluded',
 '    norm_num at excluded',
 '    omega']
out += ['  have bound := h3 n h hiff he (Nat.dvd_of_mod_eq_zero c33)',
'  exact bound.trans ((le_max_right _ _).trans (le_max_right _ _))',
f'end {ns}']
path=Path('reductions/'+rid+'.lean')
path.write_text('\n'.join(out)+'\n')
print(path)
