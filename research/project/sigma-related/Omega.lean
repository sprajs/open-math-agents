import OMAReductions.R_Erdos205_erdos_205_variants_odd_counterexamples_R1

/-! Prime factors with multiplicity form a sublist under divisibility. -/

theorem OMA.solution : OMA.R_Erdos205_erdos_205_variants_odd_counterexamples_R1.H2 := by
  intro a b hb hab
  exact (Nat.primeFactorsList_sublist_of_dvd hab hb).length_le
