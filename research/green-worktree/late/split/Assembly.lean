import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1

/-! Composition of the five fixed-position cases into the full 185-site leaf. -/
namespace OMA

theorem lateFirstRedFromFive
    (at101 : R_Green14_W_3_14_R1_H1_R1_H3_R1.H3)
    (at102 : R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1.H1)
    (at103 : R_Green14_W_3_14_R1_H1_R1_H3_R1.H1)
    (at104 : R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1.H2)
    (at105 : R_Green14_W_3_14_R1_H1_R1_H3_R1.H2) :
    R_Green14_W_3_14_R1_H1_R1.H3 :=
  R_Green14_W_3_14_R1_H1_R1_H3_R1.main at103 at105 at101
    (R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1.main at102 at104)

#print axioms lateFirstRedFromFive
end OMA
