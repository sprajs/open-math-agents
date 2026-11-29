import OMAReductions.R_Green14_W_3_13_R1_H1_R2_H1_R1
import OMAReductions.R_Green14_W_3_13_R1_H2_R1

namespace GreenW13Assembly

open OMA

theorem ofLeaves
    (h111 : R_Green14_W_3_13_R1_H1_R2_H1_R1.H1)
    (h112 : R_Green14_W_3_13_R1_H1_R2_H1_R1.H2)
    (h113 : R_Green14_W_3_13_R1_H1_R2_H1_R1.H3)
    (h114 : R_Green14_W_3_13_R1_H1_R2_H1_R1.H4)
    (h12 : R_Green14_W_3_13_R1_H1_R2.H2)
    (h21 : R_Green14_W_3_13_R1_H2_R1.H1)
    (h22 : R_Green14_W_3_13_R1_H2_R1.H2)
    (h23 : R_Green14_W_3_13_R1_H2_R1.H3)
    (h24 : R_Green14_W_3_13_R1_H2_R1.H4)
    (h3 : R_Green14_W_3_13_R1.H3) : type_of% @Green14.W_3_13 :=
  R_Green14_W_3_13_R1.main
    (R_Green14_W_3_13_R1_H1_R2.main
      (R_Green14_W_3_13_R1_H1_R2_H1_R1.main h111 h112 h113 h114) h12)
    (R_Green14_W_3_13_R1_H2_R1.main h21 h22 h23 h24)
    h3

end GreenW13Assembly

#print axioms GreenW13Assembly.ofLeaves
