import OMAReductions.R_Green14_W_3_14_R1
import OMAReductions.R_Green14_W_3_14_R1_H1_R1
import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H1_R1
import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R2
import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R2_H2_R1
import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1
import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1
import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1
import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H4_R1
import OMAReductions.R_Green14_W_3_14_R1_H2_R1
import OMAReductions.R_Green14_W_3_14_R1_H2_R1_H3_R1
import OMAReductions.R_Green14_W_3_14_R1_H2_R1_H4_R1
import OMAReductions.R_Green14_W_3_14_R1_H3_R1

/-! Composition of the checked Green 14 reductions. -/

theorem green14Assembly
    (h1: OMA.R_Green14_W_3_14_R1_H1_R1_H1_R1.H1)
    (h2: OMA.R_Green14_W_3_14_R1_H1_R1_H1_R1.H2)
    (h3: OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2.H1)
    (h4: OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H2_R1.H1)
    (h5: OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H2_R1.H2)
    (h6: OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2.H3)
    (h7: OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1.H1)
    (h8: OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1.H2)
    (h9: OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H1)
    (h10: OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H2)
    (h11: OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H3)
    (h12: OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1.H1)
    (h13: OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1.H2)
    (h14: OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1.H1)
    (h15: OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1.H2)
    (h16: OMA.R_Green14_W_3_14_R1_H2_R1.H1)
    (h17: OMA.R_Green14_W_3_14_R1_H2_R1.H2)
    (h18: OMA.R_Green14_W_3_14_R1_H2_R1_H3_R1.H1)
    (h19: OMA.R_Green14_W_3_14_R1_H2_R1_H3_R1.H2)
    (h20: OMA.R_Green14_W_3_14_R1_H2_R1_H4_R1.H1)
    (h21: OMA.R_Green14_W_3_14_R1_H2_R1_H4_R1.H2)
    (h22: OMA.R_Green14_W_3_14_R1_H2_R1_H4_R1.H3)
    (h23: OMA.R_Green14_W_3_14_R1_H2_R1_H4_R1.H4)
    (h24: OMA.R_Green14_W_3_14_R1_H3_R1.H1)
    (h25: OMA.R_Green14_W_3_14_R1_H3_R1.H2)
    (h26: OMA.R_Green14_W_3_14_R1_H3_R1.H3)
    (h27: OMA.R_Green14_W_3_14_R1_H3_R1.H4) : type_of% @Green14.W_3_14 :=
  (OMA.R_Green14_W_3_14_R1.main (OMA.R_Green14_W_3_14_R1_H1_R1.main (OMA.R_Green14_W_3_14_R1_H1_R1_H1_R1.main h1 h2) (OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2.main h3 (OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H2_R1.main h4 h5) h6 (OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1.main h7 h8)) (OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.main h9 h10 h11 (OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1_H4_R1.main h12 h13)) (OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1.main h14 h15)) (OMA.R_Green14_W_3_14_R1_H2_R1.main h16 h17 (OMA.R_Green14_W_3_14_R1_H2_R1_H3_R1.main h18 h19) (OMA.R_Green14_W_3_14_R1_H2_R1_H4_R1.main h20 h21 h22 h23)) (OMA.R_Green14_W_3_14_R1_H3_R1.main h24 h25 h26 h27))

#print axioms green14Assembly
