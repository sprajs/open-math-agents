from pathlib import Path
h=Path(__file__).parent
s=(h/'Full.lean').read_text().replace('import OMAStatements.S_oeis_a223732','import OMAReductions.R_oeis_a223732_R1')
s=s[:s.index('#print axioms')]+'''theorem OMA.solution : OMA.R_oeis_a223732_R1.H1 :=
  ⟨Proof223732.at793, fun n hlo hhi => Proof223732.notTerm hlo hhi⟩
'''
(h/'proofs/oeis-a223732.R1.H1.lean').write_text(s)
