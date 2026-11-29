from pathlib import Path

here = Path(__file__).parent
donor = 'Green14.W_3_14.R1.H2.R1.H4.R1.H4'
target = 'Green14.W_3_14.R1.H3.R1.H4'
src = Path(f'proofs/{donor}.lean').read_text()
src = src.replace('R_Green14_W_3_14_R1_H2_R1_H4_R1', 'R_Green14_W_3_14_R1_H3_R1')
src = src.replace('/-! A kernel', '''-- Certificate and verifier adapted from the equivalent case
-- Green14.W_3_14.R1.H2.R1.H4.R1.H4 (upstream PR #12569).
/-! A kernel''')
src = src.replace('private def fromBoard', (here / 'ordered.part').read_text() + 'private def fromBoard')
src = src.replace('verifyWith top gates initial 185 0 ≠ 0', '(verifyOrdered top initial 0 gates 185).isSome = true')
src = src.replace('verifyWith_sound top gates (actions_sound (sparseWord topInstructions) 172719)\n    185 initial 0 certified', 'verifyOrdered_sound top (actions_sound (sparseWord topInstructions) 172719)\n    initial 0 gates 185 certified')
(here / f'proofs/{target}.lean').write_text(src)
prefix = src[:src.index('set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate def g0')]
(here / 'Preflight.lean').write_text(prefix + 'end OMA.W314H4\n')
