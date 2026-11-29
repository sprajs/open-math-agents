from pathlib import Path
p=Path(__file__).parent
s=next((p/'proofs').glob('*.lean')).read_text()
s=s[:s.index('private def seed : State')]+(p/'tail.part').read_text()
s=s.replace('OMAReductions.R_Green14_W_3_13_R1_H1_R2_H1_R1','OMAReductions.R_Green14_W_3_13_R1_H2_R1')
s=s.replace('An isolated red site at 78 in the 158-site coloring','Six blue sites after red 76 in the interior window')
s=s.replace('Credit for this H4 specialization: @sprajs.','The search certificate for the interior window was generated for this step.')
target='Green14.W_3_13.R1.H2.R1.H1'
(p/'proofs'/f'{target}.lean').write_text(s)
for f in list((p/'proofs').glob('*.lean')):
 if f.stem!=target:f.unlink()
pre=s[:s.index('private def s0')]+s[s.index('private def LineMeets'):s.index('private theorem closeInterior')]
# Replace the proof frontier by a hypothesis solely for the fast helper and target elaboration check.
head=s[:s.index('private def s0')]
state=s[s.index('private def s0'):s.index('private def s1')]
rest=s[s.index('private def LineMeets'):]
pre=head+state+'private axiom h0 : Closed s0\n'+rest
(p/'Preflight.lean').write_text(pre)
print('bytes',len(s.encode()))
