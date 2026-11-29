from pathlib import Path
d=Path(__file__).resolve().parent
p=d.parent
s=(p/'Sound.lean').read_text()
s=s.replace('# Two blue sites between red sites 91 and 94','# Two blue sites between red sites 92 and 95').replace('# Adjacent red sites at 91 and 94','# Two blue sites between red sites 92 and 95')
s=s.replace('the symmetric window of positions','the full window of positions')
a=s.index('private lemma goalFromRoot')
tail=s[a:]
for x,y in [(2**91+2**94,2**92+2**95),(2**92+2**93,2**93+2**94)]:tail=tail.replace(hex(x),hex(y))
tail=tail.replace('91','92').replace('94','95').replace('H4_R1.H1','H4_R1.H2')
s=s[:a]+tail
(d/'Sound.lean').write_text(s)
z=(p/'assemble.py').read_text().replace('sy((1<<91)|(1<<94),(1<<92)|(1<<93))','sy((1<<92)|(1<<95),(1<<93)|(1<<94))').replace('H4.R1.H1.lean','H4.R1.H2.lean').replace('H4_R1.H1 :=','H4_R1.H2 :=')
z=z.replace("base=(d/'Sound.lean').read_text()", "base=(d/'Sound.lean').read_text()")
(d/'assemble.py').write_text(z)
