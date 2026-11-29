from pathlib import Path
import re
d=Path(__file__).resolve().parent
for name in ('Bench1','Bench8','Bench25','Full'):
 t=(d/(name+'.lean')).read_text()
 t=re.sub(r'private def c(\d+) : \{s : State // Closed s\} :=\n  ⟨(fromBits \w+ \w+), (certify .*?)⟩',lambda m: f'private def s{m[1]} := {m[2]}\nprivate theorem h{m[1]} : Closed s{m[1]} := {m[3]}\nprivate def c{m[1]} : {{s : State // Closed s}} := ⟨s{m[1]},h{m[1]}⟩',t)
 (d/(name+'A.lean')).write_text(t)
