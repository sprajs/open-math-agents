from pathlib import Path
import re
d=Path(__file__).resolve().parent
for name in ('Bench1','Bench8','Bench25','Full'):
 t=(d/(name+'A.lean')).read_text()
 pre,tail=t.split('private def s0 :=',1);tail='private def s0 :='+tail
 pattern=r'private def s(\d+) := (fromBits \w+ \w+)\nprivate theorem h\d+ : Closed s\d+ := certify (#\[.*?\]) #\[(.*?)\] \(by decide \+kernel\)\nprivate def c\d+ : .*?\n'
 states=[];thms=[]
 for m in re.finditer(pattern,tail):
  idx,state,tape,refs=m.groups()
  states.append(f'private def s{idx} := {state}\n')
  refs=','.join(f'⟨s{k[1:]},h{k[1:]}⟩' for k in refs.split(',') if k)
  thms.append(f'private theorem h{idx} : Closed s{idx} := certify {tape} #[{refs}] (by decide +kernel)\n')
 suffix=tail[m.end():].replace('c'+idx+'.property','h'+idx)
 t=pre+''.join(states)+'\n'+''.join(thms)+suffix
 (d/(name+'P.lean')).write_text(t)
