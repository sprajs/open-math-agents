from pathlib import Path
import re,subprocess
d=Path(__file__).resolve().parent;b=d.parent;m=b/'multi'
for p in [102,104]: (d/f'p{p}.tree').symlink_to(m/f'o{p}.tree') if not (d/f'p{p}.tree').is_symlink() else None
for part in ['data','tools','reductions']:
 q=d/'check'/part
 if not q.is_symlink():q.symlink_to(b/'check'/part)
z=(m/'sym.cpp').read_text()
insert='''else if(policy>=60){int t=policy-60;int center=48+12*(t%9);int a1=(t/9%2)?12:6;int a2=(t/18%2)?32:20;int dist=abs(q-center);score=dist<=a1?3:dist<=a2?2:dist<=48?1:0;}'''
z=z.replace('if(score>high)',insert+'\n if(score>high)')
(d/'sym.cpp').write_text(z);subprocess.run(['g++','-O3','-march=native','-shared','-fPIC',d/'sym.cpp','-o',d/'sym.so'],check=True)
s=(m/'base.lean').read_text()
a=s.index('private def pick ');e=s.index('-- Once a progression',a)
s=s[:a]+'''private structure Rule where
  inner : Nat
  middle : Nat
  outer : Nat

private def pick (mask : Rule) (xs : Nat) :=
  let first := Nat.land mask.inner xs
  let second := Nat.land mask.middle xs
  let third := Nat.land mask.outer xs
  index (if Nat.beq first 0 then
    (if Nat.beq second 0 then (if Nat.beq third 0 then xs else third) else second)
    else first)

'''+s[e:]
s=s.replace('(mask : Nat) : Nat → St → Nat → Bool','(mask : Rule) : Nat → St → Nat → Bool').replace('(mask fuel : Nat)','(mask : Rule) (fuel : Nat)')
(d/'base.lean').write_text(s)
s=(b/'assemble.py').read_text()
s=s.replace('[1,25,27,28,29,30,31,43,44,45,46,47,48,49,50]','[1,27,28,29,44,46]+[60+k+9*j for k in [2,3,4,5,6] for j in range(4)]')
a=s.index(' mask=0 if mode');e=s.index("s+=''.join(decl)",a)
s=s[:a]+''' if mode<60:
  mask=0 if mode==1 else sum(1<<(5*x) for x in range(N) if abs(x-(mode-(20 if mode<37 else 37))*12)<=(26 if mode<37 else 14))
  masks=[mask,0,0]
 else:
  t=mode-60;center=48+12*(t%9)
  masks=[sum(1<<(5*x) for x in range(N) if abs(x-center)<=w) for w in [(12 if t//9%2 else 6),(32 if t//18%2 else 20),48]]
 s+=f'private def r{mode} : Rule := ⟨'+', '.join(map(hex,masks))+'⟩\\n'
'''+s[e:]
s=s.replace("s+=f'private theorem v{k} : check r{m} 70 s{k} = true := by decide +kernel\\n'", "s+=f'private def v{k} : {{s : St // Closed s}} := ⟨s{k}, checked r{m} 70 _ (by decide +kernel)⟩\\n'")
s=s.replace("f'(checked _ _ _ v{k})'","f'v{k}.2'")
(d/'assemble.py').write_text(s)
