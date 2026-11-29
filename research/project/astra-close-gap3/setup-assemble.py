from pathlib import Path
d=Path(__file__).resolve().parent
z=(d.parent/'astra-green14-adjacent'/'assemble.py').read_text().replace('184','186').replace('183-p','185-p').replace('sy((1<<91)|(1<<92),0)','sy((1<<91)|(1<<94),(1<<92)|(1<<93))').replace('AdjacentWindow','GapThreeCenter').replace('H1.R1.H1.R1.H1.lean','H1.R1.H4.R1.H1.lean').replace('H1_R1_H1_R1.H1 := liftWindow','H1_R1_H4_R1.H1 := goalFromRoot')
z=z.replace("f'private theorem h{k} : Closed s{k} := checked rule{opt} 60 _ (by decide +kernel)\\n'", "f'private def h{k} : {{s : St // Closed s}} := ⟨s{k}, checked rule{opt} 70 _ (by decide +kernel)⟩\\n'")
a=z.index('# Own states are closed terms')
z=z[:a]+'''for k in set(proof) - set(results):
 proof[k]=re.sub(r'(?<= )h(\\d+)',lambda m:'h'+m[1]+'.2' if int(m[1]) in results else m[0],proof[k].replace(f'private theorem h{k}',f'private theorem TEMP{k}')).replace(f'private theorem TEMP{k}',f'private theorem h{k}')
joins=[re.sub(r' h(\\d+)\\n',lambda m:' h'+m[1]+('.2' if int(m[1]) in results else '')+'\\n',line) for line in joins]
'''+z[a:]
(d/'assemble.py').write_text(z)
