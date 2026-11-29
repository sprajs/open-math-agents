from pathlib import Path
import re
here=Path(__file__).resolve().parent
src=(here/'GeometryPacked.lean').read_text()
for n,k,tr,mu in [(201,101,79,676),(206,103,85,703)]:
 for key,sz,target in [('valid',mu,f'validMove {n} (moves{n} i)'),('rowsOk',k,f'checkedRow {n} board{n} i'),('checks',tr,f'trialCheck board{n} get{n} (trial{n} i)')]:
  pattern=rf'set_option maxRecDepth \d+ in\nset_option maxHeartbeats \d+ in\nprivate theorem {key}{n} .*?(?=\n(?:private def|set_option|end OMA))'
  block=re.search(pattern,src,re.S)
  assert block
  prefix=''
  if key=='valid':
   # Keep proven parent predicate isolated in small checks, and partition the integer index.
   continue
  if key=='rowsOk':
   args=f'(x : Nat) (hx : x < board{n}.width) : {target.replace(" i"," x")} = true := by\n  change x < {k} at hx\n  lift x to Fin {k} using hx\n  fin_cases x\n'
  else:
   args=f'(i : Fin {sz}) : {target} = true := by\n  fin_cases i\n'
  for i in range(sz):
   tt=target.replace(' i)',f' {i})').removesuffix(' i')+(f' {i}' if target.endswith(' i') else '')
   prefix+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 200000000 in\nprivate theorem {key}{n}Entry{i} : {tt} = true := by decide +kernel\n'
  src=src[:block.start()]+prefix+f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 200000000 in\nprivate theorem {key}{n} '+args+''.join(f'  · exact {key}{n}Entry{i}\n' for i in range(sz))+src[block.end():]
(here/'GeometryChunks.lean').write_text(src)
