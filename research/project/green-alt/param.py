import re
from pathlib import Path
a=Path(__file__).resolve().parent
s=(a/'Alt.lean').read_text()
pattern=r'(set_option maxRecDepth [^\n]+ in\nset_option maxHeartbeats [^\n]+ in\n)private theorem ((?:rowsOk|checks|valid)\d+) (.*?) := by\n.*?(?=\n(?:private def|set_option|end OMA))'
binds=[]
def convert(m):
 name=m[2]; args,ty=m[3].split(' : ',1) if False else m[3].rsplit(') : ',1)
 binds.append(f'({name} : ∀ {args}), {ty})')
 return ''
s,n=re.subn(pattern,convert,s,flags=re.S);assert n==6
s=s.replace('theorem OMA.solution :','example\n    '+'\n    '.join(binds)+' :')
(a/'Param.lean').write_text(s)
