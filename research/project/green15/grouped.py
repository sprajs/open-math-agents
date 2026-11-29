from pathlib import Path
import re
def split_defs(text):
 out=[]
 for line in text.splitlines():
  match=re.match(r'private def (\w+) \(([ix]) : Nat\)(.*?) := (.*)$',line)
  if not match:out.append(line);continue
  name,arg,typ,body=match.groups()
  if not body:out.append(line);continue
  def build(expr,d):
   if d==0 or not expr.startswith('(if '):return expr
   m=re.match(r'\(if ([ix]\s*<\s*\d+) then ',expr)
   if not m:return expr
   start=m.end();i=start;level=0
   while i<len(expr):
    if not level and expr.startswith(' else ',i):break
    level+=(expr[i]=='(')-(expr[i]==')')
    i+=1
   if i==len(expr):raise ValueError(name)
   options=[build(expr[start:i],d-1),build(expr[i+6:-1],d-1)]
   for j,x in enumerate(options):
    if len(x)>250 or x.count('if ')>2:
     sub=name+'g'+str(len(out))
     out.append(f'private def {sub} ({arg} : Nat){typ} := {x}')
     options[j]=f'{sub} {arg}'
   return '(if '+m[1]+' then '+options[0]+' else '+options[1]+')'
  if body.count('(if ')>12:
   body=build(body,6)
   out.append(f'private def {name} ({arg} : Nat){typ} := {body}')
  else:out.append(line)
 return '\n'.join(out)+'\n'
def apply(src,dest):
 s=Path(src).read_text().replace(':=\n  (if',':= (if')
 Path(dest).write_text(split_defs(s))
if __name__=='__main__':
 apply('VBench.lean','VGrouped.lean')
 apply('Measure.lean','MGrouped.lean')
