from pathlib import Path
import re
from math import ceil
here=Path(__file__).resolve().parent
src=(here/'UnitsProof.lean').read_text()
def chooser(var,arr):
 def go(lo,hi):
  if lo+1==hi:return arr[lo]
  mid=(lo+hi)//2
  return f'(if {var} < {mid} then {go(lo,mid)} else {go(mid,hi)})'
 return go(0,len(arr))
def pack(name,arr,bits,size):
 blobs=[sum(v << (bits*j) for j,v in enumerate(arr[pos:pos+size])) for pos in range(0,len(arr),size)]
 assert all(v.bit_length()<=bits for v in arr)
 consts=''.join(f'private def {name}C{i} : Nat := {hex(c)}\n' for i,c in enumerate(blobs))
 page=chooser('j',[f'{name}C{i}' for i in range(len(blobs))])
 return consts+f'private def {name}Page (j : Nat) : Nat := {page}\nprivate def {name} (i : Nat) : Nat := (({name}Page (i/{size})) >>> ({bits}*(i%{size}))) % (1 <<< {bits})\n'
for n in (201,206):
 for key,bs in [('moves',16),('words',1)]:
  name=f'{key}{n}'
  m=re.search('private def '+name+r' \(i : Nat\) : Nat :=\n  (.*?)\n',src)
  vals=[int(a,16) for a in re.findall(r'0x[0-9a-f]+',m[1])]
  if key=='words':
   ids=[int(a) for line in (here/f'{n}-units.txt').read_text().splitlines() if not line.startswith('END') for a in line.split()[2:]]
   out=pack(f'digit{n}',ids,10,512)
  else: out=pack(name,vals,116,bs)
  src=src[:m.start()]+out+src[m.end():]
 src=re.sub(fr'private def index{n} \(p : Nat\) := .*?\n',f'private def index{n} (p : Nat) := digit{n} p % '+('676' if n==201 else '703')+'\n',src)
 # compute actual modulus from original
 actual=re.search(fr'private def index{n} \(p : Nat\) := .* % (\d+)\n',(here/'UnitsProof.lean').read_text())[1]
 src=re.sub(fr'(private def index{n} \(p : Nat\) := digit{n} p % )\d+',lambda m:m[1]+actual,src)
 # allocate packed row routines once in the environment, so variable lookup operates only on closed names
 pat=fr'private def rows{n} \(x : Nat\) := (.*?)\n'
 m=re.search(pat,src)
 defs=[]
 def row(m):
  i=len(defs)
  defs.append(f'private def geomRow{n}Nr{i} : Nat := {m[0]}\n')
  return f'geomRow{n}Nr{i}'
 body=re.sub(r'stripes \d+ \d+ 0x[0-9a-f]+',row,m[1])
 src=src[:m.start()]+''.join(defs)+f'private def rows{n} (x : Nat) := '+body+'\n'+src[m.end():]
(here/'GeometryPacked.lean').write_text(src)
