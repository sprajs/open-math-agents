import re
from pathlib import Path
src=Path('.oma/astra-green13/Full.lean').read_text()
def number(name):return int(re.search(r'private def '+name+r'[^:]*:.*?0x([0-9a-f]+)',src,re.S)[1],16)
conv=number('convolution');slots=number('slots');mask=number('mask158');slotL=number('slotIndex')
def f(a,r):
 av=sum(1<<(5*i) for i in range(158) if a>>i&1);red=sum(1<<(5*i) for i in range(158) if r>>i&1)
 hi=slots<<4; fm=slots*31; rh=hi-((hi-((red*conv)&fm))&hi);v=hi-((av*conv)&fm)
 for i in range(14):
  hits=mask&(hi-rh)&v
  if hits:break
  v+=slots
 return (slotL>>(12*((hits^(hits-1))%2099)))%4096
def g(a,r):
 c=[]
 for d in range(1,14):
  for s in range(158-12*d):
   b=sum(1<<(s+t*d) for t in range(13))
   if not b&r:c.append(((b&a).bit_count(),(d-1)*161+s+12*d))
 return min(c)
for s in re.finditer('fromBits (0x[0-9a-f]+) (0x[0-9a-f]+)',src):
 r,a=[int(x,16) for x in s.groups()]
 if r.bit_count()==1:continue
 print(f(a,r),g(a,r)); 
 if s.start()>31000:break
