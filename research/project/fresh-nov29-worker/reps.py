from math import gcd,isqrt
from collections import defaultdict
from pathlib import Path
reps=defaultdict(list)
for x in range(1,55):
 for y in range(x,55):
  for z in range(y,55):
   n=x*x+y*y+z*z
   if n<=3000 and gcd(x,gcd(y,z))==1:reps[n].append((x,y,z))
zero=[n for n in range(794,3001) if not reps[n]]
print('zero',len(zero),'exceptional',[n for n in zero if n%4 and n%8!=7]);print('ones',[n for n in range(794,3001) if len(reps[n])==1]);print('793',reps[793])
Path('.oma/fresh-nov29-worker/reps.txt').write_text(repr(dict(reps)))
