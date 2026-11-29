from pathlib import Path
from math import isqrt
N=1000000
s=bytearray(b'\1')*(N+1);s[:2]=b'\0\0'
for p in range(2,isqrt(N)+1):
 if s[p]:s[p*p:N+1:p]=b'\0'*((N-p*p)//p+1)
primes=[p for p in range(N+1) if s[p]]
import sys
sys.set_int_max_str_digits(20000)
values=[]
for n in range(7,1000,6):
 if n%5==0:continue
 text=''.join(map(str,range(n,0,-1)))+''.join(map(str,range(1,n+1)))
 a=int(text)
 d=next((p for p in primes if a%p==0),None)
 values.append((n,d))
print('missing',[n for n,d in values if d is None],flush=True)
print('max divisor',max(d or 0 for n,d in values),flush=True)
Path('.oma/fresh-nov29-worker/factors.txt').write_text(repr(values))
