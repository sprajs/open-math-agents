from board import clauses
def table(n):
 k=(n+1)//2; tab=[[0]*k for _ in range(k)]
 for c in set(tuple(sorted(-i-1 for i in c)) for c in clauses(n) if c[0]<0):
  for x in c:
   for y in c:
    if x!=y or len(c)<3:
     for z in set(c)-{x,y}:tab[x][y]|=1<<z
 return tab
def encode(n):
 k=(n+1)//2; tab=table(n); steps=[k-1,k+1,k-2,k+2,2*k-1,2*k+1,k,1]
 rows=[]
 for rx in range(k):
  bits=sum(t<<(k*y) for y,t in enumerate(tab[rx])); out=[]
  while bits:
   best=0;ret=None
   for j,step in enumerate(steps):
    m=bits;lng=0
    while m:
     lng+=1; val=m; m &= m>>step
    p=(val&-val).bit_length()-1
    if lng>best: best=lng;ret=(p,j)
   p,j=ret
   out.append((p,j,best))
   bits ^= sum(1<<(p+i*steps[j]) for i in range(best))
  rows.append(out)
 return rows
if __name__=='__main__':
 for n in (201,206):
  r=encode(n);print(n,sum(map(len,r)),max(map(len,r)),sum(z==1 for row in r for x,y,z in row),flush=True)
