from board import clauses
for n in (201,206):
 fold=lambda x:min(x,n-1-x)
 single=lambda x:1<<fold((x+n-1)//3) if (x+n-1)%3==0 and (x+n-1)//3!=x else 0
 def pair(x,y):
  u,v=sorted([x,y]);d=v-u
  if d==0:return 0
  return sum(1<<fold(z) for z in set() ) | ((1<<fold(u-d)) if d<=u else 0) | ((1<<fold(v+d)) if v+d<n else 0) | ((1<<fold(u+d//2)) if d%2==0 else 0)
 k=(n+1)//2; tbl=[[0]*k for i in range(k)]
 for c in set(tuple(sorted(-i-1 for i in c)) for c in clauses(n) if c[0]<0):
  for x in c:
   for y in c:
    if x!=y or len(c)<3:
     for z in set(c)-{x,y}:tbl[x][y]|=1<<z
 diff=[]
 for x in range(k):
  for y in range(k):
   m=n-1-y
   v=pair(x,y)|pair(x,m)|((single(x)|single(m)|((1<<x)-1 if 2*x+1==n else 0)) if x==y else 0)
   if v!=tbl[x][y]:diff.append((x,y,(v^tbl[x][y]).bit_count(),(tbl[x][y]&~v).bit_count()))
 print(n,len(diff),diff[:6],sum(x[-1] for x in diff))
