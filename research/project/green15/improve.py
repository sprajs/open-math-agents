from pathlib import Path
p=Path('tree.py').read_text()
p=p.replace('def rec(r,b,d):', '''mode=int(sys.argv[2])
order=sorted(range(k),key=lambda x:(-tables[x][x].bit_count(),-sum(t.bit_count() for t in tables[x])))
def rec(r,b,d):''').replace('best=1000;iBest=None','best=1000;iBest=None; tied=[]').replace('if not z: break','tied=[(i,av)]\n   if not z: break\n  elif z==best and z>1 and len(tied)<mode: tied.append((i,av))').replace('cert.append(iBest)','''if best>1 and len(tied)>1:
  impact={}
  def rank(pair):
   v=pair[1]; s=0
   while v:
    m=v&-v; v-=m;x=m.bit_length()-1
    if x not in impact:impact[x]=(add(r,x)&~b).bit_count()
    s+=impact[x]
   return s
  iBest,opts=max(tied,key=rank)
 cert.append(iBest)''').replace("str(n)+'.tree'","str(n)+'-'+str(mode)+'.tree'")
Path('tree2.py').write_text(p)
