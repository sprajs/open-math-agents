from pathlib import Path
import struct,ctypes as C,re,sys,concurrent.futures,json
from functools import cache
d=Path(__file__).resolve().parent
N=185
cap=int(sys.argv[2]) if len(sys.argv)>2 else 2700
case=int(sys.argv[1]); positions={1:[103],2:[105],3:[101],4:[102,104],0:[-101]}[case]
target='Green14.W_3_14.R1.H1.R1.H3'+(f'.R1.H{case}' if case else '')
mod='OMA.R_Green14_W_3_14_R1_H1_R1'+(f'_H3_R1.H{case}' if case else '.H3')
roots={};decl=[];joins=[];jobs=[]
@cache
def block(p,q):
 if p==q:return 0
 return sum(1<<i for i in set([2*p-q,2*q-p]+([(p+q)//2] if (p+q)%2==0 else [])) if 0<=i<N)
def add(a,r,p):
 while r:
  v=r&-r;r-=v;a&=~block(v.bit_length()-1,p)
 return a
def new(expr):
 k=len(decl);decl.append(f'private def s{k} := {expr}\n');return k
def split(raw,i,r,a,expr):
 n,p,kind=struct.unpack_from('=ihh',raw,8*i);k=new(expr)
 if n<=cap:
  jobs.append((k,r,a,n));return k
 l=split(raw,i+1,r|1<<p,add(a,r,p),f'left s{k} {p}')
 if kind==2:
  j=struct.unpack_from('=i',raw,8*(i+1))[0]
  h=split(raw,i+1+j,r,a&~(1<<p),f'right s{k} {p}')
 else:
  h=new(f'right s{k} {p}');jobs.append((h,r,a&~(1<<p),1))
 joins.append((k,p,l,h));return k
for p in positions:
 r=(1<<91)|((1<<p) if p>0 else 0);a=(1<<N)-1
 rs=[91,p] if p>0 else [91];bs=list(range(92,abs(p)))
 for x in rs:a=add(a,r,x)
 for x in bs:a &= ~(1<<x)
 roots[p]=split((d/f'p{p}.tree').read_bytes(),0,r,a,f'initialCase {rs} {bs}')
lib=C.CDLL(str(d/'sym.so'));lib.init();U=C.c_uint64
lib.solve.argtypes=[C.c_int,C.c_int,C.c_int,C.POINTER(U),C.POINTER(U)]
def arr(x):return (U*3)(*[x>>(64*i)&(2**64-1) for i in range(3)])
def choose(job):
 k,r,a,n=job;best=n*40+2000;choice=0
 for mode in [1,27,28,29,44,46]+[60+k+9*j for k in [2,3,4,5,6] for j in range(4)]:
  v=lib.solve(mode,14,best,arr(r),arr(a))
  if 0<v<best:best=v;choice=mode
  if best<=1:break
 assert choice,job
 return k,choice,best
with concurrent.futures.ThreadPoolExecutor(int(sys.argv[3]) if len(sys.argv)>3 else 3) as ex:stats=list(ex.map(choose,jobs))
s=(d/'base.lean').read_text()
if not case:s=s.replace('import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1','import OMAReductions.R_Green14_W_3_14_R1_H1_R1')
for mode in sorted({m for _,m,n in stats}):
 if mode<60:
  mask=0 if mode==1 else sum(1<<(5*x) for x in range(N) if abs(x-(mode-(20 if mode<37 else 37))*12)<=(26 if mode<37 else 14))
  masks=[mask,0,0]
 else:
  t=mode-60;center=48+12*(t%9)
  masks=[sum(1<<(5*x) for x in range(N) if abs(x-center)<=w) for w in [(12 if t//9%2 else 6),(32 if t//18%2 else 20),48]]
 s+=f'private def r{mode} : Rule := ⟨'+', '.join(map(hex,masks))+'⟩\n'
s+=''.join(decl)
# Each test is opaque, so the root and its proof are checked independently.
for k,m,n in stats:
 s+=f'private def v{k} : {{s : St // Closed s}} := ⟨s{k}, checked r{m} 70 _ (by decide +kernel)⟩\n'
al={k:f'v{k}.2' for k,_,_ in stats}
for k,p,l,h in joins:
 s+=f'private theorem h{k} : Closed s{k} := bb {p} {al[l]} {al[h]}\n';al[k]=f'h{k}'
for p in positions:
 name='force'+str(abs(p));cps=f' → c {p} = true' if p>0 else ''
 s+=f"""private lemma {name} (c : Nat → Bool) : c 91 = true{cps} →
    (∀ x : Nat, 91 < x → x < {abs(p)} → c x = false) → Goal 185 c := by
  intro anchor {'red ' if p>0 else ''}blue
  apply fromCase _ _ {al[roots[p]]}
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
"""
 if p>0:s+='    rcases hx with rfl | rfl\n    · exact ⟨by decide,anchor⟩\n    · exact ⟨by decide,red⟩\n'
 else:s+='    subst x\n    exact ⟨by decide,anchor⟩\n'
 s+=f"""  · intro x hx redSite
    have bounds : 91 < x ∧ x < {abs(p)} := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      omega
    exact Bool.false_ne_true ((blue x bounds.1 bounds.2).symm.trans redSite.2)

"""
s+='end OMA.LateFirstRed\n\nopen OMA.LateFirstRed in\n'+f'theorem OMA.solution : {mod} := by\n'
if case==0:s+='  intro c p lower _ anchor _ blue\n  exact force101 c anchor (fun x lo hi => blue x lo (by omega))\n'
elif case==4:s+='  intro c p hp anchor red blue\n  rcases hp with rfl | rfl\n  · exact force102 c anchor red blue\n  · exact force104 c anchor red blue\n'
else:s+=f'  exact force{positions[0]}\n'
out=d/'check/proofs'/f'{target}.lean';out.write_text(s)
(d/f'c{case}.stats').write_text(json.dumps(stats))
print(case,target,len(s.encode()),len(stats),sum(n for k,m,n in stats),flush=True)
