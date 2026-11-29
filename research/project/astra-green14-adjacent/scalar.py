from pathlib import Path
import math,subprocess
d=Path(__file__).resolve().parent
N=184; rows=[(i-1)*N+e for i in range(1,15) for e in range(13*i,N)]
def loc(x):return 5*x+4
def table(ids,exps,vals,w):
 for mod in range(len(ids),3*len(ids)+1000):
  if any(mod%k==0 for k in range(2,math.isqrt(mod)+1)):continue
  rr=[pow(2,k,mod) for k in exps]
  if len(set(rr))==len(rr):return mod,hex(sum(v<<(w*r) for v,r in zip(vals,rr)))
 raise Exception
p1,t1=table(list(range(N)),[5*i for i in range(N)],list(range(N)),8)
p2,t2=table(rows,[loc(i) for i in rows],[(i//N)*1024+5*(i%N-13*(i//N+1)) for i in rows],14)
bases=sum(1<<(1024*(i-1)+5*i*j) for i in range(1,15) for j in range(14))
cv=sum(1<<(5*((i-1)*N+i*j)) for i in range(1,15) for j in range(14))
slots=sum(1<<(5*i) for i in rows);high=slots<<4
def f(x):return hex(x)
def mark(q):return (1<<(1840+5*(184-q))) | (1<<(4000+10*q)) | (1<<((7000 if q%2==0 else 9000)+5*(q//2)))
def spread(a):return sum(1<<(5*q) for q in range(N) if a>>q&1)
def smul(x,y):return 'Nat.mul '+x+' '+y
s=f'''import FormalConjectures.GreensOpenProblems.«14»
namespace AdjacentScalar
private def slots : Nat := {f(slots)}
private def high : Nat := {f(high)}
private def cv : Nat := {f(cv)}
private def fm : Nat := {f(slots*31)}
private def bases : Nat := {f(bases)}
private def lowbit (x : Nat) := Nat.xor x (Nat.land x (Nat.sub x 1))
private def index (x : Nat) := Nat.land 255 (Nat.shiftRight {t1} (Nat.mul 8 (Nat.mod (lowbit x) {p1})))
private def ap (x : Nat) (allow : Nat) :=
  let code := Nat.land 16383 (Nat.shiftRight {t2} (Nat.mul 14 (Nat.mod (lowbit x) {p2})))
  let mask := Nat.land {hex(2**1024-1)} (Nat.shiftRight bases (Nat.land code 15360))
  Nat.land allow (Nat.shiftLeft mask (Nat.land code 1023))
private def seek (m s : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, w => let v := Nat.land w m
              match Nat.beq v 0 with
              | true => seek m s k (Nat.add w s)
              | false => v
private def tag (p : Nat) :=
  Nat.lor (Nat.shiftLeft 1 (Nat.sub 2760 (Nat.mul 5 p)))
    (Nat.lor (Nat.shiftLeft 1 (Nat.add 4000 (Nat.mul 10 p)))
      (Nat.shiftLeft 1 (Nat.add (if Nat.beq (Nat.land p 1) 0 then 7000 else 9000) (Nat.mul 5 (Nat.shiftRight p 1)))))
private def ban (m p : Nat) :=
  Nat.lor (Nat.shiftRight m (Nat.sub 2760 (Nat.mul 10 p)))
    (Nat.lor (Nat.shiftRight m (Nat.add 4000 (Nat.mul 5 p)))
      (Nat.shiftRight m (Nat.sub (if Nat.beq (Nat.land p 1) 0 then 7000 else 9000) (Nat.mul 5 (Nat.shiftRight (Nat.add p 1) 1)))))
private def check : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, m, a, unhit =>
    let w := Nat.sub high (Nat.land (Nat.mul a cv) fm)
    let choices := ap (seek unhit slots 16 w) a
    match Nat.beq choices 0 with
    | true => true
    | false =>
      let q := index choices
      let t := Nat.shiftLeft 1 (Nat.mul 5 q)
      let a' := Nat.lor (Nat.xor a (Nat.land a (ban m q))) t
      let h' := Nat.xor unhit (Nat.land unhit (Nat.shiftLeft cv (Nat.add 4 (Nat.mul 5 q))))
      match check fuel (Nat.lor m (tag q)) a' h' with
      | false => false
      | true => match Nat.beq choices t with
                | true => true
                | false => check fuel m (Nat.xor a t) unhit
'''
# only use independent mixed cubes that require genuine proof work
rs=[a for a in (d/'all-mix.txt').read_text().splitlines() if 400<=int(a.split()[1])<2200][::7][:12]
for j,row in enumerate(rs):
 v=list(map(int,row.split()));r=sum(x<<64*i for i,x in enumerate(v[2:5]));a=sum(x<<64*i for i,x in enumerate(v[5:]));marks=0
 for q in range(N):
  if r>>q&1:marks|=mark(q)
 uh=0
 for ix in rows:
  step=ix//N+1;e=ix%N
  if all(not(r>>(e-step*k)&1) for k in range(14)):uh|=1<<loc(ix)
 s+=f'\nset_option maxHeartbeats 0 in\nset_option profiler true in\nprivate theorem test{j} : check 60 {hex(marks)} {hex(spread(a))} {hex(uh)} = true := by decide +kernel\n'
(d/'Scalar.lean').write_text(s+'end AdjacentScalar\n')
(d/'scalar-input.txt').write_text('\n'.join(rs)+'\n')
