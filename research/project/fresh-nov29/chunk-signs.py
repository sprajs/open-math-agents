from pathlib import Path
from math import gcd, isqrt

p = Path('.oma/fresh-nov29/proofs/oeis-a245615.R1.H1.lean')
s = p.read_text()
first = s.index('set_option maxRecDepth 60000 in')
last = s.index('end OMA.RarefiedPrefix',first)
s=s[:first]+'''private def advance (i : ℕ) (value : ℤ) : ℕ → ℤ
  | 0 => value
  | k+1 => advance (i+1) (value+term (i+1)) k

private theorem advance_sound (i count : ℕ) (value : ℤ)
    (hi : 1 ≤ i) (hv : value = total i) :
    advance i value count = total (i+count) := by
  induction count generalizing i value with
  | zero => simpa [advance] using hv
  | succ count ih =>
    have hs : value+term (i+1) = total (i+1) := by
      rw [total, sum_Ioc_succ_top hi, ← total, hv]
    rw [advance, ih _ _ (by omega) hs]
    congr 1
    omega

'''+s[last:]
first=s.index('end OMA.RarefiedPrefix')
s,tail=s[:first],s[first:]
size=512
prior_count=0
s+='private theorem primes0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero\n\n'
def prime(j):
    return j>1 and all(j%a for a in range(2,isqrt(j)+1))
for lo in range(0,18001,size):
    hi=min(lo+size,18001)
    count=sum(prime(j) for j in range(lo,hi))
    s+=f'''set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes{hi} : Nat.count Nat.Prime {hi} = {prior_count+count} := by
  have h : Nat.count (fun j => ({lo}+j).Prime) {hi-lo} = {count} := by decide +kernel
  rw [show {hi} = {lo}+{hi-lo} by decide, Nat.count_add, primes{lo}, h]

'''
    prior_count+=count
s+='private theorem countPrimes : 1999 < Nat.count Nat.Prime 18001 := primes18001.symm ▸ (by decide)\n\n'
s+='private theorem total1 : total 1 = 0 := by simp [total]\n\n'
value=0
for lo in range(1,18000,size):
    hi=min(lo+size,18000)
    after=value+sum((-1)**((11*j).bit_count()+1) for j in range(lo+1,hi+1) if gcd(j,210)==1)
    s+=f'''set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total{hi} : total {hi} = {after} := by
  have h : advance {lo} ({value}) {hi-lo} = {after} := by decide +kernel
  exact (advance_sound {lo} {hi-lo} ({value}) (by decide) total{lo}.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs{lo} : ∀ k : ℕ, {lo} ≤ k → k ≤ {hi} → 0 ≤ total k :=
  walk_sound {lo} {hi-lo} ({value}) (by decide) total{lo}.symm (by decide +kernel)

'''
    value=after
s+='private theorem signs (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 18000) : 0 ≤ total k := by\n'
for lo in range(1,18000,size):
    hi=min(lo+size,18000)
    if hi==18000:
        s+=f'  exact signs{lo} k (by omega) hhi\n'
    else:
        s+=f'  by_cases h{lo} : k ≤ {hi}\n  · exact signs{lo} k (by omega) h{lo}\n'
s+='\n'+tail[:tail.index('  exact walk_sound 1 17999')]
s+='  exact signs k (le_trans (by decide : 1 ≤ 2) kp.two_le) (by omega)\n'
p.write_text(s)
