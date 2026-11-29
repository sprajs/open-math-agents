from pathlib import Path
import sympy as s
factors={21:4485296422913,22:64658705994591851009055774868504577,23:167772161,25:25991531462657,26:76861124116481,27:151413703311361,28:1766730974551267606529,29:2405286912458753,30:640126220763137,31:46931635677864055013377,32:25409026523137}
proofs={}
needed=set()
for k,q in factors.items():
 parents={q:None}; todo=[q];steps=[];bad=None
 for p in todo:
  for r,e in s.factorint(p+1).items():
   if r in [2,3]:continue
   if e>1:
    bad=('square',r,p);break
   if r in parents:
    bad=('collision',r,parents[r],p);break
   parents[r]=p;todo.append(r)
  if bad:break
 def path(r):
  if r is None:return
  if parents[r] is not None:path(parents[r])
  if r not in steps:steps.append(r)
 if bad[0]=='square':path(bad[2])
 else:path(bad[2]);path(bad[3])
 needed.update(steps)
 needed.add(bad[1])
 proofs[k]=(q,parents,steps,bad)
 print(k,steps,bad)
certs={}
def cert(p):
 if p<10000 or p in certs:return
 fs=s.factorint(p-1)
 for q in fs:cert(q)
 certs[p]=(int(s.primitive_root(p)),fs)
for p in sorted(needed):cert(p)
out=['import Mathlib','', '/-! New Fermat-level obstructions for a unitary-perfect balance with sole repeated odd prime 3.','The force and square lemmas follow the arithmetic lemmas in @adammcarter’s reduction','Erdos1052.erdos_1052.R1.H2.R1.H1.R1. -/', '', 'namespace UnitaryFermatLevels','open Finset','']
src=Path('reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean').read_text()
a=src.index('theorem S_mem')
b=src.index('theorem exists_prime_mod3',a)
out.append(src[a:b])
for p,(base,fs) in certs.items():
 terms=', '.join(f'{q}^{e}' for q,e in fs.items())
 out.append(f'private theorem prime_{p} : Nat.Prime {p} := by')
 out.append(f'  refine lucas_primality {p} ({base} : ZMod {p}) (by reduce_mod_char) (fun q hq hd => ?_)')
 out.append(f'  have fact : {p} - 1 = [{terms}].prod := by norm_num')
 out.append('  rw [fact] at hd')
 out.append('  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd')
 out.append('  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx')
 out.append('  rcases hx with '+' | '.join('rfl' for _ in fs))
 for q in fs:
  pr=f'prime_{q}' if q>=10000 else '(by norm_num)'
  out.append(f'  · have h : q = {q} := (Nat.prime_dvd_prime_iff_eq hq {pr}).mp (hq.dvd_of_dvd_pow hqx)')
  out.append('    subst h')
  out.append('    reduce_mod_char')
  out.append('    decide')
 out.append('')
for k,(q,parents,steps,bad) in proofs.items():
 out += [f'theorem exclude_{k} {{m e : ℕ}} {{P : Finset ℕ}}',
    '    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)',
    '    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)',
    f'    (seed : {q} ∣ 2^m+1) : False := by',
    '  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by',
    '    intro c hc hd',
    '    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)',
    '    simpa [eq]',
    '  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h\' => h (Finset.mem_singleton.mp h\')',
    '  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E']
 for p in steps:
  pr=f'prime_{p}' if p>=10000 else '(by norm_num)'
  if parents[p] is None:
   out.append(f'  have g{p} : {p} ∈ P := S2 {p} {pr} (by norm_num) (hnz (by norm_num)) seed')
  else:
   t=parents[p]
   out.append(f'  have g{p} : {p} ∈ P := S1 {p} {pr} (by norm_num) (hnz (by norm_num)) {t} g{t} (by norm_num)')
 r=bad[1];pr=f'prime_{r}' if r>=10000 else '(by norm_num)'
 if bad[0]=='square':
  p=bad[2]
  out.append(f'  exact S6 {r} {pr} (by norm_num) (hnz (by norm_num)) {p} g{p} (by norm_num)')
 else:
  a,b=bad[2:]
  assert a is not None
  out.append(f'  exact (by norm_num : {a} ≠ {b}) (S3 {r} {pr} (by norm_num) (hnz (by norm_num)) {a} g{a} {b} g{b} (by norm_num) (by norm_num))')
 out.append('')
out += ['private theorem odd_multiple {d m : ℕ} (h : m % (2*d) = d) :',
'    2^d+1 ∣ 2^m+1 := by',
'  obtain ⟨t, rfl⟩ : ∃ t, m = d*(2*t+1) := ⟨m/(2*d), by',
'    have hdiv := Nat.div_add_mod m (2*d)',
'    rw [h] at hdiv',
'    nlinarith [hdiv]⟩',
'  simpa [← pow_mul] using (show Odd (2*t+1) from ⟨t,rfl⟩).nat_add_dvd_pow_add_pow (2^d) 1','']
cases=', '.join(map(str,factors))
out += ['theorem excluded_levels {m e : ℕ} {P : Finset ℕ}',
'    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)',
'    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p) :',
f'    ∀ level ∈ ({{{cases}}} : Finset ℕ), m % (2 * 2^level) ≠ 2^level := by',
'  intro level mem h',
'  simp only [Finset.mem_insert, Finset.mem_singleton] at mem',
'  rcases mem with '+' | '.join('rfl' for _ in factors)]
for k,q in factors.items():
 out += [f'  · apply exclude_{k} hP E',
 f'    have divisor : {q} ∣ 2 ^ (2^{k}) + 1 := by',
 f'      apply (ZMod.natCast_eq_zero_iff _ {q}).mp',
 '      push_cast',
 '      reduce_mod_char',
 f'    exact divisor.trans (odd_multiple h)']
out += ['','#print axioms excluded_levels','end UnitaryFermatLevels']
Path('.oma/new-unitary/FermatLevels.lean').write_text('\n'.join(out)+'\n')
print('certificates',len(certs),'bytes',Path('.oma/new-unitary/FermatLevels.lean').stat().st_size)
