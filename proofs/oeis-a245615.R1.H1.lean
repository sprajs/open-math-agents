import OMAReductions.R_oeis_a245615_R1

/-! Nonnegativity is checked for every cutoff through 18000 multiples of eleven. -/

namespace OMA.RarefiedPrefix

open Finset

private def term (k : ℕ) : ℤ :=
  if (11*k).minFac = 11 then (-1 : ℤ)^((Nat.digits 2 (11*k)).sum + 1) else 0

private def total (k : ℕ) : ℤ := ∑ i ∈ Ioc 1 k, term i

private theorem agrees (k : ℕ) : OMA.S_oeis_a245615.rareSum (11*k) = total k := by
  let source := (Ioc 1 k).filter (fun i => (11*i).minFac = 11)
  have image : source.image (11 * ·) = (Ioc 11 (11*k)).filter (fun j => j.minFac = 11) := by
    ext j
    simp only [source, mem_image, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨i, ⟨⟨hlo, hhi⟩, hf⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hf⟩
    · rintro ⟨⟨hlo, hhi⟩, hf⟩
      have hd : 11 ∣ j := hf ▸ Nat.minFac_dvd j
      obtain ⟨i, rfl⟩ := hd
      exact ⟨i, ⟨⟨by omega, by omega⟩, hf⟩, rfl⟩
  unfold OMA.S_oeis_a245615.rareSum total
  rw [← image, sum_image (by intro a _ b _ h; omega)]
  exact (sum_filter (s := Ioc 1 k) (p := fun i => (11*i).minFac = 11)).symm

private def walk (i : ℕ) (value : ℤ) : ℕ → Bool
  | 0 => decide (0 ≤ value)
  | count+1 => decide (0 ≤ value) && walk (i+1) (value+term (i+1)) count

private theorem walk_sound (i count : ℕ) (value : ℤ) (hi : 1 ≤ i)
    (hv : value = total i) (h : walk i value count = true) :
    ∀ k : ℕ, i ≤ k → k ≤ i+count → 0 ≤ total k := by
  induction count generalizing i value with
  | zero =>
    intro k hlo hhi
    have eq : k = i := by omega
    subst k
    rw [← hv]
    exact of_decide_eq_true h
  | succ count ih =>
    have hh := Bool.and_eq_true_iff.mp h
    intro k hlo hhi
    by_cases he : k = i
    · subst k
      rw [← hv]
      exact of_decide_eq_true hh.1
    · apply ih (i+1) (value+term (i+1)) (by omega) _ hh.2 k (by omega) (by omega)
      rw [total, sum_Ioc_succ_top hi, ← total, hv]

private def advance (i : ℕ) (value : ℤ) : ℕ → ℤ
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

private theorem primes0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes512 : Nat.count Nat.Prime 512 = 97 := by
  have h : Nat.count (fun j => (0+j).Prime) 512 = 97 := by decide +kernel
  rw [show 512 = 0+512 by decide, Nat.count_add, primes0, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes1024 : Nat.count Nat.Prime 1024 = 172 := by
  have h : Nat.count (fun j => (512+j).Prime) 512 = 75 := by decide +kernel
  rw [show 1024 = 512+512 by decide, Nat.count_add, primes512, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes1536 : Nat.count Nat.Prime 1536 = 242 := by
  have h : Nat.count (fun j => (1024+j).Prime) 512 = 70 := by decide +kernel
  rw [show 1536 = 1024+512 by decide, Nat.count_add, primes1024, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes2048 : Nat.count Nat.Prime 2048 = 309 := by
  have h : Nat.count (fun j => (1536+j).Prime) 512 = 67 := by decide +kernel
  rw [show 2048 = 1536+512 by decide, Nat.count_add, primes1536, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes2560 : Nat.count Nat.Prime 2560 = 375 := by
  have h : Nat.count (fun j => (2048+j).Prime) 512 = 66 := by decide +kernel
  rw [show 2560 = 2048+512 by decide, Nat.count_add, primes2048, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes3072 : Nat.count Nat.Prime 3072 = 439 := by
  have h : Nat.count (fun j => (2560+j).Prime) 512 = 64 := by decide +kernel
  rw [show 3072 = 2560+512 by decide, Nat.count_add, primes2560, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes3584 : Nat.count Nat.Prime 3584 = 502 := by
  have h : Nat.count (fun j => (3072+j).Prime) 512 = 63 := by decide +kernel
  rw [show 3584 = 3072+512 by decide, Nat.count_add, primes3072, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes4096 : Nat.count Nat.Prime 4096 = 564 := by
  have h : Nat.count (fun j => (3584+j).Prime) 512 = 62 := by decide +kernel
  rw [show 4096 = 3584+512 by decide, Nat.count_add, primes3584, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes4608 : Nat.count Nat.Prime 4608 = 623 := by
  have h : Nat.count (fun j => (4096+j).Prime) 512 = 59 := by decide +kernel
  rw [show 4608 = 4096+512 by decide, Nat.count_add, primes4096, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes5120 : Nat.count Nat.Prime 5120 = 685 := by
  have h : Nat.count (fun j => (4608+j).Prime) 512 = 62 := by decide +kernel
  rw [show 5120 = 4608+512 by decide, Nat.count_add, primes4608, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes5632 : Nat.count Nat.Prime 5632 = 739 := by
  have h : Nat.count (fun j => (5120+j).Prime) 512 = 54 := by decide +kernel
  rw [show 5632 = 5120+512 by decide, Nat.count_add, primes5120, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes6144 : Nat.count Nat.Prime 6144 = 801 := by
  have h : Nat.count (fun j => (5632+j).Prime) 512 = 62 := by decide +kernel
  rw [show 6144 = 5632+512 by decide, Nat.count_add, primes5632, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes6656 : Nat.count Nat.Prime 6656 = 857 := by
  have h : Nat.count (fun j => (6144+j).Prime) 512 = 56 := by decide +kernel
  rw [show 6656 = 6144+512 by decide, Nat.count_add, primes6144, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes7168 : Nat.count Nat.Prime 7168 = 916 := by
  have h : Nat.count (fun j => (6656+j).Prime) 512 = 59 := by decide +kernel
  rw [show 7168 = 6656+512 by decide, Nat.count_add, primes6656, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes7680 : Nat.count Nat.Prime 7680 = 973 := by
  have h : Nat.count (fun j => (7168+j).Prime) 512 = 57 := by decide +kernel
  rw [show 7680 = 7168+512 by decide, Nat.count_add, primes7168, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes8192 : Nat.count Nat.Prime 8192 = 1028 := by
  have h : Nat.count (fun j => (7680+j).Prime) 512 = 55 := by decide +kernel
  rw [show 8192 = 7680+512 by decide, Nat.count_add, primes7680, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes8704 : Nat.count Nat.Prime 8704 = 1084 := by
  have h : Nat.count (fun j => (8192+j).Prime) 512 = 56 := by decide +kernel
  rw [show 8704 = 8192+512 by decide, Nat.count_add, primes8192, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes9216 : Nat.count Nat.Prime 9216 = 1142 := by
  have h : Nat.count (fun j => (8704+j).Prime) 512 = 58 := by decide +kernel
  rw [show 9216 = 8704+512 by decide, Nat.count_add, primes8704, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes9728 : Nat.count Nat.Prime 9728 = 1199 := by
  have h : Nat.count (fun j => (9216+j).Prime) 512 = 57 := by decide +kernel
  rw [show 9728 = 9216+512 by decide, Nat.count_add, primes9216, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes10240 : Nat.count Nat.Prime 10240 = 1254 := by
  have h : Nat.count (fun j => (9728+j).Prime) 512 = 55 := by decide +kernel
  rw [show 10240 = 9728+512 by decide, Nat.count_add, primes9728, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes10752 : Nat.count Nat.Prime 10752 = 1310 := by
  have h : Nat.count (fun j => (10240+j).Prime) 512 = 56 := by decide +kernel
  rw [show 10752 = 10240+512 by decide, Nat.count_add, primes10240, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes11264 : Nat.count Nat.Prime 11264 = 1362 := by
  have h : Nat.count (fun j => (10752+j).Prime) 512 = 52 := by decide +kernel
  rw [show 11264 = 10752+512 by decide, Nat.count_add, primes10752, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes11776 : Nat.count Nat.Prime 11776 = 1409 := by
  have h : Nat.count (fun j => (11264+j).Prime) 512 = 47 := by decide +kernel
  rw [show 11776 = 11264+512 by decide, Nat.count_add, primes11264, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes12288 : Nat.count Nat.Prime 12288 = 1469 := by
  have h : Nat.count (fun j => (11776+j).Prime) 512 = 60 := by decide +kernel
  rw [show 12288 = 11776+512 by decide, Nat.count_add, primes11776, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes12800 : Nat.count Nat.Prime 12800 = 1526 := by
  have h : Nat.count (fun j => (12288+j).Prime) 512 = 57 := by decide +kernel
  rw [show 12800 = 12288+512 by decide, Nat.count_add, primes12288, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes13312 : Nat.count Nat.Prime 13312 = 1580 := by
  have h : Nat.count (fun j => (12800+j).Prime) 512 = 54 := by decide +kernel
  rw [show 13312 = 12800+512 by decide, Nat.count_add, primes12800, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes13824 : Nat.count Nat.Prime 13824 = 1633 := by
  have h : Nat.count (fun j => (13312+j).Prime) 512 = 53 := by decide +kernel
  rw [show 13824 = 13312+512 by decide, Nat.count_add, primes13312, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes14336 : Nat.count Nat.Prime 14336 = 1681 := by
  have h : Nat.count (fun j => (13824+j).Prime) 512 = 48 := by decide +kernel
  rw [show 14336 = 13824+512 by decide, Nat.count_add, primes13824, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes14848 : Nat.count Nat.Prime 14848 = 1739 := by
  have h : Nat.count (fun j => (14336+j).Prime) 512 = 58 := by decide +kernel
  rw [show 14848 = 14336+512 by decide, Nat.count_add, primes14336, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes15360 : Nat.count Nat.Prime 15360 = 1794 := by
  have h : Nat.count (fun j => (14848+j).Prime) 512 = 55 := by decide +kernel
  rw [show 15360 = 14848+512 by decide, Nat.count_add, primes14848, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes15872 : Nat.count Nat.Prime 15872 = 1848 := by
  have h : Nat.count (fun j => (15360+j).Prime) 512 = 54 := by decide +kernel
  rw [show 15872 = 15360+512 by decide, Nat.count_add, primes15360, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes16384 : Nat.count Nat.Prime 16384 = 1900 := by
  have h : Nat.count (fun j => (15872+j).Prime) 512 = 52 := by decide +kernel
  rw [show 16384 = 15872+512 by decide, Nat.count_add, primes15872, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes16896 : Nat.count Nat.Prime 16896 = 1948 := by
  have h : Nat.count (fun j => (16384+j).Prime) 512 = 48 := by decide +kernel
  rw [show 16896 = 16384+512 by decide, Nat.count_add, primes16384, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes17408 : Nat.count Nat.Prime 17408 = 2002 := by
  have h : Nat.count (fun j => (16896+j).Prime) 512 = 54 := by decide +kernel
  rw [show 17408 = 16896+512 by decide, Nat.count_add, primes16896, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes17920 : Nat.count Nat.Prime 17920 = 2053 := by
  have h : Nat.count (fun j => (17408+j).Prime) 512 = 51 := by decide +kernel
  rw [show 17920 = 17408+512 by decide, Nat.count_add, primes17408, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem primes18001 : Nat.count Nat.Prime 18001 = 2064 := by
  have h : Nat.count (fun j => (17920+j).Prime) 81 = 11 := by decide +kernel
  rw [show 18001 = 17920+81 by decide, Nat.count_add, primes17920, h]

private theorem countPrimes : 1999 < Nat.count Nat.Prime 18001 := primes18001.symm ▸ (by decide)

private theorem total1 : total 1 = 0 := by simp [total]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total513 : total 513 = 18 := by
  have h : advance 1 (0) 512 = 18 := by decide +kernel
  exact (advance_sound 1 512 (0) (by decide) total1.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs1 : ∀ k : ℕ, 1 ≤ k → k ≤ 513 → 0 ≤ total k :=
  walk_sound 1 512 (0) (by decide) total1.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total1025 : total 1025 = 29 := by
  have h : advance 513 (18) 512 = 29 := by decide +kernel
  exact (advance_sound 513 512 (18) (by decide) total513.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs513 : ∀ k : ℕ, 513 ≤ k → k ≤ 1025 → 0 ≤ total k :=
  walk_sound 513 512 (18) (by decide) total513.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total1537 : total 1537 = 51 := by
  have h : advance 1025 (29) 512 = 51 := by decide +kernel
  exact (advance_sound 1025 512 (29) (by decide) total1025.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs1025 : ∀ k : ℕ, 1025 ≤ k → k ≤ 1537 → 0 ≤ total k :=
  walk_sound 1025 512 (29) (by decide) total1025.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total2049 : total 2049 = 41 := by
  have h : advance 1537 (51) 512 = 41 := by decide +kernel
  exact (advance_sound 1537 512 (51) (by decide) total1537.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs1537 : ∀ k : ℕ, 1537 ≤ k → k ≤ 2049 → 0 ≤ total k :=
  walk_sound 1537 512 (51) (by decide) total1537.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total2561 : total 2561 = 45 := by
  have h : advance 2049 (41) 512 = 45 := by decide +kernel
  exact (advance_sound 2049 512 (41) (by decide) total2049.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs2049 : ∀ k : ℕ, 2049 ≤ k → k ≤ 2561 → 0 ≤ total k :=
  walk_sound 2049 512 (41) (by decide) total2049.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total3073 : total 3073 = 65 := by
  have h : advance 2561 (45) 512 = 65 := by decide +kernel
  exact (advance_sound 2561 512 (45) (by decide) total2561.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs2561 : ∀ k : ℕ, 2561 ≤ k → k ≤ 3073 → 0 ≤ total k :=
  walk_sound 2561 512 (45) (by decide) total2561.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total3585 : total 3585 = 88 := by
  have h : advance 3073 (65) 512 = 88 := by decide +kernel
  exact (advance_sound 3073 512 (65) (by decide) total3073.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs3073 : ∀ k : ℕ, 3073 ≤ k → k ≤ 3585 → 0 ≤ total k :=
  walk_sound 3073 512 (65) (by decide) total3073.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total4097 : total 4097 = 100 := by
  have h : advance 3585 (88) 512 = 100 := by decide +kernel
  exact (advance_sound 3585 512 (88) (by decide) total3585.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs3585 : ∀ k : ℕ, 3585 ≤ k → k ≤ 4097 → 0 ≤ total k :=
  walk_sound 3585 512 (88) (by decide) total3585.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total4609 : total 4609 = 114 := by
  have h : advance 4097 (100) 512 = 114 := by decide +kernel
  exact (advance_sound 4097 512 (100) (by decide) total4097.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs4097 : ∀ k : ℕ, 4097 ≤ k → k ≤ 4609 → 0 ≤ total k :=
  walk_sound 4097 512 (100) (by decide) total4097.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total5121 : total 5121 = 136 := by
  have h : advance 4609 (114) 512 = 136 := by decide +kernel
  exact (advance_sound 4609 512 (114) (by decide) total4609.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs4609 : ∀ k : ℕ, 4609 ≤ k → k ≤ 5121 → 0 ≤ total k :=
  walk_sound 4609 512 (114) (by decide) total4609.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total5633 : total 5633 = 157 := by
  have h : advance 5121 (136) 512 = 157 := by decide +kernel
  exact (advance_sound 5121 512 (136) (by decide) total5121.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs5121 : ∀ k : ℕ, 5121 ≤ k → k ≤ 5633 → 0 ≤ total k :=
  walk_sound 5121 512 (136) (by decide) total5121.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total6145 : total 6145 = 168 := by
  have h : advance 5633 (157) 512 = 168 := by decide +kernel
  exact (advance_sound 5633 512 (157) (by decide) total5633.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs5633 : ∀ k : ℕ, 5633 ≤ k → k ≤ 6145 → 0 ≤ total k :=
  walk_sound 5633 512 (157) (by decide) total5633.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total6657 : total 6657 = 164 := by
  have h : advance 6145 (168) 512 = 164 := by decide +kernel
  exact (advance_sound 6145 512 (168) (by decide) total6145.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs6145 : ∀ k : ℕ, 6145 ≤ k → k ≤ 6657 → 0 ≤ total k :=
  walk_sound 6145 512 (168) (by decide) total6145.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total7169 : total 7169 = 168 := by
  have h : advance 6657 (164) 512 = 168 := by decide +kernel
  exact (advance_sound 6657 512 (164) (by decide) total6657.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs6657 : ∀ k : ℕ, 6657 ≤ k → k ≤ 7169 → 0 ≤ total k :=
  walk_sound 6657 512 (164) (by decide) total6657.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total7681 : total 7681 = 147 := by
  have h : advance 7169 (168) 512 = 147 := by decide +kernel
  exact (advance_sound 7169 512 (168) (by decide) total7169.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs7169 : ∀ k : ℕ, 7169 ≤ k → k ≤ 7681 → 0 ≤ total k :=
  walk_sound 7169 512 (168) (by decide) total7169.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total8193 : total 8193 = 128 := by
  have h : advance 7681 (147) 512 = 128 := by decide +kernel
  exact (advance_sound 7681 512 (147) (by decide) total7681.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs7681 : ∀ k : ℕ, 7681 ≤ k → k ≤ 8193 → 0 ≤ total k :=
  walk_sound 7681 512 (147) (by decide) total7681.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total8705 : total 8705 = 132 := by
  have h : advance 8193 (128) 512 = 132 := by decide +kernel
  exact (advance_sound 8193 512 (128) (by decide) total8193.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs8193 : ∀ k : ℕ, 8193 ≤ k → k ≤ 8705 → 0 ≤ total k :=
  walk_sound 8193 512 (128) (by decide) total8193.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total9217 : total 9217 = 122 := by
  have h : advance 8705 (132) 512 = 122 := by decide +kernel
  exact (advance_sound 8705 512 (132) (by decide) total8705.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs8705 : ∀ k : ℕ, 8705 ≤ k → k ≤ 9217 → 0 ≤ total k :=
  walk_sound 8705 512 (132) (by decide) total8705.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total9729 : total 9729 = 139 := by
  have h : advance 9217 (122) 512 = 139 := by decide +kernel
  exact (advance_sound 9217 512 (122) (by decide) total9217.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs9217 : ∀ k : ℕ, 9217 ≤ k → k ≤ 9729 → 0 ≤ total k :=
  walk_sound 9217 512 (122) (by decide) total9217.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total10241 : total 10241 = 147 := by
  have h : advance 9729 (139) 512 = 147 := by decide +kernel
  exact (advance_sound 9729 512 (139) (by decide) total9729.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs9729 : ∀ k : ℕ, 9729 ≤ k → k ≤ 10241 → 0 ≤ total k :=
  walk_sound 9729 512 (139) (by decide) total9729.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total10753 : total 10753 = 158 := by
  have h : advance 10241 (147) 512 = 158 := by decide +kernel
  exact (advance_sound 10241 512 (147) (by decide) total10241.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs10241 : ∀ k : ℕ, 10241 ≤ k → k ≤ 10753 → 0 ≤ total k :=
  walk_sound 10241 512 (147) (by decide) total10241.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total11265 : total 11265 = 155 := by
  have h : advance 10753 (158) 512 = 155 := by decide +kernel
  exact (advance_sound 10753 512 (158) (by decide) total10753.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs10753 : ∀ k : ℕ, 10753 ≤ k → k ≤ 11265 → 0 ≤ total k :=
  walk_sound 10753 512 (158) (by decide) total10753.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total11777 : total 11777 = 173 := by
  have h : advance 11265 (155) 512 = 173 := by decide +kernel
  exact (advance_sound 11265 512 (155) (by decide) total11265.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs11265 : ∀ k : ℕ, 11265 ≤ k → k ≤ 11777 → 0 ≤ total k :=
  walk_sound 11265 512 (155) (by decide) total11265.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total12289 : total 12289 = 197 := by
  have h : advance 11777 (173) 512 = 197 := by decide +kernel
  exact (advance_sound 11777 512 (173) (by decide) total11777.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs11777 : ∀ k : ℕ, 11777 ≤ k → k ≤ 12289 → 0 ≤ total k :=
  walk_sound 11777 512 (173) (by decide) total11777.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total12801 : total 12801 = 210 := by
  have h : advance 12289 (197) 512 = 210 := by decide +kernel
  exact (advance_sound 12289 512 (197) (by decide) total12289.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs12289 : ∀ k : ℕ, 12289 ≤ k → k ≤ 12801 → 0 ≤ total k :=
  walk_sound 12289 512 (197) (by decide) total12289.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total13313 : total 13313 = 215 := by
  have h : advance 12801 (210) 512 = 215 := by decide +kernel
  exact (advance_sound 12801 512 (210) (by decide) total12801.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs12801 : ∀ k : ℕ, 12801 ≤ k → k ≤ 13313 → 0 ≤ total k :=
  walk_sound 12801 512 (210) (by decide) total12801.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total13825 : total 13825 = 235 := by
  have h : advance 13313 (215) 512 = 235 := by decide +kernel
  exact (advance_sound 13313 512 (215) (by decide) total13313.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs13313 : ∀ k : ℕ, 13313 ≤ k → k ≤ 13825 → 0 ≤ total k :=
  walk_sound 13313 512 (215) (by decide) total13313.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total14337 : total 14337 = 242 := by
  have h : advance 13825 (235) 512 = 242 := by decide +kernel
  exact (advance_sound 13825 512 (235) (by decide) total13825.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs13825 : ∀ k : ℕ, 13825 ≤ k → k ≤ 14337 → 0 ≤ total k :=
  walk_sound 13825 512 (235) (by decide) total13825.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total14849 : total 14849 = 251 := by
  have h : advance 14337 (242) 512 = 251 := by decide +kernel
  exact (advance_sound 14337 512 (242) (by decide) total14337.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs14337 : ∀ k : ℕ, 14337 ≤ k → k ≤ 14849 → 0 ≤ total k :=
  walk_sound 14337 512 (242) (by decide) total14337.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total15361 : total 15361 = 271 := by
  have h : advance 14849 (251) 512 = 271 := by decide +kernel
  exact (advance_sound 14849 512 (251) (by decide) total14849.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs14849 : ∀ k : ℕ, 14849 ≤ k → k ≤ 15361 → 0 ≤ total k :=
  walk_sound 14849 512 (251) (by decide) total14849.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total15873 : total 15873 = 267 := by
  have h : advance 15361 (271) 512 = 267 := by decide +kernel
  exact (advance_sound 15361 512 (271) (by decide) total15361.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs15361 : ∀ k : ℕ, 15361 ≤ k → k ≤ 15873 → 0 ≤ total k :=
  walk_sound 15361 512 (271) (by decide) total15361.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total16385 : total 16385 = 272 := by
  have h : advance 15873 (267) 512 = 272 := by decide +kernel
  exact (advance_sound 15873 512 (267) (by decide) total15873.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs15873 : ∀ k : ℕ, 15873 ≤ k → k ≤ 16385 → 0 ≤ total k :=
  walk_sound 15873 512 (267) (by decide) total15873.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total16897 : total 16897 = 287 := by
  have h : advance 16385 (272) 512 = 287 := by decide +kernel
  exact (advance_sound 16385 512 (272) (by decide) total16385.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs16385 : ∀ k : ℕ, 16385 ≤ k → k ≤ 16897 → 0 ≤ total k :=
  walk_sound 16385 512 (272) (by decide) total16385.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total17409 : total 17409 = 294 := by
  have h : advance 16897 (287) 512 = 294 := by decide +kernel
  exact (advance_sound 16897 512 (287) (by decide) total16897.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs16897 : ∀ k : ℕ, 16897 ≤ k → k ≤ 17409 → 0 ≤ total k :=
  walk_sound 16897 512 (287) (by decide) total16897.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total17921 : total 17921 = 298 := by
  have h : advance 17409 (294) 512 = 298 := by decide +kernel
  exact (advance_sound 17409 512 (294) (by decide) total17409.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs17409 : ∀ k : ℕ, 17409 ≤ k → k ≤ 17921 → 0 ≤ total k :=
  walk_sound 17409 512 (294) (by decide) total17409.symm (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem total18000 : total 18000 = 303 := by
  have h : advance 17921 (298) 79 = 303 := by decide +kernel
  exact (advance_sound 17921 79 (298) (by decide) total17921.symm).symm.trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem signs17921 : ∀ k : ℕ, 17921 ≤ k → k ≤ 18000 → 0 ≤ total k :=
  walk_sound 17921 79 (298) (by decide) total17921.symm (by decide +kernel)

private theorem signs (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 18000) : 0 ≤ total k := by
  by_cases h1 : k ≤ 513
  · exact signs1 k (by omega) h1
  by_cases h513 : k ≤ 1025
  · exact signs513 k (by omega) h513
  by_cases h1025 : k ≤ 1537
  · exact signs1025 k (by omega) h1025
  by_cases h1537 : k ≤ 2049
  · exact signs1537 k (by omega) h1537
  by_cases h2049 : k ≤ 2561
  · exact signs2049 k (by omega) h2049
  by_cases h2561 : k ≤ 3073
  · exact signs2561 k (by omega) h2561
  by_cases h3073 : k ≤ 3585
  · exact signs3073 k (by omega) h3073
  by_cases h3585 : k ≤ 4097
  · exact signs3585 k (by omega) h3585
  by_cases h4097 : k ≤ 4609
  · exact signs4097 k (by omega) h4097
  by_cases h4609 : k ≤ 5121
  · exact signs4609 k (by omega) h4609
  by_cases h5121 : k ≤ 5633
  · exact signs5121 k (by omega) h5121
  by_cases h5633 : k ≤ 6145
  · exact signs5633 k (by omega) h5633
  by_cases h6145 : k ≤ 6657
  · exact signs6145 k (by omega) h6145
  by_cases h6657 : k ≤ 7169
  · exact signs6657 k (by omega) h6657
  by_cases h7169 : k ≤ 7681
  · exact signs7169 k (by omega) h7169
  by_cases h7681 : k ≤ 8193
  · exact signs7681 k (by omega) h7681
  by_cases h8193 : k ≤ 8705
  · exact signs8193 k (by omega) h8193
  by_cases h8705 : k ≤ 9217
  · exact signs8705 k (by omega) h8705
  by_cases h9217 : k ≤ 9729
  · exact signs9217 k (by omega) h9217
  by_cases h9729 : k ≤ 10241
  · exact signs9729 k (by omega) h9729
  by_cases h10241 : k ≤ 10753
  · exact signs10241 k (by omega) h10241
  by_cases h10753 : k ≤ 11265
  · exact signs10753 k (by omega) h10753
  by_cases h11265 : k ≤ 11777
  · exact signs11265 k (by omega) h11265
  by_cases h11777 : k ≤ 12289
  · exact signs11777 k (by omega) h11777
  by_cases h12289 : k ≤ 12801
  · exact signs12289 k (by omega) h12289
  by_cases h12801 : k ≤ 13313
  · exact signs12801 k (by omega) h12801
  by_cases h13313 : k ≤ 13825
  · exact signs13313 k (by omega) h13313
  by_cases h13825 : k ≤ 14337
  · exact signs13825 k (by omega) h13825
  by_cases h14337 : k ≤ 14849
  · exact signs14337 k (by omega) h14337
  by_cases h14849 : k ≤ 15361
  · exact signs14849 k (by omega) h14849
  by_cases h15361 : k ≤ 15873
  · exact signs15361 k (by omega) h15361
  by_cases h15873 : k ≤ 16385
  · exact signs15873 k (by omega) h15873
  by_cases h16385 : k ≤ 16897
  · exact signs16385 k (by omega) h16385
  by_cases h16897 : k ≤ 17409
  · exact signs16897 k (by omega) h16897
  by_cases h17409 : k ≤ 17921
  · exact signs17409 k (by omega) h17409
  exact signs17921 k (by omega) hhi

end OMA.RarefiedPrefix

open OMA.RarefiedPrefix in
theorem OMA.solution : OMA.R_oeis_a245615_R1.H1 := by
  intro n hlo hhi
  let k := Nat.nth Nat.Prime (n-1)
  have hk : k < 18001 :=
    Nat.nth_lt_of_lt_count (lt_of_le_of_lt (by omega : n-1 ≤ 1999) countPrimes)
  have kp : Nat.Prime k := Nat.prime_nth_prime _
  change 0 ≤ OMA.S_oeis_a245615.rareSum (11*k)
  rw [agrees]
  exact signs k (le_trans (by decide : 1 ≤ 2) kp.two_le) (by omega)
