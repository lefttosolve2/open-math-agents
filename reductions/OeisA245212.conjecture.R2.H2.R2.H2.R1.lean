import OMAReductions.R_OeisA245212_conjecture_R2_H2_R2
import Mathlib

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c6e9da0bd695e88719649144ce29be28f4f890c/reductions/OeisA245212.conjecture.R2.H2.R2.lean (multiplicative divisor moments and weighted balance)

/-
The weighted divisor balance gives an exact arithmetic test for an odd core.
Here every odd core from 3 through 32769 is checked using its prime factors,
and the least prime factor is bounded in terms of the dyadic exponent and
number of divisors of any remaining core.
-/
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R1

private abbrev W : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta

private abbrev properWeight (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d * d.divisors.card

private lemma w_mul : W.IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

private lemma w_apply (m : ℕ) : W m = ∑ d ∈ m.divisors, d * d.divisors.card := by
  rw [W, mul_zeta_apply]
  simp only [pmul_apply, id_apply, sigma_zero_apply]

private lemma w_split {m : ℕ} (hm : m ≠ 0) : W m = m * σ 0 m + properWeight m := by
  rw [w_apply, ← Nat.insert_self_properDivisors hm,
    sum_insert Nat.self_notMem_properDivisors, sigma_zero_apply, properWeight]

private lemma w_two (a : ℕ) : W (2^a) = a * 2^(a+1) + 1 := by
  rw [w_apply, Nat.sum_divisors_prime_pow Nat.prime_two]
  simp only [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range]
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [sum_range_succ, ih, pow_succ (2 : ℕ) (a+1)]
    ring

private lemma sigma_two (a : ℕ) : σ 1 (2^a) = 2^(a+1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have h : (∑ j ∈ range (a+1), 2^j : ℕ) + 1 = 2^(a+1) := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      rw [sum_range_succ, pow_succ (2 : ℕ) (a+1)]
      omega
  omega

private lemma balance {n : ℕ} (hn : n ≠ 0) (he : OeisA245212.a n = (σ 1 n : ℤ)) :
    W n + σ 1 n = 2*n*(σ 0 n) := by
  have hw := w_split hn
  unfold OeisA245212.a at he
  simp only [sigma_zero_apply] at hw ⊢
  zify at hw ⊢
  simpa [properWeight] using (show (W n : ℤ) + (σ 1 n : ℤ) =
    2 * (n : ℤ) * (n.divisors.card : ℤ) by
      linarith)

private abbrev deficit (m : ℕ) : ℕ := m * σ 0 m - σ 1 m

private abbrev candidate (m : ℕ) : ℕ := (deficit m - 1) / properWeight m

private def coreBalance (a x y : ℕ) : Prop := 2^(a+1) * (x - a*y) = x+y

private theorem sigma_le_total (m : ℕ) : σ 1 m ≤ m * σ 0 m := by
  rw [sigma_one_apply, sigma_zero_apply]
  calc
    _ ≤ ∑ _ ∈ m.divisors, m := sum_le_sum fun d hd => Nat.divisor_le hd
    _ = _ := by simp [mul_comm]

private theorem coreBalance_of_solution {a m : ℕ} (hm : 1 < m) (ho : Odd m)
    (he : OeisA245212.a (2^a*m) = (σ 1 (2^a*m) : ℤ)) :
    coreBalance a (deficit m) (properWeight m) := by
  have hm0 : m ≠ 0 := by omega
  have hp : (2^a).Coprime m := (Nat.coprime_two_left.mpr ho).pow_left _
  have hb := balance (mul_ne_zero (by positivity) hm0) he
  rw [w_mul.map_mul_of_coprime hp, isMultiplicative_sigma.map_mul_of_coprime hp,
    isMultiplicative_sigma.map_mul_of_coprime hp, w_two, sigma_two,
    sigma_zero_apply_prime_pow Nat.prime_two, w_split hm0] at hb
  let P : ℕ := 2^(a+1)
  let N : ℕ := m * σ 0 m
  let S : ℕ := σ 1 m
  let x : ℕ := deficit m
  let y : ℕ := properWeight m
  have hN : x + S = N := Nat.sub_add_cancel (sigma_le_total m)
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by decide)
  have hbal : (a*P+1)*(N+y)+(P-1)*S = P*(a+1)*N := by
    calc
      _ = 2 * (2^a*m) * ((a+1)*σ 0 m) := hb
      _ = _ := by dsimp [P, N]; rw [pow_succ]; ring
  rw [← hN] at hbal
  have hlin : P*x = P*(a*y)+(x+y) := by
    zify [hP] at hbal ⊢
    linear_combination -hbal
  change P * (x - a*y) = x+y
  rw [Nat.mul_sub]
  omega

private theorem least_prime_bound {m : ℕ} (hm : 1 < m) :
    (m.minFac-1) * properWeight m ≤ (σ 0 m-1) * deficit m := by
  have hn : m ≠ 0 := by omega
  have hcard : m.properDivisors.card = σ 0 m - 1 := by
    rw [sigma_zero_apply, ← Nat.insert_self_properDivisors hn,
      card_insert_of_notMem Nat.self_notMem_properDivisors]
    omega
  have hdef : deficit m = ∑ d ∈ m.properDivisors, (m-d) := by
    rw [deficit, sigma_one_apply, sigma_zero_apply, ← Nat.insert_self_properDivisors hn,
      card_insert_of_notMem Nat.self_notMem_properDivisors,
      sum_insert Nat.self_notMem_properDivisors,
      Finset.sum_tsub_distrib _ (fun d hd => (Nat.mem_properDivisors.mp hd).2.le)]
    simp only [sum_const, Nat.nsmul_eq_mul, mul_add, mul_one]
    rw [mul_comm m m.properDivisors.card]
    omega
  rw [hdef, properWeight, mul_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : 2 ≤ q := by
    by_contra! h
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> simp_all
  have hpq : m.minFac ≤ q := Nat.minFac_le_of_dvd hq2 ⟨d, by simpa [mul_comm] using hq⟩
  have hdle : (m.minFac - 1) * d ≤ m-d := by
    have hle : m.minFac * d ≤ m := by
      calc
        _ ≤ q * d := Nat.mul_le_mul_right d hpq
        _ = m := (mul_comm q d).trans hq.symm
    have hp : 1 ≤ m.minFac := Nat.minFac_pos _
    rw [Nat.sub_mul, one_mul]
    omega
  have ht : d.divisors.card ≤ σ 0 m-1 := by
    rw [← hcard]
    exact card_le_card (Nat.divisors_subset_properDivisors hn ⟨q,hq⟩ hlt.ne)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul hdle ht).trans_eq (mul_comm _ _)

private theorem candidate_upper {m : ℕ} (hm : 1 < m) :
    deficit m ≤ (candidate m + 1) * properWeight m := by
  have hpos : 0 < properWeight m :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr hm, by simp⟩
  have hlt := (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self (candidate m))
  change deficit m - 1 < (candidate m+1) * properWeight m at hlt
  omega

private theorem least_prime_for_candidate {m : ℕ} (hm : 1 < m) :
    m.minFac - 1 ≤ (σ 0 m - 1) * (candidate m + 1) := by
  have hy : 0 < properWeight m :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr hm, by simp⟩
  have h := (least_prime_bound hm).trans (Nat.mul_le_mul_left _ (candidate_upper hm))
  rw [← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h hy

/-- Compute the number, sum, and weighted moment of the divisors via prime powers. -/
private def fastCount (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, (m.primeFactorsList.count p + 1)

private def fastSum (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, ∑ i ∈ range (m.primeFactorsList.count p + 1), p ^ i

private def fastWeight (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, ∑ i ∈ range (m.primeFactorsList.count p + 1), p ^ i * (i+1)

private theorem fastCount_eq {m : ℕ} (hm : m ≠ 0) : fastCount m = σ 0 m := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ hm,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_congr rfl
  intro p hp
  rw [Nat.primeFactorsList_count_eq, sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]

private theorem fastSum_eq {m : ℕ} (hm : m ≠ 0) : fastSum m = σ 1 m := by
  simpa [fastSum] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hm).symm

private theorem fastWeight_eq {m : ℕ} (hm : m ≠ 0) : fastWeight m = W m := by
  rw [w_mul.multiplicative_factorization _ hm, Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.primeFactorsList_count_eq, w_apply, Nat.sum_divisors_prime_pow hprime]
  simp only [Nat.divisors_prime_pow hprime, card_map, card_range]

private def checkedBalance (x y : ℕ) : Bool :=
  let a := (x-1)/y
  if 32 ≤ a+1 then (x+y) % 2^32 != 0 else 2^(a+1)*(x-a*y) != x+y

private theorem checkedBalance_sound {x y : ℕ} (h : checkedBalance x y = true) :
    ¬ coreBalance ((x-1)/y) x y := by
  intro hb
  unfold checkedBalance at h
  dsimp only at h
  split at h
  · rename_i large
    have hd := pow_dvd_pow (2 : ℕ) large
    change 2^((x-1)/y+1) * (x - (x-1)/y*y) = x+y at hb
    rw [← hb] at h
    exact (bne_iff_ne.mp h) (Nat.mod_eq_zero_of_dvd (hd.trans (dvd_mul_right _ _)))
  · exact (bne_iff_ne.mp h) hb

private def checkCore (m : ℕ) : Bool :=
  let total := m * fastCount m
  checkedBalance (total - fastSum m) (fastWeight m - total)

private theorem checkCore_sound {m : ℕ} (hm : m ≠ 0) (h : checkCore m = true) :
    ¬ coreBalance (candidate m) (deficit m) (properWeight m) := by
  unfold checkCore at h
  dsimp only at h
  rw [fastCount_eq hm, fastSum_eq hm, fastWeight_eq hm, w_split hm, Nat.add_sub_cancel_left] at h
  exact checkedBalance_sound h

private def checkBlock (b : ℕ) : Bool :=
  (List.range 128).all fun j => checkCore (3 + 2 * (128 * b + j))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked0 : checkBlock 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked1 : checkBlock 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked2 : checkBlock 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked3 : checkBlock 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked4 : checkBlock 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked5 : checkBlock 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked6 : checkBlock 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked7 : checkBlock 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked8 : checkBlock 8 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked9 : checkBlock 9 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked10 : checkBlock 10 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked11 : checkBlock 11 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked12 : checkBlock 12 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked13 : checkBlock 13 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked14 : checkBlock 14 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked15 : checkBlock 15 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked16 : checkBlock 16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked17 : checkBlock 17 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked18 : checkBlock 18 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked19 : checkBlock 19 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked20 : checkBlock 20 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked21 : checkBlock 21 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked22 : checkBlock 22 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked23 : checkBlock 23 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked24 : checkBlock 24 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked25 : checkBlock 25 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked26 : checkBlock 26 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked27 : checkBlock 27 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked28 : checkBlock 28 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked29 : checkBlock 29 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked30 : checkBlock 30 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked31 : checkBlock 31 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked32 : checkBlock 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked33 : checkBlock 33 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked34 : checkBlock 34 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked35 : checkBlock 35 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked36 : checkBlock 36 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked37 : checkBlock 37 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked38 : checkBlock 38 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked39 : checkBlock 39 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked40 : checkBlock 40 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked41 : checkBlock 41 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked42 : checkBlock 42 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked43 : checkBlock 43 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked44 : checkBlock 44 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked45 : checkBlock 45 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked46 : checkBlock 46 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked47 : checkBlock 47 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked48 : checkBlock 48 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked49 : checkBlock 49 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked50 : checkBlock 50 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked51 : checkBlock 51 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked52 : checkBlock 52 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked53 : checkBlock 53 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked54 : checkBlock 54 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked55 : checkBlock 55 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked56 : checkBlock 56 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked57 : checkBlock 57 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked58 : checkBlock 58 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked59 : checkBlock 59 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked60 : checkBlock 60 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked61 : checkBlock 61 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked62 : checkBlock 62 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked63 : checkBlock 63 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked64 : checkBlock 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked65 : checkBlock 65 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked66 : checkBlock 66 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked67 : checkBlock 67 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked68 : checkBlock 68 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked69 : checkBlock 69 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked70 : checkBlock 70 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked71 : checkBlock 71 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked72 : checkBlock 72 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked73 : checkBlock 73 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked74 : checkBlock 74 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked75 : checkBlock 75 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked76 : checkBlock 76 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked77 : checkBlock 77 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked78 : checkBlock 78 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked79 : checkBlock 79 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked80 : checkBlock 80 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked81 : checkBlock 81 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked82 : checkBlock 82 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked83 : checkBlock 83 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked84 : checkBlock 84 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked85 : checkBlock 85 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked86 : checkBlock 86 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked87 : checkBlock 87 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked88 : checkBlock 88 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked89 : checkBlock 89 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked90 : checkBlock 90 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked91 : checkBlock 91 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked92 : checkBlock 92 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked93 : checkBlock 93 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked94 : checkBlock 94 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked95 : checkBlock 95 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked96 : checkBlock 96 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked97 : checkBlock 97 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked98 : checkBlock 98 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked99 : checkBlock 99 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked100 : checkBlock 100 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked101 : checkBlock 101 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked102 : checkBlock 102 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked103 : checkBlock 103 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked104 : checkBlock 104 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked105 : checkBlock 105 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked106 : checkBlock 106 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked107 : checkBlock 107 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked108 : checkBlock 108 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked109 : checkBlock 109 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked110 : checkBlock 110 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked111 : checkBlock 111 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked112 : checkBlock 112 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked113 : checkBlock 113 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked114 : checkBlock 114 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked115 : checkBlock 115 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked116 : checkBlock 116 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked117 : checkBlock 117 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked118 : checkBlock 118 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked119 : checkBlock 119 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked120 : checkBlock 120 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked121 : checkBlock 121 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked122 : checkBlock 122 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked123 : checkBlock 123 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked124 : checkBlock 124 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked125 : checkBlock 125 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked126 : checkBlock 126 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked127 : checkBlock 127 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem blocks_checked (b : ℕ) (hb : b < 128) : checkBlock b = true := by
  interval_cases b
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93
  · exact checked94
  · exact checked95
  · exact checked96
  · exact checked97
  · exact checked98
  · exact checked99
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127

private theorem finite_cores {m : ℕ} (hm : 1 < m) (ho : Odd m) (hm' : m ≤ 32769) :
    ¬ coreBalance (candidate m) (deficit m) (properWeight m) := by
  let i := (m-3)/2
  let b := i/128
  let j := i%128
  have hb : b < 128 := by dsimp [b,i]; omega
  have hj : j < 128 := Nat.mod_lt _ (by decide)
  have hrepr : m = 3 + 2 * (128*b+j) := by
    obtain ⟨k,hk⟩ := ho
    dsimp [b,j,i]
    omega
  have h := List.all_eq_true.mp (blocks_checked b hb) j (List.mem_range.mpr hj)
  rw [← hrepr] at h
  exact checkCore_sound (by omega) h

/-- The exact candidate balance above the finite range for odd cores divisible by 3. -/
def H1 : Prop := ∀ m : ℕ, 32769 < m → Odd m → 3 ∣ m →
  candidate m < σ 0 m * (2 * Nat.log 2 (8 * (σ 0 m)^3) + 2) →
  m ≤ ((2^(candidate m+1)-1)*(candidate m+2)*(σ 0 m)^2)^((σ 0 m)-1) →
  ¬ coreBalance (candidate m) (deficit m) (properWeight m)

/-- The large odd cores with least prime factor at least 5, subject to its upper bound. -/
def H2 : Prop := ∀ m : ℕ, 32769 < m → Odd m → 5 ≤ m.minFac →
  m.minFac - 1 ≤ (σ 0 m - 1) * (candidate m + 1) →
  candidate m < σ 0 m * (2 * Nat.log 2 (8 * (σ 0 m)^3) + 2) →
  m ≤ ((2^(candidate m+1)-1)*(candidate m+2)*(σ 0 m)^2)^((σ 0 m)-1) →
  ¬ coreBalance (candidate m) (deficit m) (properWeight m)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 t m ho hm hcard
  change candidate m < _ → m ≤ _ → OeisA245212.a (2^(candidate m)*m) ≠ (σ 1 (2^(candidate m)*m) : ℤ)
  intro ha hbound he
  have hbalance := coreBalance_of_solution hm ho he
  by_cases small : m ≤ 32769
  · exact finite_cores hm ho small hbalance
  have ht : σ 0 m = t := (sigma_zero_apply m).trans hcard
  rw [← ht] at ha hbound
  by_cases h3 : 3 ∣ m
  · exact h1 m (by omega) ho h3 ha hbound hbalance
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hdiv := Nat.minFac_dvd m
  have h5 : 5 ≤ m.minFac := by
    have h2' := ho.not_two_dvd_nat
    have hnot4 : ¬ (4 : ℕ).Prime := by decide
    have hp2 := hp.two_le
    by_contra! hl
    rcases (show m.minFac = 2 ∨ m.minFac = 3 ∨ m.minFac = 4 by omega) with h | h | h
    · exact h2' (by simpa [h] using hdiv)
    · exact h3 (by simpa [h] using hdiv)
    · exact hnot4 (by simpa [h] using hp)
  exact h2 m (by omega) ho h5 (least_prime_for_candidate hm) ha hbound hbalance

end OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R1
