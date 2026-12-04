/-
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original Mathlib.NumberTheory.Bertrand authors: Patrick Stevens, Bolton Bailey.
The small-prime product estimate below adapts their proof.
-/
import OMAReductions.R_oeis_a374464_R1
import Mathlib.NumberTheory.Bertrand

/-!
# Squarefree members of OEIS A374464

Step: oeis-a374464.R1.H1
Credit: @ilakkmanoharan

A largest prime factor of a squarefree member forces an obstruction involving the
next prime. A binomial coefficient estimate and a finite chain of primes show
that for all primes p ≥ 5 the next prime plus one is strictly less than 2p.
Consequently the squarefree members are exactly 1, 2, 3 and 6.
-/

namespace A374Bertrand
section
open Real

/-- Applying Bertrand’s analytic inequality at one quarter of the argument absorbs
the cost of a possible exceptional prime in the binomial coefficient. -/
theorem augmented_real_bound {x : ℝ} (hx : 2048 ≤ x) :
    (x * (2*x)) * (2*x) ^ √(2*x) * 4 ^ (2*x/3) ≤ 4 ^ x := by
  have hx0 : 0 ≤ x := by linarith
  have base := Bertrand.real_main_inequality (x := x/4) (by linarith)
  have hxx : 2*(x/4) = x/2 := by ring
  rw [hxx] at base
  have split : (4:ℝ) ^ (x/4) = 4^(x/12) * 4^(x/2/3) := by
    rw [← Real.rpow_add (by norm_num : 0 < (4:ℝ))]; congr 1; ring
  rw [split] at base
  have small := (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (by norm_num : 0 < (4:ℝ)) _)).mp base
  have hxhalf : 0 < x/2 := by linarith
  have sqrt_scale : √(2*x) = 2 * √(x/2) := by
    rw [show 2*x = 4*(x/2) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]
    have hs : √(4:ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    rw [hs]
  have exp_scale : (((x/2) ^ √(x/2)) ^ (4:ℕ)) = ((x/2)^2) ^ √(2*x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxhalf.le, ← Real.rpow_natCast (x/2) 2,
        ← Real.rpow_mul hxhalf.le, sqrt_scale]
    congr 1; push_cast; ring
  have four_scale : ((4:ℝ) ^ (x/12)) ^ (4:ℕ) = 4 ^ (x/3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (4:ℝ))]
    congr 1; push_cast; ring
  have big := pow_le_pow_left₀ (by positivity : 0 ≤ x/4 * (x/2) ^ √(x/2)) small 4
  rw [mul_pow, exp_scale, four_scale] at big
  have hpoly2 : x*16 ≤ x^2 := by nlinarith [mul_nonneg hx0 (show 0 ≤ x-16 by linarith)]
  have hpoly : x*(2*x) ≤ (x/4)^4 := by
    have hh : 2*x ≤ (x/4)^2 := by nlinarith [hpoly2]
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 2*x) hh, sq_nonneg x]
  have hb : (2*x) ^ √(2*x) ≤ ((x/2)^2) ^ √(2*x) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [hpoly2]) (Real.sqrt_nonneg _)
  have hcombined := (mul_le_mul hpoly hb (by positivity) (by positivity)).trans big
  calc
    _ ≤ (4:ℝ) ^ (x/3) * 4 ^ (2*x/3) := mul_le_mul_of_nonneg_right hcombined (by positivity)
    _ = 4 ^ x := by rw [← Real.rpow_add (by norm_num : 0 < (4:ℝ))]; congr 1; ring

end

open Nat

private theorem small_product_le (n : ℕ) (n_large : 2 < n) :
    ∏ p ∈ Finset.range (2*n/3+1), p^(n.centralBinom.factorization p) ≤
    (2*n)^sqrt (2*n) * 4^(2*n/3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← this, ←
    Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

/-- Under failure of strict separation, only 2n−1 can contribute a large prime factor. -/
private theorem binomial_bound_exception (n : ℕ) (hn : 2 < n)
    (hno : ∀ p : ℕ, p.Prime → n < p → 2*n ≤ p+1) :
    n.centralBinom ≤ (2*n) * ((2*n)^sqrt (2*n) * 4^(2*n/3)) := by
  let e := 2*n-1
  let small := Finset.range (2*n/3+1)
  let f := fun x => x^(n.centralBinom.factorization x)
  have he : e ∉ small := by simp only [small, Finset.mem_range, e]; omega
  have hsub : insert e small ⊆ Finset.range (2*n+1) := by
    intro x hx
    simp only [Finset.mem_insert, small, Finset.mem_range, e] at hx ⊢
    omega
  have heq : (∏ p ∈ insert e small, f p) = n.centralBinom := by
    rw [← n.prod_pow_factorization_centralBinom]
    apply Finset.prod_subset hsub
    intro x hx hx'
    simp only [Finset.mem_insert, small, Finset.mem_range, e] at hx hx'
    by_cases hxp : x.Prime
    · have hxn : x ≤ n := by
        by_contra! h
        have bound := hno x hxp h
        have hneq : x ≠ 2*n := by
          intro hxe
          rw [hxe] at hxp
          exact (Nat.Prime.eq_one_or_self_of_dvd hxp 2 (dvd_mul_right 2 n)).elim (by omega) (by omega)
        omega
      dsimp only [f]
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hxn (by omega), pow_zero]
    · dsimp only [f]
      rw [factorization_eq_zero_of_not_prime _ hxp, pow_zero]
  rw [← heq, Finset.prod_insert he]
  apply Nat.mul_le_mul
  · exact pow_factorization_choose_le (by omega)
  · exact small_product_le n hn

private theorem augmented_nat_bound {n : ℕ} (hn : 2048 ≤ n) :
    (n * (2*n)) * (2*n) ^ sqrt (2*n) * 4 ^ (2*n/3) ≤ 4^n := by
  rw [← @cast_le ℝ]
  simp only [cast_mul, cast_pow, ← Real.rpow_natCast, cast_ofNat]
  refine _root_.trans ?_ (augmented_real_bound (by exact_mod_cast hn))
  gcongr
  · have n2_pos : 0 < 2 * n := by omega
    exact mod_cast n2_pos
  · exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact cast_div_le.trans (by norm_cast)

theorem prime_in_short_doubling_interval (n : ℕ) (hn : 2048 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p+1 < 2*n := by
  by_contra! hno
  have hb := binomial_bound_exception n (by omega) hno
  have hl := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hu := augmented_nat_bound hn
  have h := Nat.mul_le_mul_left n hb
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h
  omega

open OMA.S_oeis_a374464
theorem nextPrime_le_of_prime_gt {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r) :
    nextPrime p ≤ r := by
  unfold nextPrime
  have hcount : Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime r :=
    Nat.succ_le_of_lt (Nat.count_strict_mono hp hpr)
  calc
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime r) :=
      (Nat.nth_monotone Nat.infinite_setOfPred_prime) hcount
    _ = r := Nat.nth_count hr

theorem nextPrime_gap_for_all_primes {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    nextPrime p + 1 < 2*p := by
  have h : ∃ q : ℕ, q.Prime ∧ p < q ∧ q+1 < 2*p := by
    by_cases hlarge : 2048 ≤ p
    · exact prime_in_short_doubling_interval p hlarge
    · -- Finite prime chain with strict overlap covers 5 through 2047.
      by_cases h : p < 7
      · exact ⟨7, by norm_num, h, by omega⟩
      by_cases h : p < 11
      · exact ⟨11, by norm_num, h, by omega⟩
      by_cases h : p < 17
      · exact ⟨17, by norm_num, h, by omega⟩
      by_cases h : p < 29
      · exact ⟨29, by norm_num, h, by omega⟩
      by_cases h : p < 53
      · exact ⟨53, by norm_num, h, by omega⟩
      by_cases h : p < 97
      · exact ⟨97, by norm_num, h, by omega⟩
      by_cases h : p < 181
      · exact ⟨181, by norm_num, h, by omega⟩
      by_cases h : p < 347
      · exact ⟨347, by norm_num, h, by omega⟩
      by_cases h : p < 673
      · exact ⟨673, by norm_num, h, by omega⟩
      by_cases h : p < 1301
      · exact ⟨1301, by norm_num, h, by omega⟩
      exact ⟨2503, by norm_num, by omega, by omega⟩
  obtain ⟨q,hq,hpq,hgap⟩ := h
  have := nextPrime_le_of_prime_gt hp hq hpq
  omega

end A374Bertrand

namespace A374SquarefreeExact
open OMA.S_oeis_a374464
open OMA.R_oeis_a374464_R1 (prime_lt_nextPrime nextPrime_prime oddPart_dvd nextPrime_inj)
open A374Bertrand (nextPrime_le_of_prime_gt)
open scoped Function

theorem lt_shift {n : ℕ} (hn : 1 < n) : n < A003961 n := by
  have hn0 : n ≠ 0 := by omega
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn0
    _ < A003961 n := by
      unfold A003961
      rw [Nat.prod_factorization_eq_prod_primeFactors]
      apply Finset.prod_lt_prod
      · intro p hp
        exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      · intro p hp
        exact Nat.pow_le_pow_left (prime_lt_nextPrime (Nat.prime_of_mem_primeFactors hp)).le _
      · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
        refine ⟨p, hp, ?_⟩
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hpos : 0 < n.factorization p :=
          hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
        exact Nat.pow_lt_pow_left (prime_lt_nextPrime hprime) (Nat.ne_of_gt hpos)

theorem member_oddPart_dvd_sigma {k : ℕ} (hk : k ∈ S) :
    oddPart k ∣ ArithmeticFunction.sigma 1 (A003961 k) := by
  rw [hk.2]
  exact oddPart_dvd _

theorem sigma_eq_pow_mul_oddPart {k : ℕ} (hk : k ∈ S) :
    ArithmeticFunction.sigma 1 (A003961 k) =
      2 ^ padicValNat 2 (ArithmeticFunction.sigma 1 (A003961 k)) * oddPart k := by
  rw [hk.2]
  symm
  simpa only [oddPart, Nat.factorization_def _ Nat.prime_two] using
    Nat.ordProj_mul_ordCompl_eq_self (ArithmeticFunction.sigma 1 (A003961 k)) 2

theorem le_sigma_one (n : ℕ) : n ≤ ArithmeticFunction.sigma 1 n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun x : ℕ => x)
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)

lemma nextPrime_two : nextPrime 2 = 3 := by
  unfold nextPrime
  have hcount : Nat.count Nat.Prime 2 = 0 := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 0
  rw [hcount]
  norm_num only [zero_add]
  exact Nat.nth_prime_one_eq_three

lemma shift_two_pow (a : ℕ) : A003961 (2 ^ a) = 3 ^ a := by
  unfold A003961
  rw [Nat.Prime.factorization_pow Nat.prime_two]
  rw [Finsupp.prod_single_index]
  · rw [nextPrime_two]
  · simp

theorem valuation_two_increases {k : ℕ} (hk : k ∈ S) (hk1 : 1 < k) :
    padicValNat 2 k < padicValNat 2 (ArithmeticFunction.sigma 1 (A003961 k)) := by
  have hdecomp : 2 ^ padicValNat 2 k * oddPart k = k := by
    simpa only [oddPart, Nat.factorization_def _ Nat.prime_two] using
      Nat.ordProj_mul_ordCompl_eq_self k 2
  have hoddpos : 0 < oddPart k := by
    by_contra hn
    have : oddPart k = 0 := by omega
    simp [this] at hdecomp
    omega
  have hsigma : k < ArithmeticFunction.sigma 1 (A003961 k) :=
    lt_of_lt_of_le (lt_shift hk1) (le_sigma_one (A003961 k))
  have heq := sigma_eq_pow_mul_oddPart hk
  have hsigma' : 2 ^ padicValNat 2 k * oddPart k <
      2 ^ padicValNat 2 (ArithmeticFunction.sigma 1 (A003961 k)) * oddPart k := by
    calc
      _ = k := hdecomp
      _ < ArithmeticFunction.sigma 1 (A003961 k) := hsigma
      _ = _ := heq
  have hpows : 2 ^ padicValNat 2 k <
      2 ^ padicValNat 2 (ArithmeticFunction.sigma 1 (A003961 k)) := by
    exact (Nat.mul_lt_mul_right hoddpos).mp hsigma'
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpows

theorem sigma_eq_two_pow_mul_self {k : ℕ} (hk : k ∈ S) (hk1 : 1 < k) :
    ∃ t : ℕ, 1 ≤ t ∧ ArithmeticFunction.sigma 1 (A003961 k) = 2 ^ t * k := by
  let a := padicValNat 2 k
  let b := padicValNat 2 (ArithmeticFunction.sigma 1 (A003961 k))
  have hab : a < b := valuation_two_increases hk hk1
  refine ⟨b - a, by omega, ?_⟩
  have hdecomp : 2 ^ a * oddPart k = k := by
    simpa only [a, oddPart, Nat.factorization_def _ Nat.prime_two] using
      Nat.ordProj_mul_ordCompl_eq_self k 2
  have hexp : b - a + a = b := Nat.sub_add_cancel hab.le
  calc
    ArithmeticFunction.sigma 1 (A003961 k) = 2 ^ b * oddPart k := sigma_eq_pow_mul_oddPart hk
    _ = 2 ^ (b - a + a) * oddPart k := by rw [hexp]
    _ = 2 ^ (b - a) * k := by rw [pow_add, mul_assoc, hdecomp]

theorem member_iff_sigma_eq_two_pow_mul_self {k : ℕ} (hk1 : 1 < k) :
    k ∈ S ↔ ∃ t : ℕ, 1 ≤ t ∧ ArithmeticFunction.sigma 1 (A003961 k) = 2 ^ t * k := by
  constructor
  · intro hk
    exact sigma_eq_two_pow_mul_self hk hk1
  · rintro ⟨t, ht, hσ⟩
    refine ⟨by omega, ?_⟩
    rw [hσ]
    simpa only [oddPart, Nat.factorization_def _ Nat.prime_two] using
      (Nat.ordCompl_self_pow_mul k t Nat.prime_two).symm

theorem one_mem : 1 ∈ S := by
  norm_num [OMA.S_oeis_a374464.S, oddPart, A003961, ArithmeticFunction.sigma_one_apply]

theorem shift_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    A003961 (m * n) = A003961 m * A003961 n := by
  unfold A003961
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => by simp [pow_add])

theorem nextPrime_three : nextPrime 3 = 5 := by
  unfold nextPrime
  have hcount : Nat.count Nat.Prime 3 = 1 := by
    rw [← Nat.nth_prime_one_eq_three]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 1
  rw [hcount]
  exact Nat.nth_prime_two_eq_five

theorem shift_three : A003961 3 = 5 := by
  unfold A003961
  rw [Nat.Prime.factorization Nat.prime_three]
  rw [Finsupp.prod_single_index]
  · simp [nextPrime_three]
  · simp

theorem two_mem : 2 ∈ S := by
  apply (member_iff_sigma_eq_two_pow_mul_self (by norm_num)).mpr
  refine ⟨1, by norm_num, ?_⟩
  have hshift : A003961 2 = 3 := by simpa using shift_two_pow 1
  rw [hshift]
  rw [ArithmeticFunction.sigma_one_apply]
  decide

theorem three_mem : 3 ∈ S := by
  apply (member_iff_sigma_eq_two_pow_mul_self (by norm_num)).mpr
  refine ⟨1, by norm_num, ?_⟩
  rw [shift_three]
  rw [ArithmeticFunction.sigma_one_apply]
  decide

theorem six_mem : 6 ∈ S := by
  apply (member_iff_sigma_eq_two_pow_mul_self (by norm_num)).mpr
  refine ⟨2, by norm_num, ?_⟩
  have hshift : A003961 2 = 3 := by simpa using shift_two_pow 1
  have hsix : A003961 6 = 15 := by
    have := shift_mul (m := 2) (n := 3) (by norm_num) (by norm_num)
    norm_num [hshift, shift_three] at this ⊢
    exact this
  rw [hsix]
  rw [ArithmeticFunction.sigma_one_apply]
  decide

lemma shift_squarefree_product {n : ℕ} (hn : Squarefree n) :
    A003961 n = ∏ p ∈ n.primeFactors, nextPrime p := by
  unfold A003961
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), pow_one]

lemma sigma_shift_squarefree_product {n : ℕ} (hn : Squarefree n) :
    ArithmeticFunction.sigma 1 (A003961 n) =
      ∏ p ∈ n.primeFactors, (nextPrime p + 1) := by
  rw [shift_squarefree_product hn]
  rw [ArithmeticFunction.IsMultiplicative.map_prod nextPrime ArithmeticFunction.isMultiplicative_sigma]
  · apply Finset.prod_congr rfl
    intro p hp
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (nextPrime_prime p) (i := 1))
  · intro p hp q hq hpq
    apply (Nat.coprime_primes (nextPrime_prime p) (nextPrime_prime q)).mpr
    intro heq
    exact hpq (nextPrime_inj (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) heq)

lemma max_large_prime_impossible
    {n p : ℕ} (gap : nextPrime p + 1 < 2 * p) (hn : n ∈ S) (hsq : Squarefree n) (hp : p ∈ n.primeFactors)
    (hmax : ∀ r ∈ n.primeFactors, r ≤ p) (hp5 : 5 ≤ p) : False := by
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := hpprime.odd_of_ne_two (by omega)
  have hn2 : ¬ 2 ∣ p := fun h => (Nat.not_even_iff_odd.mpr hpodd) (even_iff_two_dvd.mpr h)
  have hd : p ∣ oddPart n := by
    simpa only [oddPart, Nat.factorization_def _ Nat.prime_two] using
      (Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_of_mem_primeFactors hp) hn2)
  have hs : p ∣ ArithmeticFunction.sigma 1 (A003961 n) :=
    hd.trans (member_oddPart_dvd_sigma hn)
  rw [sigma_shift_squarefree_product hsq] at hs
  obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hpprime.prime _).mp hs
  have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrmax := hmax r hr
  have hlt : nextPrime r + 1 < 2 * p := by
    rcases lt_or_eq_of_le hrmax with h | h
    · have := nextPrime_le_of_prime_gt hrprime hpprime h
      omega
    · simpa [h] using gap
  have hne : nextPrime r ≠ 2 := by
    have hgt := prime_lt_nextPrime hrprime
    have htwo := hrprime.two_le
    omega
  have heven : 2 ∣ nextPrime r + 1 := by
    have ho := (nextPrime_prime r).odd_of_ne_two hne
    exact even_iff_two_dvd.mp ho.add_one
  have hmul : 2 * p ∣ nextPrime r + 1 :=
    hpodd.coprime_two_left.mul_dvd_of_dvd_of_dvd heven hpr
  have hpos : 0 < nextPrime r + 1 := by omega
  have hle := Nat.le_of_dvd hpos hmul
  omega

lemma squarefree_member_dvd_six
    (gap : ∀ p : ℕ, p.Prime → 5 ≤ p → nextPrime p + 1 < 2 * p)
    {n : ℕ} (hn : n ∈ S) (hsq : Squarefree n) : n ∣ 6 := by
  have hsmall : ∀ p ∈ n.primeFactors, p ≤ 3 := by
    intro p hp
    by_contra h
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp4 : p ≠ 4 := by
      intro heq
      subst p
      exact (by decide : ¬ Nat.Prime 4) hpprime
    have hp5 : 5 ≤ p := by omega
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image n.primeFactors id ⟨p, hp⟩
    have hpq : p ≤ q := hmax p hp
    have hq5 : 5 ≤ q := by omega
    exact max_large_prime_impossible (gap q (Nat.prime_of_mem_primeFactors hq) hq5) hn hsq hq hmax hq5
  have hsubset : n.primeFactors ⊆ (6 : ℕ).primeFactors := by
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hple := hsmall p hp
    have hp2 := hpprime.two_le
    have hcases : p = 2 ∨ p = 3 := by omega
    rcases hcases with rfl | rfl
    · exact Nat.prime_two.mem_primeFactors (by decide) (by decide)
    · exact Nat.prime_three.mem_primeFactors (by decide) (by decide)
  calc
    n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ ∣ ∏ p ∈ (6 : ℕ).primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ id hsubset
    _ = 6 := by
      apply Nat.prod_primeFactors_of_squarefree
      have hsix : Squarefree (2 * 3 : ℕ) :=
        (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
          ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
      norm_num at hsix ⊢
      exact hsix

theorem squarefree_member_four_options
    (gap : ∀ p : ℕ, p.Prime → 5 ≤ p → nextPrime p + 1 < 2 * p)
    {n : ℕ} (hn : n ∈ S) (hsq : Squarefree n) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by
  have hdvd := squarefree_member_dvd_six gap hn hsq
  have hpos := hn.1
  have hle : n ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases n <;> norm_num at *

theorem squarefree_member_iff
    (gap : ∀ p : ℕ, p.Prime → 5 ≤ p → nextPrime p + 1 < 2 * p)
    (n : ℕ) :
    (n ∈ S ∧ Squarefree n) ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by
  constructor
  · rintro ⟨hn, hsq⟩
    exact squarefree_member_four_options gap hn hsq
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨one_mem, squarefree_one⟩
    · exact ⟨two_mem, Nat.prime_two.squarefree⟩
    · exact ⟨three_mem, Nat.prime_three.squarefree⟩
    · refine ⟨six_mem, ?_⟩
      have hsix : Squarefree (2 * 3 : ℕ) :=
        (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
          ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
      norm_num at hsix ⊢
      exact hsix

theorem squarefree_member_exact (n : ℕ) :
    (n ∈ S ∧ Squarefree n) ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 :=
  squarefree_member_iff (fun _ hp h5 => A374Bertrand.nextPrime_gap_for_all_primes hp h5) n

theorem squarefree_members_finite : {n : ℕ | n ∈ S ∧ Squarefree n}.Finite := by
  apply (Set.finite_Iic 6).subset
  intro n hn
  rcases (squarefree_member_exact n).mp hn with rfl | rfl | rfl | rfl <;> decide

end A374SquarefreeExact

theorem OMA.solution : OMA.R_oeis_a374464_R1.H1 :=
  A374SquarefreeExact.squarefree_members_finite
