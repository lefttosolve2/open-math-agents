import OMAReductions.R_mo_315770_R1_H2_R1
import Mathlib

-- Reduction mo-315770.R1.H2.R1.H2.R1 of step mo-315770.R1.H2.R1.H2 (MathOverflow 315770, the remaining
-- hard case of reduction mo-315770.R1.H2.R1). Each H becomes its own step once this file is accepted.
--
-- What main proves outright: the step for every n in one of these families (p, q, r, s, a, b, c, e odd
-- primes): 2^a p q (a >= 3), 4 p q r, 2 p q^2, 4 p q^2, 2 p q r^2, p q r s, p q r^2, p q^2 r^2, p q r s^2.
-- Method for each family: the divisor sum is an explicit finite expression, antitone in each prime; a case
-- tree over the primes (exact thresholds found with rational arithmetic, rechecked by norm_num) places it
-- strictly between two consecutive integers. For 2^a p q a tail bound in a handles every exponent.
--
-- What is left (the same hypotheses as the step, minus the families above):
--   H1: odd n. Below 4*10^6, 17 values remain: shapes p q r^k (k >= 3), p q r s t, p q r s^k (k >= 3).
--   H2: even n. Below 4*10^6, 8 values remain: shapes 2 p q^k (k >= 3), 2 p q r s, 8 p q^2.
--
-- Tested: the step has no counterexample for 1 <= n < 6*10^10 (float search, near hits checked exactly).
-- H1 and H2 are sub-cases of the step, so they are tested on the same range.
--
-- Source: Z.-W. Sun, MathOverflow 315770, conjecture (i); open.

namespace OMA315770F1

open Finset





theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem exact_form (a p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 ≤ p) (hpq : p < q) :
    ∑ d ∈ (2 ^ a * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * p + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * q + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * ((p * q)) + 1)) : ℚ)) : ℚ) := by
  have hp2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have hq2 : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  have hpq' : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hc : (2 ^ a).Coprime (p * q) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right hp2.symm hq2.symm)
  have h1p : (1 : ℕ) ≠ p := by omega
  have h1q : (1 : ℕ) ≠ q := by omega
  rw [Nat.mul_assoc, sum_div_mul hc, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [sum_div_mul hpq', hp.divisors, hq.divisors, Finset.sum_pair h1p, Finset.sum_pair h1q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem T_tail (x : ℚ) (hx : 0 < x) (a : ℕ) (ha : 2 ≤ a) :
    ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) + 1 / ((2 : ℚ) ^ a * x) ≤ ((1 / (x + 1) + 1 / (2 * x + 1) + 1 / (4 * x + 1) + 1 / (4 * x)) : ℚ) := by
  induction a, ha using Nat.le_induction with
  | base =>
    apply le_of_eq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  | succ n hn ih =>
    have key : 1 / ((2 : ℚ) ^ (n + 1) * x + 1) + 1 / ((2 : ℚ) ^ (n + 1) * x)
        ≤ 1 / ((2 : ℚ) ^ n * x) := by
      have hy : 0 < (2 : ℚ) ^ n * x := by positivity
      have e : (2 : ℚ) ^ (n + 1) * x = 2 * ((2 : ℚ) ^ n * x) := by ring
      rw [e]
      generalize (2 : ℚ) ^ n * x = y at hy ⊢
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) hy]
      nlinarith
    have hs : ((∑ i ∈ range (((n + 1)) + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) = ((∑ i ∈ range (n + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) + 1 / ((2 : ℚ) ^ (n + 1) * x + 1) := by
      rw [Finset.sum_range_succ]
    rw [hs]
    linarith

theorem T_lt (x : ℚ) (hx : 0 < x) (a : ℕ) (ha : 2 ≤ a) : ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) < ((1 / (x + 1) + 1 / (2 * x + 1) + 1 / (4 * x + 1) + 1 / (4 * x)) : ℚ) := by
  have h := T_tail x hx a ha
  have : 0 < 1 / ((2 : ℚ) ^ a * x) := by positivity
  linarith

theorem T_mono (x : ℚ) (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) : ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) ≤ ((∑ i ∈ range (b + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
    (fun i _ _ => by positivity)

theorem T_nonneg (x : ℚ) (hx : 0 ≤ x) (a : ℕ) : 0 ≤ ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) := by
  exact Finset.sum_nonneg (fun i _ => by positivity)

theorem C_anti {x y : ℚ} (hx : 0 < x) (hxy : x ≤ y) : ((1 / (y + 1) + 1 / (2 * y + 1) + 1 / (4 * y + 1) + 1 / (4 * y)) : ℚ) ≤ ((1 / (x + 1) + 1 / (2 * x + 1) + 1 / (4 * x + 1) + 1 / (4 * x)) : ℚ) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 : 1 / (y + 1) ≤ 1 / (x + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1 / (2 * y + 1) ≤ 1 / (2 * x + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 1 / (4 * y + 1) ≤ 1 / (4 * x + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 : 1 / (4 * y) ≤ 1 / (4 * x) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem S_lt_U (x y : ℚ) (hx : 0 < x) (hy : 0 < y) (a : ℕ) (ha : 2 ≤ a) : ((((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * y + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * ((x * y)) + 1)) : ℚ)) : ℚ) < ((((1 / (1 + 1) + 1 / (2 * 1 + 1) + 1 / (4 * 1 + 1) + 1 / (4 * 1)) : ℚ) + ((1 / (x + 1) + 1 / (2 * x + 1) + 1 / (4 * x + 1) + 1 / (4 * x)) : ℚ) + ((1 / (y + 1) + 1 / (2 * y + 1) + 1 / (4 * y + 1) + 1 / (4 * y)) : ℚ) + ((1 / (((x * y)) + 1) + 1 / (2 * ((x * y)) + 1) + 1 / (4 * ((x * y)) + 1) + 1 / (4 * ((x * y)))) : ℚ)) : ℚ) := by
  have := T_lt 1 one_pos a ha
  have := T_lt x hx a ha
  have := T_lt y hy a ha
  have := T_lt (x * y) (mul_pos hx hy) a ha
  linarith

theorem U_anti {x y x' y' : ℚ} (hx : 0 < x) (hy : 0 < y) (hxx : x ≤ x') (hyy : y ≤ y') :
    ((((1 / (1 + 1) + 1 / (2 * 1 + 1) + 1 / (4 * 1 + 1) + 1 / (4 * 1)) : ℚ) + ((1 / (x' + 1) + 1 / (2 * x' + 1) + 1 / (4 * x' + 1) + 1 / (4 * x')) : ℚ) + ((1 / (y' + 1) + 1 / (2 * y' + 1) + 1 / (4 * y' + 1) + 1 / (4 * y')) : ℚ) + ((1 / (((x' * y')) + 1) + 1 / (2 * ((x' * y')) + 1) + 1 / (4 * ((x' * y')) + 1) + 1 / (4 * ((x' * y')))) : ℚ)) : ℚ) ≤ ((((1 / (1 + 1) + 1 / (2 * 1 + 1) + 1 / (4 * 1 + 1) + 1 / (4 * 1)) : ℚ) + ((1 / (x + 1) + 1 / (2 * x + 1) + 1 / (4 * x + 1) + 1 / (4 * x)) : ℚ) + ((1 / (y + 1) + 1 / (2 * y + 1) + 1 / (4 * y + 1) + 1 / (4 * y)) : ℚ) + ((1 / (((x * y)) + 1) + 1 / (2 * ((x * y)) + 1) + 1 / (4 * ((x * y)) + 1) + 1 / (4 * ((x * y)))) : ℚ)) : ℚ) := by
  have := C_anti hx hxx
  have := C_anti hy hyy
  have := C_anti (mul_pos hx hy) (mul_le_mul hxx hyy hy.le (by linarith))
  linarith

theorem S_mono (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) {a b : ℕ} (hab : a ≤ b) :
    ((((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * y + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * ((x * y)) + 1)) : ℚ)) : ℚ) ≤ ((((∑ i ∈ range (b + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (b + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) + ((∑ i ∈ range (b + 1), 1 / ((2 : ℚ) ^ i * y + 1)) : ℚ) + ((∑ i ∈ range (b + 1), 1 / ((2 : ℚ) ^ i * ((x * y)) + 1)) : ℚ)) : ℚ) := by
  have := T_mono 1 zero_le_one hab
  have := T_mono x hx hab
  have := T_mono y hy hab
  have := T_mono (x * y) (mul_nonneg hx hy) hab
  linarith

theorem S_gt_one (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℕ) (ha : 3 ≤ a) : 1 < ((((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * x + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * y + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * ((x * y)) + 1)) : ℚ)) : ℚ) := by
  have h1 := T_mono 1 zero_le_one ha
  have h3 : ((∑ i ∈ range (3 + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 9 := by
    norm_num [Finset.sum_range_succ]
  have := T_nonneg x hx a
  have := T_nonneg y hy a
  have := T_nonneg (x * y) (mul_nonneg hx hy) a
  rw [h3] at h1
  linarith

theorem between (s : ℚ) (m : ℤ) (h1 : (m : ℚ) < s) (h2 : s < m + 1) (z : ℤ) : s ≠ z := by
  rintro rfl
  have a1 : m < z := by exact_mod_cast h1
  have a2 : z < m + 1 := by exact_mod_cast h2
  omega

theorem U57 : ((((1 / (1 + 1) + 1 / (2 * 1 + 1) + 1 / (4 * 1 + 1) + 1 / (4 * 1)) : ℚ) + ((1 / (5 + 1) + 1 / (2 * 5 + 1) + 1 / (4 * 5 + 1) + 1 / (4 * 5)) : ℚ) + ((1 / (7 + 1) + 1 / (2 * 7 + 1) + 1 / (4 * 7 + 1) + 1 / (4 * 7)) : ℚ) + ((1 / (((5 * 7)) + 1) + 1 / (2 * ((5 * 7)) + 1) + 1 / (4 * ((5 * 7)) + 1) + 1 / (4 * ((5 * 7)))) : ℚ)) : ℚ) < 2 := by norm_num

theorem U317 : ((((1 / (1 + 1) + 1 / (2 * 1 + 1) + 1 / (4 * 1 + 1) + 1 / (4 * 1)) : ℚ) + ((1 / (3 + 1) + 1 / (2 * 3 + 1) + 1 / (4 * 3 + 1) + 1 / (4 * 3)) : ℚ) + ((1 / (17 + 1) + 1 / (2 * 17 + 1) + 1 / (4 * 17 + 1) + 1 / (4 * 17)) : ℚ) + ((1 / (((3 * 17)) + 1) + 1 / (2 * ((3 * 17)) + 1) + 1 / (4 * ((3 * 17)) + 1) + 1 / (4 * ((3 * 17)))) : ℚ)) : ℚ) < 2 := by norm_num

theorem U35 : ((((1 / (1 + 1) + 1 / (2 * 1 + 1) + 1 / (4 * 1 + 1) + 1 / (4 * 1)) : ℚ) + ((1 / (3 + 1) + 1 / (2 * 3 + 1) + 1 / (4 * 3 + 1) + 1 / (4 * 3)) : ℚ) + ((1 / (5 + 1) + 1 / (2 * 5 + 1) + 1 / (4 * 5 + 1) + 1 / (4 * 5)) : ℚ) + ((1 / (((3 * 5)) + 1) + 1 / (2 * ((3 * 5)) + 1) + 1 / (4 * ((3 * 5)) + 1) + 1 / (4 * ((3 * 5)))) : ℚ)) : ℚ) < 3 := by norm_num

theorem up3 (y : ℚ) (hy : 5 ≤ y) (a : ℕ) (ha : 2 ≤ a) : ((((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * 3 + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * y + 1)) : ℚ) + ((∑ i ∈ range (a + 1), 1 / ((2 : ℚ) ^ i * ((3 * y)) + 1)) : ℚ)) : ℚ) < 3 := by
  have := S_lt_U 3 y (by norm_num) (by linarith) a ha
  have := U_anti (x := 3) (y := 5) (by norm_num) (by norm_num) le_rfl hy
  linarith [U35]

theorem v353 : 2 < ((((∑ i ∈ range (3 + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (3 + 1), 1 / ((2 : ℚ) ^ i * 3 + 1)) : ℚ) + ((∑ i ∈ range (3 + 1), 1 / ((2 : ℚ) ^ i * 5 + 1)) : ℚ) + ((∑ i ∈ range (3 + 1), 1 / ((2 : ℚ) ^ i * ((3 * 5)) + 1)) : ℚ)) : ℚ) := by norm_num [Finset.sum_range_succ]
theorem v373 : ((((∑ i ∈ range (3 + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (3 + 1), 1 / ((2 : ℚ) ^ i * 3 + 1)) : ℚ) + ((∑ i ∈ range (3 + 1), 1 / ((2 : ℚ) ^ i * 7 + 1)) : ℚ) + ((∑ i ∈ range (3 + 1), 1 / ((2 : ℚ) ^ i * ((3 * 7)) + 1)) : ℚ)) : ℚ) < 2 := by norm_num [Finset.sum_range_succ]
theorem v374 : 2 < ((((∑ i ∈ range (4 + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (4 + 1), 1 / ((2 : ℚ) ^ i * 3 + 1)) : ℚ) + ((∑ i ∈ range (4 + 1), 1 / ((2 : ℚ) ^ i * 7 + 1)) : ℚ) + ((∑ i ∈ range (4 + 1), 1 / ((2 : ℚ) ^ i * ((3 * 7)) + 1)) : ℚ)) : ℚ) := by norm_num [Finset.sum_range_succ]
theorem v3114 : ((((∑ i ∈ range (4 + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (4 + 1), 1 / ((2 : ℚ) ^ i * 3 + 1)) : ℚ) + ((∑ i ∈ range (4 + 1), 1 / ((2 : ℚ) ^ i * 11 + 1)) : ℚ) + ((∑ i ∈ range (4 + 1), 1 / ((2 : ℚ) ^ i * ((3 * 11)) + 1)) : ℚ)) : ℚ) < 2 := by norm_num [Finset.sum_range_succ]
theorem v3115 : 2 < ((((∑ i ∈ range (5 + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (5 + 1), 1 / ((2 : ℚ) ^ i * 3 + 1)) : ℚ) + ((∑ i ∈ range (5 + 1), 1 / ((2 : ℚ) ^ i * 11 + 1)) : ℚ) + ((∑ i ∈ range (5 + 1), 1 / ((2 : ℚ) ^ i * ((3 * 11)) + 1)) : ℚ)) : ℚ) := by norm_num [Finset.sum_range_succ]
theorem v3136 : ((((∑ i ∈ range (6 + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (6 + 1), 1 / ((2 : ℚ) ^ i * 3 + 1)) : ℚ) + ((∑ i ∈ range (6 + 1), 1 / ((2 : ℚ) ^ i * 13 + 1)) : ℚ) + ((∑ i ∈ range (6 + 1), 1 / ((2 : ℚ) ^ i * ((3 * 13)) + 1)) : ℚ)) : ℚ) < 2 := by norm_num [Finset.sum_range_succ]
theorem v3137 : 2 < ((((∑ i ∈ range (7 + 1), 1 / ((2 : ℚ) ^ i * 1 + 1)) : ℚ) + ((∑ i ∈ range (7 + 1), 1 / ((2 : ℚ) ^ i * 3 + 1)) : ℚ) + ((∑ i ∈ range (7 + 1), 1 / ((2 : ℚ) ^ i * 13 + 1)) : ℚ) + ((∑ i ∈ range (7 + 1), 1 / ((2 : ℚ) ^ i * ((3 * 13)) + 1)) : ℚ)) : ℚ) := by norm_num [Finset.sum_range_succ]

theorem not_int_of_two_pow_mul_prime_mul_prime (a p q : ℕ) (ha : 3 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 ≤ p) (hpq : p < q) (z : ℤ) :
    ∑ d ∈ (2 ^ a * p * q).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  rw [exact_form a p q hp hq h3 hpq]
  have hP : (3 : ℚ) ≤ p := by exact_mod_cast h3
  have hQ : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  have h1 := S_gt_one (p : ℚ) q (by positivity) (by positivity) a ha
  have ha2 : 2 ≤ a := by omega
  by_cases h5 : 5 ≤ p
  · have hq6 : q ≠ 6 := by
      rintro rfl
      norm_num at hq
    have hq7 : 7 ≤ q := by omega
    have hP5 : (5 : ℚ) ≤ p := by exact_mod_cast h5
    have hQ7 : (7 : ℚ) ≤ q := by exact_mod_cast hq7
    have u1 := S_lt_U p q (by linarith) (by linarith) a ha2
    have u2 := U_anti (x := 5) (y := 7) (by norm_num) (by norm_num) hP5 hQ7
    exact between _ 1 (by push_cast; linarith) (by push_cast; linarith [U57]) z
  · have hp4 : p ≠ 4 := by
      rintro rfl
      norm_num at hp
    have hp3 : p = 3 := by omega
    subst hp3
    by_cases h17 : 17 ≤ q
    · have hQ17 : (17 : ℚ) ≤ q := by exact_mod_cast h17
      have u1 := S_lt_U ((3 : ℕ) : ℚ) q (by norm_num) (by linarith) a ha2
      have u2 := U_anti (x := 3) (y := 17) (by norm_num) (by norm_num) hP hQ17
      simp only [Nat.cast_ofNat] at u1 u2 h1 ⊢
      exact between _ 1 (by push_cast; linarith) (by push_cast; linarith [U317]) z
    · have hq3 : 3 < q := hpq
      have hq17 : q < 17 := by omega
      clear h1 hQ
      interval_cases q <;> norm_num at hq <;> simp only [Nat.cast_ofNat]
      · exact between _ 2 (by have := S_mono 3 5 (by norm_num) (by norm_num) ha
                              push_cast; linarith [v353])
          (by push_cast; linarith [up3 5 (by norm_num) a ha2]) z
      · rcases Nat.lt_or_ge a 4 with h | h
        · have : a = 3 := by omega
          subst this
          have := S_gt_one 3 7 (by norm_num) (by norm_num) 3 le_rfl
          exact between _ 1 (by push_cast; linarith) (by push_cast; linarith [v373]) z
        · exact between _ 2 (by have := S_mono 3 7 (by norm_num) (by norm_num) h
                                push_cast; linarith [v374])
            (by push_cast; linarith [up3 7 (by norm_num) a ha2]) z
      · rcases Nat.lt_or_ge a 5 with h | h
        · have := S_gt_one 3 11 (by norm_num) (by norm_num) a ha
          have := S_mono 3 11 (by norm_num) (by norm_num) (show a ≤ 4 by omega)
          exact between _ 1 (by push_cast; linarith) (by push_cast; linarith [v3114]) z
        · exact between _ 2 (by have := S_mono 3 11 (by norm_num) (by norm_num) h
                                push_cast; linarith [v3115])
            (by push_cast; linarith [up3 11 (by norm_num) a ha2]) z
      · rcases Nat.lt_or_ge a 7 with h | h
        · have := S_gt_one 3 13 (by norm_num) (by norm_num) a ha
          have := S_mono 3 13 (by norm_num) (by norm_num) (show a ≤ 6 by omega)
          exact between _ 1 (by push_cast; linarith) (by push_cast; linarith [v3136]) z
        · exact between _ 2 (by have := S_mono 3 13 (by norm_num) (by norm_num) h
                                push_cast; linarith [v3137])
            (by push_cast; linarith [up3 13 (by norm_num) a ha2]) z

end OMA315770F1

-- n = 4 p q r with odd primes p < q < r: the sum of 1/(d+1) over the 24 divisors is not an integer.
-- The sum is ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (4 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1)) : ℚ) (explicit), antitone in each variable; 1 < ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((((terms 1, 2, 4)) : ℚ) + 1) + 1 / (2 * (((terms 1, 2, 4)) : ℚ) + 1) + 1 / (4 * (((terms 1, 2, 4)) : ℚ) + 1) + 1 / ((and : ℚ) + 1) + 1 / (2 * (and : ℚ) + 1) + 1 / (4 * (and : ℚ) + 1) + 1 / ((F : ℚ) + 1) + 1 / (2 * (F : ℚ) + 1) + 1 / (4 * (F : ℚ) + 1) + 1 / ((((terms 1, 2, 4)) : ℚ) * (and : ℚ) + 1) + 1 / (2 * ((((terms 1, 2, 4)) : ℚ) * (and : ℚ)) + 1) + 1 / (4 * ((((terms 1, 2, 4)) : ℚ) * (and : ℚ)) + 1) + 1 / ((((terms 1, 2, 4)) : ℚ) * (F : ℚ) + 1) + 1 / (2 * ((((terms 1, 2, 4)) : ℚ) * (F : ℚ)) + 1) + 1 / (4 * ((((terms 1, 2, 4)) : ℚ) * (F : ℚ)) + 1) + 1 / ((and : ℚ) * (F : ℚ) + 1) + 1 / (2 * ((and : ℚ) * (F : ℚ)) + 1) + 1 / (4 * ((and : ℚ) * (F : ℚ)) + 1) + 1 / ((((terms 1, 2, 4)) : ℚ) * (and : ℚ) * (F : ℚ) + 1) + 1 / (2 * ((((terms 1, 2, 4)) : ℚ) * (and : ℚ) * (F : ℚ)) + 1) + 1 / (4 * ((((terms 1, 2, 4)) : ℚ) * (and : ℚ) * (F : ℚ)) + 1)) : ℚ) <= ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) + 1) + 1 / (4 * (3 : ℚ) + 1) + 1 / ((4 : ℚ) + 1) + 1 / (2 * (4 : ℚ) + 1) + 1 / (4 * (4 : ℚ) + 1) + 1 / ((5 : ℚ) + 1) + 1 / (2 * (5 : ℚ) + 1) + 1 / (4 * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (4 : ℚ) + 1) + 1 / (2 * ((3 : ℚ) * (4 : ℚ)) + 1) + 1 / (4 * ((3 : ℚ) * (4 : ℚ)) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / (2 * ((3 : ℚ) * (5 : ℚ)) + 1) + 1 / (4 * ((3 : ℚ) * (5 : ℚ)) + 1) + 1 / ((4 : ℚ) * (5 : ℚ) + 1) + 1 / (2 * ((4 : ℚ) * (5 : ℚ)) + 1) + 1 / (4 * ((4 : ℚ) * (5 : ℚ)) + 1) + 1 / ((3 : ℚ) * (4 : ℚ) * (5 : ℚ) + 1) + 1 / (2 * ((3 : ℚ) * (4 : ℚ) * (5 : ℚ)) + 1) + 1 / (4 * ((3 : ℚ) * (4 : ℚ) * (5 : ℚ)) + 1)) : ℚ) < 3.
-- F < 2 once p >= 5 (((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((5 : ℚ) + 1) + 1 / (2 * (5 : ℚ) + 1) + 1 / (4 * (5 : ℚ) + 1) + 1 / ((6 : ℚ) + 1) + 1 / (2 * (6 : ℚ) + 1) + 1 / (4 * (6 : ℚ) + 1) + 1 / ((7 : ℚ) + 1) + 1 / (2 * (7 : ℚ) + 1) + 1 / (4 * (7 : ℚ) + 1) + 1 / ((5 : ℚ) * (6 : ℚ) + 1) + 1 / (2 * ((5 : ℚ) * (6 : ℚ)) + 1) + 1 / (4 * ((5 : ℚ) * (6 : ℚ)) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * ((5 : ℚ) * (7 : ℚ)) + 1) + 1 / (4 * ((5 : ℚ) * (7 : ℚ)) + 1) + 1 / ((6 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * ((6 : ℚ) * (7 : ℚ)) + 1) + 1 / (4 * ((6 : ℚ) * (7 : ℚ)) + 1) + 1 / ((5 : ℚ) * (6 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * ((5 : ℚ) * (6 : ℚ) * (7 : ℚ)) + 1) + 1 / (4 * ((5 : ℚ) * (6 : ℚ) * (7 : ℚ)) + 1)) : ℚ) < 2) or p = 3, q >= 9 (((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) + 1) + 1 / (4 * (3 : ℚ) + 1) + 1 / ((9 : ℚ) + 1) + 1 / (2 * (9 : ℚ) + 1) + 1 / (4 * (9 : ℚ) + 1) + 1 / ((10 : ℚ) + 1) + 1 / (2 * (10 : ℚ) + 1) + 1 / (4 * (10 : ℚ) + 1) + 1 / ((3 : ℚ) * (9 : ℚ) + 1) + 1 / (2 * ((3 : ℚ) * (9 : ℚ)) + 1) + 1 / (4 * ((3 : ℚ) * (9 : ℚ)) + 1) + 1 / ((3 : ℚ) * (10 : ℚ) + 1) + 1 / (2 * ((3 : ℚ) * (10 : ℚ)) + 1) + 1 / (4 * ((3 : ℚ) * (10 : ℚ)) + 1) + 1 / ((9 : ℚ) * (10 : ℚ) + 1) + 1 / (2 * ((9 : ℚ) * (10 : ℚ)) + 1) + 1 / (4 * ((9 : ℚ) * (10 : ℚ)) + 1) + 1 / ((3 : ℚ) * (9 : ℚ) * (10 : ℚ) + 1) + 1 / (2 * ((3 : ℚ) * (9 : ℚ) * (10 : ℚ)) + 1) + 1 / (4 * ((3 : ℚ) * (9 : ℚ) * (10 : ℚ)) + 1)) : ℚ) < 2). Left: p = 3, q in {5, 7}:
--   q = 5: F > 2 for r <= 34, F < 2 for r >= 35;  q = 7: F > 2 for r <= 13, F < 2 for r >= 14.

namespace OMA315770F3


theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem divisors_four : (4 : ℕ).divisors = {1, 2, 4} := by decide

theorem sum_eq (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h2 : 2 < p) (hpq : p < q) (hqr : q < r) :
    ∑ d ∈ (4 * p * q * r).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (4 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1)) : ℚ) := by
  have c2p : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have c2q : (2 : ℕ).Coprime q := (Nat.coprime_primes Nat.prime_two hq).2 (by omega)
  have c2r : (2 : ℕ).Coprime r := (Nat.coprime_primes Nat.prime_two hr).2 (by omega)
  have c4p : (4 : ℕ).Coprime p := by simpa using Nat.Coprime.pow_left 2 c2p
  have c4q : (4 : ℕ).Coprime q := by simpa using Nat.Coprime.pow_left 2 c2q
  have c4r : (4 : ℕ).Coprime r := by simpa using Nat.Coprime.pow_left 2 c2r
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 (by omega)
  have cpr : p.Coprime r := (Nat.coprime_primes hp hr).2 (by omega)
  have cqr : q.Coprime r := (Nat.coprime_primes hq hr).2 (by omega)
  rw [sum_div_mul ((c4r.mul_left cpr).mul_left cqr), sum_div_mul (c4q.mul_left cpq), sum_div_mul c4p]
  rw [divisors_four, hp.divisors, hq.divisors, hr.divisors]
  simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({2, 4} : Finset ℕ) by decide),
    Finset.sum_pair (show (2 : ℕ) ≠ 4 by omega), Finset.sum_pair (show (1 : ℕ) ≠ p by omega),
    Finset.sum_pair (show (1 : ℕ) ≠ q by omega), Finset.sum_pair (show (1 : ℕ) ≠ r by omega)]
  push_cast
  ring

theorem anti (p q r p' q' r' : ℕ) (hp : p' ≤ p) (hq : q' ≤ q) (hr : r' ≤ r) :
    ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (4 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1)) : ℚ) ≤ ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((p' : ℚ) + 1) + 1 / (2 * (p' : ℚ) + 1) + 1 / (4 * (p' : ℚ) + 1) + 1 / ((q' : ℚ) + 1) + 1 / (2 * (q' : ℚ) + 1) + 1 / (4 * (q' : ℚ) + 1) + 1 / ((r' : ℚ) + 1) + 1 / (2 * (r' : ℚ) + 1) + 1 / (4 * (r' : ℚ) + 1) + 1 / ((p' : ℚ) * (q' : ℚ) + 1) + 1 / (2 * ((p' : ℚ) * (q' : ℚ)) + 1) + 1 / (4 * ((p' : ℚ) * (q' : ℚ)) + 1) + 1 / ((p' : ℚ) * (r' : ℚ) + 1) + 1 / (2 * ((p' : ℚ) * (r' : ℚ)) + 1) + 1 / (4 * ((p' : ℚ) * (r' : ℚ)) + 1) + 1 / ((q' : ℚ) * (r' : ℚ) + 1) + 1 / (2 * ((q' : ℚ) * (r' : ℚ)) + 1) + 1 / (4 * ((q' : ℚ) * (r' : ℚ)) + 1) + 1 / ((p' : ℚ) * (q' : ℚ) * (r' : ℚ) + 1) + 1 / (2 * ((p' : ℚ) * (q' : ℚ) * (r' : ℚ)) + 1) + 1 / (4 * ((p' : ℚ) * (q' : ℚ) * (r' : ℚ)) + 1)) : ℚ) := by
  gcongr

theorem one_lt (p q r : ℕ) : 1 < ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (4 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1)) : ℚ) := by
  have : (0 : ℚ) ≤ 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1)
    + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1)
    + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (4 * (r : ℚ) + 1)
    + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ)) + 1)
    + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (r : ℚ)) + 1)
    + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((q : ℚ) * (r : ℚ)) + 1)
    + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1)
    + 1 / (4 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1) := by positivity
  linarith

theorem lt_three (p q r : ℕ) (h3 : 3 ≤ p) (h4 : 4 ≤ q) (h5 : 5 ≤ r) : ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (4 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1)) : ℚ) < 3 :=
  lt_of_le_of_lt (anti p q r 3 4 5 h3 h4 h5) (by norm_num )

theorem ne_two (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h2 : 2 < p) (hpq : p < q) (hqr : q < r) : ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (4 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1)) : ℚ) < 2 ∨ 2 < ((1 / 2 + 1 / 3 + 1 / 5 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (4 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ)) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (r : ℚ)) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((q : ℚ) * (r : ℚ)) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1) + 1 / (4 * ((p : ℚ) * (q : ℚ) * (r : ℚ)) + 1)) : ℚ) := by
  rcases le_or_gt 5 p with h5 | h5
  · exact Or.inl (lt_of_le_of_lt (anti p q r 5 6 7 h5 (by omega) (by omega)) (by norm_num ))
  have hp3 : p = 3 := by
    interval_cases p
    · rfl
    · norm_num at hp
  subst hp3
  rcases le_or_gt 9 q with h9 | h9
  · exact Or.inl (lt_of_le_of_lt (anti 3 q r 3 9 10 le_rfl h9 (by omega)) (by norm_num ))
  interval_cases q
  · exact absurd hq (by norm_num)
  · rcases le_or_gt r 34 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 3 5 34 3 5 r le_rfl le_rfl h))
    · exact Or.inl (lt_of_le_of_lt (anti 3 5 r 3 5 35 le_rfl le_rfl h) (by norm_num ))
  · exact absurd hq (by norm_num)
  · rcases le_or_gt r 13 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 3 7 13 3 7 r le_rfl le_rfl h))
    · exact Or.inl (lt_of_le_of_lt (anti 3 7 r 3 7 14 le_rfl le_rfl h) (by norm_num ))
  · exact absurd hq (by norm_num)

theorem not_int_of_four_mul_three_primes (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h2 : 2 < p) (hpq : p < q) (hqr : q < r) (z : ℤ) :
    ∑ d ∈ (4 * p * q * r).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq p q r hp hq hr h2 hpq hqr] at hz
  have h1 := one_lt p q r
  have h3 := lt_three p q r (by omega) (by omega) (by omega)
  have hne := ne_two p q r hp hq hr h2 hpq hqr
  rw [hz] at h1 h3 hne
  have hz1 : 1 < z := by exact_mod_cast h1
  have hz3 : z < 3 := by exact_mod_cast h3
  have hz2 : z = 2 := by omega
  subst hz2
  rcases hne with h | h <;> norm_num at h

end OMA315770F3

-- n = 2 p q^2 with distinct odd primes p, q: the sum of 1/(d+1) over the 12 divisors is not an integer.
-- The sum is ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ), antitone in p and q, F <= ((1 / (1 + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (3 : ℚ) + 1) + 1 / ((3 : ℚ) * (3 : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) ^ 2 + 1) + 1 / (2 * (3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (3 : ℚ) ^ 2 + 1)) : ℚ) < 2. F > 1 when p <= 7 or q <= 7 (six terms).
-- For p, q >= 11: F <= ((1 / (1 + 1) + 1 / ((42 : ℚ) + 1) + 1 / ((42 : ℚ) ^ 2 + 1) + 1 / ((11 : ℚ) + 1) + 1 / ((11 : ℚ) * (42 : ℚ) + 1) + 1 / ((11 : ℚ) * (42 : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (42 : ℚ) + 1) + 1 / (2 * (42 : ℚ) ^ 2 + 1) + 1 / (2 * (11 : ℚ) + 1) + 1 / (2 * (11 : ℚ) * (42 : ℚ) + 1) + 1 / (2 * (11 : ℚ) * (42 : ℚ) ^ 2 + 1)) : ℚ) < 1 once q >= 42; for prime q in [11, 41] an exact threshold y with
-- ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((y : ℚ) + 1) + 1 / ((y : ℚ) * (q : ℚ) + 1) + 1 / ((y : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (y : ℚ) + 1) + 1 / (2 * (y : ℚ) * (q : ℚ) + 1) + 1 / (2 * (y : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) > 1 > ((1 / (1 + 1) + 1 / (((q.) : ℚ) + 1) + 1 / (((q.) : ℚ) ^ 2 + 1) + 1 / ((((y+1)) : ℚ) + 1) + 1 / ((((y+1)) : ℚ) * ((q.) : ℚ) + 1) + 1 / ((((y+1)) : ℚ) * ((q.) : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * ((q.) : ℚ) + 1) + 1 / (2 * ((q.) : ℚ) ^ 2 + 1) + 1 / (2 * (((y+1)) : ℚ) + 1) + 1 / (2 * (((y+1)) : ℚ) * ((q.) : ℚ) + 1) + 1 / (2 * (((y+1)) : ℚ) * ((q.) : ℚ) ^ 2 + 1)) : ℚ) Thresholds found with exact fractions (gen4.py), rechecked by norm_num.

namespace OMA315770F4


theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h3p : 3 ≤ p) (h3q : 3 ≤ q) (hpq : p ≠ q) :
    ∑ d ∈ ((2 * p * q ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) := by
  have c2p : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have c2q : (2 : ℕ).Coprime q := (Nat.coprime_primes Nat.prime_two hq).2 (by omega)
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  rw [sum_div_mul (Nat.Coprime.pow_right 2 (c2q.mul_left cpq)), sum_div_mul c2p]
  rw [Nat.prime_two.divisors, hp.divisors, Nat.divisors_prime_pow hq 2]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega), Finset.sum_pair (show (1 : ℕ) ≠ p by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem anti (p q p' q' : ℕ) (hp : p' ≤ p) (hq : q' ≤ q) : ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((q' : ℚ) + 1) + 1 / ((q' : ℚ) ^ 2 + 1) + 1 / ((p' : ℚ) + 1) + 1 / ((p' : ℚ) * (q' : ℚ) + 1) + 1 / ((p' : ℚ) * (q' : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q' : ℚ) + 1) + 1 / (2 * (q' : ℚ) ^ 2 + 1) + 1 / (2 * (p' : ℚ) + 1) + 1 / (2 * (p' : ℚ) * (q' : ℚ) + 1) + 1 / (2 * (p' : ℚ) * (q' : ℚ) ^ 2 + 1)) : ℚ) := by
  gcongr

theorem pos (p q : ℕ) : 0 < ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) := by
  positivity

theorem one_lt_of_small (p q : ℕ) (h : p ≤ 7 ∨ q ≤ 7) : 1 < ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) := by
  rcases h with h | h
  · have h1 : (1 : ℚ) < 1 / 2 + 1 / 3 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) := by
      have hp : (p : ℚ) ≤ 7 := by exact_mod_cast h
      have a1 : (1 : ℚ) / 8 ≤ 1 / ((p : ℚ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      have a2 : (1 : ℚ) / 15 ≤ 1 / (2 * (p : ℚ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      linarith
    have : (0 : ℚ) < ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) - (1 / 2 + 1 / 3 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1)) := by
      ring_nf; positivity
    linarith
  · have h1 : (1 : ℚ) < 1 / 2 + 1 / 3 + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1)
        + 1 / ((q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) := by
      have hq : (q : ℚ) ≤ 7 := by exact_mod_cast h
      have hq2 : (q : ℚ) ^ 2 ≤ 49 := by nlinarith [(Nat.cast_nonneg q : (0 : ℚ) ≤ q)]
      have a1 : (1 : ℚ) / 8 ≤ 1 / ((q : ℚ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      have a2 : (1 : ℚ) / 15 ≤ 1 / (2 * (q : ℚ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      have a3 : (1 : ℚ) / 50 ≤ 1 / ((q : ℚ) ^ 2 + 1) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      have a4 : (1 : ℚ) / 99 ≤ 1 / (2 * (q : ℚ) ^ 2 + 1) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      linarith
    have : (0 : ℚ) < ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) - (1 / 2 + 1 / 3 + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1)
        + 1 / ((q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1)) := by
      ring_nf; positivity
    linarith

theorem ne_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h3p : 3 ≤ p) (h3q : 3 ≤ q) :
    ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) < 1 ∨ 1 < ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) := by
  rcases le_or_gt p 7 with h7 | h7
  · exact Or.inr (one_lt_of_small p q (Or.inl h7))
  rcases le_or_gt q 7 with h7' | h7'
  · exact Or.inr (one_lt_of_small p q (Or.inr h7'))
  have hp11 : 11 ≤ p := by
    by_contra hc
    interval_cases p <;> norm_num at hp
  have hq11 : 11 ≤ q := by
    by_contra hc
    interval_cases q <;> norm_num at hq
  rcases le_or_gt 42 q with h42 | h42
  · exact Or.inl (lt_of_le_of_lt (anti p q 11 42 hp11 h42) (by norm_num ))
  interval_cases q
  · rcases le_or_gt p 59 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 59 11 p 11 h le_rfl))
    · exact Or.inl (lt_of_le_of_lt (anti p 11 60 11 h le_rfl) (by norm_num ))
  · exact absurd hq (by norm_num)
  · rcases le_or_gt p 32 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 32 13 p 13 h le_rfl))
    · exact Or.inl (lt_of_le_of_lt (anti p 13 33 13 h le_rfl) (by norm_num ))
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · rcases le_or_gt p 19 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 19 17 p 17 h le_rfl))
    · exact Or.inl (lt_of_le_of_lt (anti p 17 20 17 h le_rfl) (by norm_num ))
  · exact absurd hq (by norm_num)
  · rcases le_or_gt p 17 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 17 19 p 19 h le_rfl))
    · exact Or.inl (lt_of_le_of_lt (anti p 19 18 19 h le_rfl) (by norm_num ))
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · rcases le_or_gt p 14 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 14 23 p 23 h le_rfl))
    · exact Or.inl (lt_of_le_of_lt (anti p 23 15 23 h le_rfl) (by norm_num ))
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · rcases le_or_gt p 12 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 12 29 p 29 h le_rfl))
    · exact Or.inl (lt_of_le_of_lt (anti p 29 13 29 h le_rfl) (by norm_num ))
  · exact absurd hq (by norm_num)
  · rcases le_or_gt p 12 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 12 31 p 31 h le_rfl))
    · exact Or.inl (lt_of_le_of_lt (anti p 31 13 31 h le_rfl) (by norm_num ))
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · rcases le_or_gt p 11 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 11 37 p 37 h le_rfl))
    · exact Or.inl (lt_of_le_of_lt (anti p 37 12 37 h le_rfl) (by norm_num ))
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · rcases le_or_gt p 11 with h | h
    · exact Or.inr (lt_of_lt_of_le (by norm_num ) (anti 11 41 p 41 h le_rfl))
    · exact Or.inl (lt_of_le_of_lt (anti p 41 12 41 h le_rfl) (by norm_num ))

theorem not_int_of_two_mul_prime_mul_sq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h3p : 3 ≤ p)
    (h3q : 3 ≤ q) (hpq : p ≠ q) (z : ℤ) :
    ∑ d ∈ ((2 * p * q ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq p q hp hq h3p h3q hpq] at hz
  have h0 := pos p q
  have h2 : ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) ^ 2 + 1)) : ℚ) < 2 := lt_of_le_of_lt (anti p q 3 3 h3p h3q) (by norm_num )
  have hne := ne_one p q hp hq h3p h3q
  rw [hz] at h0 h2 hne
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2
  have hz1 : z = 1 := by omega
  subst hz1
  rcases hne with h | h <;> norm_num at h

end OMA315770F4

-- n = 4 * q ^ 2 * p with distinct odd primes (q:2:3,p:1:3): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (3 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) ^ 2 * (3 : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) ^ 2 + 1) + 1 / (2 * (3 : ℚ) ^ 2 * (3 : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (3 : ℚ) + 1) + 1 / (4 * (3 : ℚ) + 1) + 1 / (4 * (3 : ℚ) * (3 : ℚ) + 1) + 1 / (4 * (3 : ℚ) ^ 2 + 1) + 1 / (4 * (3 : ℚ) ^ 2 * (3 : ℚ) + 1)) : ℚ) < 2. ((1 / (1 + 1) + 1 / ((never : ℚ) + 1) + 1 / ((is : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (never : ℚ) + 1) + 1 / (2 * (is : ℚ) + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) + 1) + 1 / (2 * (is : ℚ) ^ 2 + 1) + 1 / (2 * (is : ℚ) ^ 2 * (never : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (never : ℚ) + 1) + 1 / (4 * (is : ℚ) + 1) + 1 / (4 * (is : ℚ) * (never : ℚ) + 1) + 1 / (4 * (is : ℚ) ^ 2 + 1) + 1 / (4 * (is : ℚ) ^ 2 * (never : ℚ) + 1)) : ℚ) 1:
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770F8



theorem lo0t1 (q p : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / (2 + 1) + 1 / (4 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1)
    + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1)
    + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1)
    + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1) := by positivity
  linarith

theorem lo0t2 (q p : ℕ) (h : 2 ≤ ((1 / (1 + 1) + 1 / (2 + 1) + 1 / (4 + 1)) : ℚ)) : 2 < ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1)
    + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1)
    + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1)
    + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (q p : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (4 + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1)
    + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1)
    + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1) := by positivity
  linarith

theorem lo1t2 (q p : ℕ) (h : 2 ≤ ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (4 + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1)) : ℚ)) : 2 < ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1)
    + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1)
    + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1) := by positivity
  linarith

theorem anti (q p q' p' : ℕ) (hq : q' ≤ q) (hp : p' ≤ p) :
    ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((p' : ℚ) + 1) + 1 / ((q' : ℚ) + 1) + 1 / ((q' : ℚ) * (p' : ℚ) + 1) + 1 / ((q' : ℚ) ^ 2 + 1) + 1 / ((q' : ℚ) ^ 2 * (p' : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p' : ℚ) + 1) + 1 / (2 * (q' : ℚ) + 1) + 1 / (2 * (q' : ℚ) * (p' : ℚ) + 1) + 1 / (2 * (q' : ℚ) ^ 2 + 1) + 1 / (2 * (q' : ℚ) ^ 2 * (p' : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p' : ℚ) + 1) + 1 / (4 * (q' : ℚ) + 1) + 1 / (4 * (q' : ℚ) * (p' : ℚ) + 1) + 1 / (4 * (q' : ℚ) ^ 2 + 1) + 1 / (4 * (q' : ℚ) ^ 2 * (p' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem divisors_four : (4 : ℕ).divisors = {1, 2, 4} := by decide

theorem sum_eq (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (tq : 2 < q) (tp : 2 < p) (nqp : q ≠ p) :
    ∑ d ∈ ((4 * q ^ 2 * p : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) := by
  have oq := hq.one_lt
  have op := hp.one_lt
  have cqp : q.Coprime p := (Nat.coprime_primes hq hp).2 nqp
  have cCq : (4 : ℕ).Coprime q := by simpa using Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hq).2 (by omega) : (2 : ℕ).Coprime q)
  have cCp : (4 : ℕ).Coprime p := by simpa using Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hp).2 (by omega) : (2 : ℕ).Coprime p)
  rw [sum_div_mul (Nat.Coprime.mul cCp (Nat.Coprime.pow_left 2 cqp)), sum_div_mul (Nat.Coprime.pow_right 2 cCq)]
  rw [divisors_four, Nat.divisors_prime_pow hq 2, hp.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ q by omega), Finset.sum_pair (show (1 : ℕ) ≠ p by omega), Finset.sum_insert (show (1 : ℕ) ∉ ({2, 4} : Finset ℕ) by decide), Finset.sum_pair (show (2 : ℕ) ≠ 4 by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_6 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 6) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 6 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (mq : q % 2 = 1) (kq : 3 ≤ q) (mp : p % 2 = 1) (kp : 3 ≤ p) (dqp : q ≠ p) :
    ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) ≠ 1 := by
  exact ne_of_gt (lo0t1 q p (by norm_num ))

theorem c2 (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (mq : q % 2 = 1) (kq : 3 ≤ q) (mp : p % 2 = 1) (kp : 3 ≤ p) (dqp : q ≠ p) :
    ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) ≠ 2 := by
  rcases le_or_gt 6 q with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti q p 6 3  h (by omega)) (by norm_num ))
  · rcases P3_6 q hq (by omega) h with rfl | rfl
    · rcases le_or_gt p 7 with h | h
      · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 3 p le_rfl h))
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 p 3 8 le_rfl h) (by norm_num ))
    · rcases le_or_gt p 3 with h | h
      · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 3 5 p le_rfl h))
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 p 5 4 le_rfl h) (by norm_num ))

theorem not_int_of_four_mul_prime_mul_sq (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (tq : 2 < q) (tp : 2 < p) (nqp : q ≠ p) (z : ℤ) :
    ∑ d ∈ ((4 * q ^ 2 * p : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq q p hq hp tq tp nqp] at hz
  have mq : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have mp : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (p : ℚ) + 1) + 1 / ((q : ℚ) ^ 2 + 1) + 1 / ((q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (p : ℚ) + 1) + 1 / (2 * (q : ℚ) ^ 2 + 1) + 1 / (2 * (q : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / (4 + 1) + 1 / (4 * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) + 1) + 1 / (4 * (q : ℚ) * (p : ℚ) + 1) + 1 / (4 * (q : ℚ) ^ 2 + 1) + 1 / (4 * (q : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ) < 3 :=
    lt_of_le_of_lt (anti q p 3 3 (by omega) (by omega)) (by norm_num )
  have hne1 := c1 q p hq hp mq (by omega) mp (by omega) nqp
  have hne2 := c2 q p hq hp mq (by omega) mp (by omega) nqp
  rw [hz] at h0 h2' hne1 hne2
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 3 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  have e2 : z ≠ 2 := by
    rintro rfl
    exact hne2 (by norm_num)
  omega

end OMA315770F8

-- n = 2 * a ^ 2 * b * c with distinct odd primes (a:2:3,b:1:prev+2,c:1:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) * (7 : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (7 : ℚ) + 1) + 1 / (2 * (5 : ℚ) + 1) + 1 / (2 * (5 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * (3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (5 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * (3 : ℚ) ^ 2 + 1) + 1 / (2 * (3 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / (2 * (3 : ℚ) ^ 2 * (5 : ℚ) + 1) + 1 / (2 * (3 : ℚ) ^ 2 * (5 : ℚ) * (7 : ℚ) + 1)) : ℚ) < 2. ((1 / (1 + 1) + 1 / ((1 : ℚ) + 1) + 1 / ((never : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) * (1 : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (1 : ℚ) + 1) + 1 / (2 * (never : ℚ) + 1) + 1 / (2 * (never : ℚ) * (1 : ℚ) + 1) + 1 / (2 * (is : ℚ) + 1) + 1 / (2 * (is : ℚ) * (1 : ℚ) + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / (2 * (is : ℚ) ^ 2 + 1) + 1 / (2 * (is : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / (2 * (is : ℚ) ^ 2 * (never : ℚ) + 1) + 1 / (2 * (is : ℚ) ^ 2 * (never : ℚ) * (1 : ℚ) + 1)) : ℚ):
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P7a



theorem lo0t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / (2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) + 1)
    + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) := by positivity
  linarith

theorem lo0t2 (a b c : ℕ) (h : 2 ≤ ((1 / (1 + 1) + 1 / (2 + 1)) : ℚ)) : 2 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) + 1)
    + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) := by positivity
  linarith

theorem lo1t2 (a b c : ℕ) (h : 2 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1)) : ℚ)) : 2 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) := by positivity
  linarith


theorem lo2t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) := by positivity
  linarith

theorem lo2t2 (a b c : ℕ) (h : 2 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1)) : ℚ)) : 2 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) := by positivity
  linarith

theorem anti (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) * (c' : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c' : ℚ) + 1) + 1 / (2 * (b' : ℚ) + 1) + 1 / (2 * (b' : ℚ) * (c' : ℚ) + 1) + 1 / (2 * (a' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (c' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (b' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / (2 * (a' : ℚ) ^ 2 + 1) + 1 / (2 * (a' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / (2 * (a' : ℚ) ^ 2 * (b' : ℚ) + 1) + 1 / (2 * (a' : ℚ) ^ 2 * (b' : ℚ) * (c' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    ∑ d ∈ ((2 * a ^ 2 * b * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  have cCa : (2 : ℕ).Coprime a := (Nat.coprime_primes Nat.prime_two ha).2 (by omega)
  have cCb : (2 : ℕ).Coprime b := (Nat.coprime_primes Nat.prime_two hb).2 (by omega)
  have cCc : (2 : ℕ).Coprime c := (Nat.coprime_primes Nat.prime_two hc).2 (by omega)
  rw [sum_div_mul (Nat.Coprime.mul (Nat.Coprime.mul cCc (Nat.Coprime.pow_left 2 cac)) cbc), sum_div_mul (Nat.Coprime.mul cCb (Nat.Coprime.pow_left 2 cab)), sum_div_mul (Nat.Coprime.pow_right 2 cCa)]
  rw [Nat.prime_two.divisors, Nat.divisors_prime_pow ha 2, hb.divisors, hc.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega), Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_4 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 4) : v = 3 := by
  have key : ∀ w, 3 ≤ w → w < 4 → w.Prime → w = 3 := by decide +kernel
  exact key v h1 h2 hv

theorem P3_26 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 26) : v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 := by
  have key : ∀ w, 3 ≤ w → w < 26 → w.Prime → w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_7 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 7) : v = 5 := by
  have key : ∀ w, 4 ≤ w → w < 7 → w.Prime → w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_119 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 119) : v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 := by
  have key : ∀ w, 12 ≤ w → w < 119 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_65 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 65) : v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 := by
  have key : ∀ w, 14 ≤ w → w < 65 → w.Prime → w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 := by decide +kernel
  exact key v h1 h2 hv

theorem P18_40 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 40) : v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 := by
  have key : ∀ w, 18 ≤ w → w < 40 → w.Prime → w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 := by decide +kernel
  exact key v h1 h2 hv

theorem P20_36 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 36) : v = 23 ∨ v = 29 ∨ v = 31 := by
  have key : ∀ w, 20 ≤ w → w < 36 → w.Prime → w = 23 ∨ w = 29 ∨ w = 31 := by decide +kernel
  exact key v h1 h2 hv

theorem P24_30 (v : ℕ) (hv : v.Prime) (h1 : 24 ≤ v) (h2 : v < 30) : v = 29 := by
  have key : ∀ w, 24 ≤ w → w < 30 → w.Prime → w = 29 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 26 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c 26 28 30  h (by omega) (by omega)) (by norm_num ))
  · rcases P3_26 a ha (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_of_gt (lo1t1 3 b c (by norm_num ))
    · exact ne_of_gt (lo1t1 5 b c (by norm_num ))
    · exact ne_of_gt (lo1t1 7 b c (by norm_num ))
    · rcases le_or_gt 119 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 11 b c 11 119 121 le_rfl h (by omega)) (by norm_num ))
      · rcases P12_119 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 11 13 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 17 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 19 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 23 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 29 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 31 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 37 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 41 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 43 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 47 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 53 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 59 c (by norm_num ))
        · rcases le_or_gt c 1975 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 61 1975 11 61 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 61 c 11 61 1976 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 520 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 67 520 11 67 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 67 c 11 67 521 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 365 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 71 365 11 71 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 71 c 11 71 366 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 321 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 73 321 11 73 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 73 c 11 73 322 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 242 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 79 242 11 79 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 79 c 11 79 243 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 211 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 83 211 11 83 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 83 c 11 83 212 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 180 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 89 180 11 89 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 89 c 11 89 181 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 155 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 97 155 11 97 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 97 c 11 97 156 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 146 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 101 146 11 101 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 101 c 11 101 147 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 142 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 103 142 11 103 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 103 c 11 103 143 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 135 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 107 135 11 107 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 107 c 11 107 136 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 132 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 109 132 11 109 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 109 c 11 109 133 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 126 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 113 126 11 113 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 113 c 11 113 127 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 65 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 13 b c 13 65 67 le_rfl h (by omega)) (by norm_num ))
      · rcases P14_65 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 13 17 c (by norm_num ))
        · exact ne_of_gt (lo2t1 13 19 c (by norm_num ))
        · exact ne_of_gt (lo2t1 13 23 c (by norm_num ))
        · exact ne_of_gt (lo2t1 13 29 c (by norm_num ))
        · exact ne_of_gt (lo2t1 13 31 c (by norm_num ))
        · rcases le_or_gt c 261 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 37 261 13 37 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 37 c 13 37 262 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 157 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 41 157 13 41 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 41 c 13 41 158 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 134 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 43 134 13 43 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 43 c 13 43 135 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 107 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 47 107 13 47 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 47 c 13 47 108 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 85 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 53 85 13 53 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 53 c 13 53 86 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 73 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 59 73 13 59 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 59 c 13 59 74 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 70 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 61 70 13 61 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 61 c 13 61 71 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 40 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 17 b c 17 40 42 le_rfl h (by omega)) (by norm_num ))
      · rcases P18_40 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 17 19 c (by norm_num ))
        · rcases le_or_gt c 159 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 23 159 17 23 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 23 c 17 23 160 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 68 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 29 68 17 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 29 c 17 29 69 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 59 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 31 59 17 31 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 31 c 17 31 60 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 45 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 37 45 17 37 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 37 c 17 37 46 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 36 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 19 b c 19 36 38 le_rfl h (by omega)) (by norm_num ))
      · rcases P20_36 b hb (by omega) h with rfl | rfl | rfl
        · rcases le_or_gt c 80 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 23 80 19 23 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 23 c 19 23 81 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 47 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 29 47 19 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 29 c 19 29 48 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 43 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 31 43 19 31 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 31 c 19 31 44 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 30 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 23 b c 23 30 32 le_rfl h (by omega)) (by norm_num ))
      · rcases P24_30 b hb (by omega) h with rfl
        · rcases le_or_gt c 32 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 23 29 32 23 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 23 29 c 23 29 33 le_rfl le_rfl h) (by norm_num ))

theorem c2 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) ≠ 2 := by
  rcases le_or_gt 4 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c 4 6 8  h (by omega) (by omega)) (by norm_num ))
  · rcases P3_4 a ha (by omega) h with rfl
    · rcases le_or_gt 7 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 b c 3 7 9 le_rfl h (by omega)) (by norm_num ))
      · rcases P4_7 b hb (by omega) h with rfl
        · rcases le_or_gt c 10 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 10 3 5 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 c 3 5 11 le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (kb : a < b) (kc : b < c) (z : ℤ) :
    ∑ d ∈ ((2 * a ^ 2 * b * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c ha hb hc ta tb tc nab nac nbc] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ) < 3 :=
    lt_of_le_of_lt (anti a b c 3 5 7 (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c ha hb hc ma (by omega) mb kb nab mc kc nac nbc
  have hne2 := c2 a b c ha hb hc ma (by omega) mb kb nab mc kc nac nbc
  rw [hz] at h0 h2' hne1 hne2
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 3 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  have e2 : z ≠ 2 := by
    rintro rfl
    exact hne2 (by norm_num)
  omega

end OMA315770P7a

-- n = 2 * a * b ^ 2 * c with distinct odd primes (a:1:3,b:2:prev+2,c:1:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (7 : ℚ) + 1) + 1 / (2 * (5 : ℚ) + 1) + 1 / (2 * (5 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * (5 : ℚ) ^ 2 + 1) + 1 / (2 * (5 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / (2 * (3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (5 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (5 : ℚ) ^ 2 + 1) + 1 / (2 * (3 : ℚ) * (5 : ℚ) ^ 2 * (7 : ℚ) + 1)) : ℚ) < 2. ((1 / (1 + 1) + 1 / ((1 : ℚ) + 1) + 1 / ((never : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) + 1) + 1 / ((never : ℚ) ^ 2 + 1) + 1 / ((never : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / ((is : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) * (never : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (1 : ℚ) + 1) + 1 / (2 * (never : ℚ) + 1) + 1 / (2 * (never : ℚ) * (1 : ℚ) + 1) + 1 / (2 * (never : ℚ) ^ 2 + 1) + 1 / (2 * (never : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / (2 * (is : ℚ) + 1) + 1 / (2 * (is : ℚ) * (1 : ℚ) + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) ^ 2 + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) ^ 2 * (1 : ℚ) + 1)) : ℚ):
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P7b



theorem lo0t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / (2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) + 1)
    + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (a : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1)
    + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) := by positivity
  linarith


theorem lo2t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) := by positivity
  linarith

theorem anti (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c' : ℚ) + 1) + 1 / (2 * (b' : ℚ) + 1) + 1 / (2 * (b' : ℚ) * (c' : ℚ) + 1) + 1 / (2 * (b' : ℚ) ^ 2 + 1) + 1 / (2 * (b' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / (2 * (a' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (c' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (b' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (b' : ℚ) ^ 2 + 1) + 1 / (2 * (a' : ℚ) * (b' : ℚ) ^ 2 * (c' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    ∑ d ∈ ((2 * a * b ^ 2 * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  have cCa : (2 : ℕ).Coprime a := (Nat.coprime_primes Nat.prime_two ha).2 (by omega)
  have cCb : (2 : ℕ).Coprime b := (Nat.coprime_primes Nat.prime_two hb).2 (by omega)
  have cCc : (2 : ℕ).Coprime c := (Nat.coprime_primes Nat.prime_two hc).2 (by omega)
  rw [sum_div_mul (Nat.Coprime.mul (Nat.Coprime.mul cCc cac) (Nat.Coprime.pow_left 2 cbc)), sum_div_mul (Nat.Coprime.pow_right 2 (Nat.Coprime.mul cCb cab)), sum_div_mul cCa]
  rw [Nat.prime_two.divisors, ha.divisors, Nat.divisors_prime_pow hb 2, hc.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega), Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_26 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 26) : v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 := by
  have key : ∀ w, 3 ≤ w → w < 26 → w.Prime → w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_82 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 82) : v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 := by
  have key : ∀ w, 12 ≤ w → w < 82 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_55 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 55) : v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 := by
  have key : ∀ w, 14 ≤ w → w < 55 → w.Prime → w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 := by decide +kernel
  exact key v h1 h2 hv

theorem P18_38 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 38) : v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 := by
  have key : ∀ w, 18 ≤ w → w < 38 → w.Prime → w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 := by decide +kernel
  exact key v h1 h2 hv

theorem P20_34 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 34) : v = 23 ∨ v = 29 ∨ v = 31 := by
  have key : ∀ w, 20 ≤ w → w < 34 → w.Prime → w = 23 ∨ w = 29 ∨ w = 31 := by decide +kernel
  exact key v h1 h2 hv

theorem P24_30 (v : ℕ) (hv : v.Prime) (h1 : 24 ≤ v) (h2 : v < 30) : v = 29 := by
  have key : ∀ w, 24 ≤ w → w < 30 → w.Prime → w = 29 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 26 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c 26 28 30  h (by omega) (by omega)) (by norm_num ))
  · rcases P3_26 a ha (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_of_gt (lo1t1 3 b c (by norm_num ))
    · exact ne_of_gt (lo1t1 5 b c (by norm_num ))
    · exact ne_of_gt (lo1t1 7 b c (by norm_num ))
    · rcases le_or_gt 82 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 11 b c 11 82 84 le_rfl h (by omega)) (by norm_num ))
      · rcases P12_82 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 11 13 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 17 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 19 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 23 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 29 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 31 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 37 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 41 c (by norm_num ))
        · rcases le_or_gt c 1057 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 43 1057 11 43 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 43 c 11 43 1058 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 343 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 47 343 11 47 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 47 c 11 47 344 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 187 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 53 187 11 53 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 53 c 11 53 188 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 137 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 59 137 11 59 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 59 c 11 59 138 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 127 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 61 127 11 61 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 61 c 11 61 128 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 107 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 67 107 11 67 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 67 c 11 67 108 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 98 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 71 98 11 71 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 71 c 11 71 99 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 94 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 73 94 11 73 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 73 c 11 73 95 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 86 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 79 86 11 79 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 79 c 11 79 87 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 55 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 13 b c 13 55 57 le_rfl h (by omega)) (by norm_num ))
      · rcases P14_55 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 13 17 c (by norm_num ))
        · exact ne_of_gt (lo2t1 13 19 c (by norm_num ))
        · exact ne_of_gt (lo2t1 13 23 c (by norm_num ))
        · rcases le_or_gt c 823 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 29 823 13 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 29 c 13 29 824 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 292 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 31 292 13 31 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 31 c 13 31 293 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 115 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 37 115 13 37 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 37 c 13 37 116 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 88 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 41 88 13 41 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 41 c 13 41 89 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 80 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 43 80 13 43 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 43 c 13 43 81 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 69 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 47 69 13 47 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 47 c 13 47 70 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 58 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 53 58 13 53 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 53 c 13 53 59 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 38 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 17 b c 17 38 40 le_rfl h (by omega)) (by norm_num ))
      · rcases P18_38 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 17 19 c (by norm_num ))
        · rcases le_or_gt c 129 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 23 129 17 23 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 23 c 17 23 130 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 59 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 29 59 17 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 29 c 17 29 60 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 52 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 31 52 17 31 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 31 c 17 31 53 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 40 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 37 40 17 37 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 37 c 17 37 41 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 34 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 19 b c 19 34 36 le_rfl h (by omega)) (by norm_num ))
      · rcases P20_34 b hb (by omega) h with rfl | rfl | rfl
        · rcases le_or_gt c 75 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 23 75 19 23 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 23 c 19 23 76 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 44 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 29 44 19 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 29 c 19 29 45 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 40 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 31 40 19 31 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 31 c 19 31 41 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 30 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 23 b c 23 30 32 le_rfl h (by omega)) (by norm_num ))
      · rcases P24_30 b hb (by omega) h with rfl
        · rcases le_or_gt c 32 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 23 29 32 23 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 23 29 c 23 29 33 le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (kb : a < b) (kc : b < c) (z : ℤ) :
    ∑ d ∈ ((2 * a * b ^ 2 * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c ha hb hc ta tb tc nab nac nbc] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c 3 5 7 (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c ha hb hc ma (by omega) mb kb nab mc kc nac nbc
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770P7b

-- n = 2 * a * b * c ^ 2 with distinct odd primes (a:1:3,b:1:prev+2,c:2:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((7 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (7 : ℚ) + 1) + 1 / (2 * (7 : ℚ) ^ 2 + 1) + 1 / (2 * (5 : ℚ) + 1) + 1 / (2 * (5 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * (5 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / (2 * (3 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / (2 * (3 : ℚ) * (5 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / (2 * (3 : ℚ) * (5 : ℚ) * (7 : ℚ) ^ 2 + 1)) : ℚ) < 2. ((1 / (1 + 1) + 1 / ((1 : ℚ) + 1) + 1 / ((1 : ℚ) ^ 2 + 1) + 1 / ((never : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) * (never : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (1 : ℚ) + 1) + 1 / (2 * (1 : ℚ) ^ 2 + 1) + 1 / (2 * (never : ℚ) + 1) + 1 / (2 * (never : ℚ) * (1 : ℚ) + 1) + 1 / (2 * (never : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / (2 * (is : ℚ) + 1) + 1 / (2 * (is : ℚ) * (1 : ℚ) + 1) + 1 / (2 * (is : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / (2 * (is : ℚ) * (never : ℚ) * (1 : ℚ) ^ 2 + 1)) : ℚ):
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P7c



theorem lo0t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / (2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (c : ℚ) + 1)
    + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) := by positivity
  linarith


theorem lo1t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (a : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1)
    + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1)
    + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) := by positivity
  linarith


theorem lo2t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) := by positivity
  linarith

theorem anti (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((c' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c' : ℚ) + 1) + 1 / (2 * (c' : ℚ) ^ 2 + 1) + 1 / (2 * (b' : ℚ) + 1) + 1 / (2 * (b' : ℚ) * (c' : ℚ) + 1) + 1 / (2 * (b' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / (2 * (a' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (c' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / (2 * (a' : ℚ) * (b' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / (2 * (a' : ℚ) * (b' : ℚ) * (c' : ℚ) ^ 2 + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    ∑ d ∈ ((2 * a * b * c ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  have cCa : (2 : ℕ).Coprime a := (Nat.coprime_primes Nat.prime_two ha).2 (by omega)
  have cCb : (2 : ℕ).Coprime b := (Nat.coprime_primes Nat.prime_two hb).2 (by omega)
  have cCc : (2 : ℕ).Coprime c := (Nat.coprime_primes Nat.prime_two hc).2 (by omega)
  rw [sum_div_mul (Nat.Coprime.pow_right 2 (Nat.Coprime.mul (Nat.Coprime.mul cCc cac) cbc)), sum_div_mul (Nat.Coprime.mul cCb cab), sum_div_mul cCa]
  rw [Nat.prime_two.divisors, ha.divisors, hb.divisors, Nat.divisors_prime_pow hc 2]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega), Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_26 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 26) : v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 := by
  have key : ∀ w, 3 ≤ w → w < 26 → w.Prime → w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_82 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 82) : v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 := by
  have key : ∀ w, 12 ≤ w → w < 82 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_55 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 55) : v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 := by
  have key : ∀ w, 14 ≤ w → w < 55 → w.Prime → w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 := by decide +kernel
  exact key v h1 h2 hv

theorem P18_38 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 38) : v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 := by
  have key : ∀ w, 18 ≤ w → w < 38 → w.Prime → w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 := by decide +kernel
  exact key v h1 h2 hv

theorem P20_34 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 34) : v = 23 ∨ v = 29 ∨ v = 31 := by
  have key : ∀ w, 20 ≤ w → w < 34 → w.Prime → w = 23 ∨ w = 29 ∨ w = 31 := by decide +kernel
  exact key v h1 h2 hv

theorem P24_30 (v : ℕ) (hv : v.Prime) (h1 : 24 ≤ v) (h2 : v < 30) : v = 29 := by
  have key : ∀ w, 24 ≤ w → w < 30 → w.Prime → w = 29 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 26 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c 26 28 30  h (by omega) (by omega)) (by norm_num ))
  · rcases P3_26 a ha (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_of_gt (lo1t1 3 b c (by norm_num ))
    · exact ne_of_gt (lo1t1 5 b c (by norm_num ))
    · exact ne_of_gt (lo1t1 7 b c (by norm_num ))
    · rcases le_or_gt 82 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 11 b c 11 82 84 le_rfl h (by omega)) (by norm_num ))
      · rcases P12_82 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 11 13 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 17 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 19 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 23 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 29 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 31 c (by norm_num ))
        · exact ne_of_gt (lo2t1 11 37 c (by norm_num ))
        · rcases le_or_gt c 2474 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 41 2474 11 41 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 41 c 11 41 2475 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 678 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 43 678 11 43 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 43 c 11 43 679 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 298 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 47 298 11 47 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 47 c 11 47 299 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 177 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 53 177 11 53 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 53 c 11 53 178 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 133 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 59 133 11 59 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 59 c 11 59 134 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 124 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 61 124 11 61 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 61 c 11 61 125 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 105 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 67 105 11 67 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 67 c 11 67 106 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 97 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 71 97 11 71 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 71 c 11 71 98 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 94 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 73 94 11 73 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 73 c 11 73 95 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 85 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 79 85 11 79 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 79 c 11 79 86 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 55 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 13 b c 13 55 57 le_rfl h (by omega)) (by norm_num ))
      · rcases P14_55 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 13 17 c (by norm_num ))
        · exact ne_of_gt (lo2t1 13 19 c (by norm_num ))
        · exact ne_of_gt (lo2t1 13 23 c (by norm_num ))
        · rcases le_or_gt c 423 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 29 423 13 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 29 c 13 29 424 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 226 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 31 226 13 31 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 31 c 13 31 227 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 107 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 37 107 13 37 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 37 c 13 37 108 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 84 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 41 84 13 41 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 41 c 13 41 85 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 77 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 43 77 13 43 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 43 c 13 43 78 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 67 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 47 67 13 47 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 47 c 13 47 68 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 58 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 53 58 13 53 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 53 c 13 53 59 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 38 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 17 b c 17 38 40 le_rfl h (by omega)) (by norm_num ))
      · rcases P18_38 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl
        · rcases le_or_gt c 737 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 19 737 17 19 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 19 c 17 19 738 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 105 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 23 105 17 23 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 23 c 17 23 106 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 56 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 29 56 17 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 29 c 17 29 57 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 50 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 31 50 17 31 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 31 c 17 31 51 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 40 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 37 40 17 37 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 37 c 17 37 41 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 34 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 19 b c 19 34 36 le_rfl h (by omega)) (by norm_num ))
      · rcases P20_34 b hb (by omega) h with rfl | rfl | rfl
        · rcases le_or_gt c 67 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 23 67 19 23 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 23 c 19 23 68 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 43 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 29 43 19 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 29 c 19 29 44 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 39 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 31 39 19 31 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 31 c 19 31 40 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 30 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 23 b c 23 30 32 le_rfl h (by omega)) (by norm_num ))
      · rcases P24_30 b hb (by omega) h with rfl
        · rcases le_or_gt c 31 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 23 29 31 23 29 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 23 29 c 23 29 32 le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (kb : a < b) (kc : b < c) (z : ℤ) :
    ∑ d ∈ ((2 * a * b * c ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c ha hb hc ta tb tc nab nac nbc] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 + 1) + 1 / (2 * (c : ℚ) + 1) + 1 / (2 * (c : ℚ) ^ 2 + 1) + 1 / (2 * (b : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / (2 * (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c 3 5 7 (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c ha hb hc ma (by omega) mb kb nab mc kc nac nbc
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770P7c

-- n = p * q * r * s with distinct odd primes (p:1:3,q:1:prev+2,r:1:prev+2,s:1:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((9 : ℚ) + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((7 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1)) : ℚ) < 2. F is never 1:
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770F5



theorem lo0t1 (p q r s : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1)
    + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1)
    + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1)
    + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (p q r s : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((p : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1)
    + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1)
    + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1)
    + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) := by positivity
  linarith


theorem lo2t1 (p q r s : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1)
    + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1)
    + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) := by positivity
  linarith


theorem lo3t1 (p q r s : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((r : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1)
    + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) := by positivity
  linarith

theorem anti (p q r s p' q' r' s' : ℕ) (hp : p' ≤ p) (hq : q' ≤ q) (hr : r' ≤ r) (hs : s' ≤ s) :
    ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((s' : ℚ) + 1) + 1 / ((r' : ℚ) + 1) + 1 / ((r' : ℚ) * (s' : ℚ) + 1) + 1 / ((q' : ℚ) + 1) + 1 / ((q' : ℚ) * (s' : ℚ) + 1) + 1 / ((q' : ℚ) * (r' : ℚ) + 1) + 1 / ((q' : ℚ) * (r' : ℚ) * (s' : ℚ) + 1) + 1 / ((p' : ℚ) + 1) + 1 / ((p' : ℚ) * (s' : ℚ) + 1) + 1 / ((p' : ℚ) * (r' : ℚ) + 1) + 1 / ((p' : ℚ) * (r' : ℚ) * (s' : ℚ) + 1) + 1 / ((p' : ℚ) * (q' : ℚ) + 1) + 1 / ((p' : ℚ) * (q' : ℚ) * (s' : ℚ) + 1) + 1 / ((p' : ℚ) * (q' : ℚ) * (r' : ℚ) + 1) + 1 / ((p' : ℚ) * (q' : ℚ) * (r' : ℚ) * (s' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (tp : 2 < p) (tq : 2 < q) (tr : 2 < r) (ts : 2 < s) (npq : p ≠ q) (npr : p ≠ r) (nps : p ≠ s) (nqr : q ≠ r) (nqs : q ≠ s) (nrs : r ≠ s) :
    ∑ d ∈ ((p * q * r * s : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) := by
  have op := hp.one_lt
  have oq := hq.one_lt
  have or := hr.one_lt
  have os := hs.one_lt
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 npq
  have cpr : p.Coprime r := (Nat.coprime_primes hp hr).2 npr
  have cps : p.Coprime s := (Nat.coprime_primes hp hs).2 nps
  have cqr : q.Coprime r := (Nat.coprime_primes hq hr).2 nqr
  have cqs : q.Coprime s := (Nat.coprime_primes hq hs).2 nqs
  have crs : r.Coprime s := (Nat.coprime_primes hr hs).2 nrs
  rw [sum_div_mul (Nat.Coprime.mul (Nat.Coprime.mul cps cqs) crs), sum_div_mul (Nat.Coprime.mul cpr cqr), sum_div_mul cpq]
  rw [hp.divisors, hq.divisors, hr.divisors, hs.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ p by omega), Finset.sum_pair (show (1 : ℕ) ≠ q by omega), Finset.sum_pair (show (1 : ℕ) ≠ r by omega), Finset.sum_pair (show (1 : ℕ) ≠ s by omega)]
  try simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_7 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 7) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 7 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_15 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 15) : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 := by
  have key : ∀ w, 4 ≤ w → w < 15 → w.Prime → w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_10 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 10) : v = 7 := by
  have key : ∀ w, 6 ≤ w → w < 10 → w.Prime → w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_153 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 153) : v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 := by
  have key : ∀ w, 6 ≤ w → w < 153 → w.Prime → w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_15 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 15) : v = 11 ∨ v = 13 := by
  have key : ∀ w, 8 ≤ w → w < 15 → w.Prime → w = 11 ∨ w = 13 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_38 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 38) : v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 := by
  have key : ∀ w, 8 ≤ w → w < 38 → w.Prime → w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_20 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 20) : v = 13 ∨ v = 17 ∨ v = 19 := by
  have key : ∀ w, 12 ≤ w → w < 20 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_18 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 18) : v = 17 := by
  have key : ∀ w, 14 ≤ w → w < 18 → w.Prime → w = 17 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (mp : p % 2 = 1) (kp : 3 ≤ p) (mq : q % 2 = 1) (kq : p < q) (dpq : p ≠ q) (mr : r % 2 = 1) (kr : q < r) (dpr : p ≠ r) (dqr : q ≠ r) (ms : s % 2 = 1) (ks : r < s) (dps : p ≠ s) (dqs : q ≠ s) (drs : r ≠ s) :
    ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 7 p with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti p q r s 7 9 11 13  h (by omega) (by omega) (by omega)) (by norm_num ))
  · rcases P3_7 p hp (by omega) h with rfl | rfl
    · rcases le_or_gt 15 q with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 q r s 3 15 17 19 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P4_15 q hq (by omega) h with rfl | rfl | rfl | rfl
        · rcases le_or_gt 153 r with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 r s 3 5 153 155 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P6_153 r hr (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 5 7 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 11 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 13 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 17 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 19 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 23 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 29 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 31 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 37 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 41 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 43 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 47 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 53 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 59 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 61 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 67 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 71 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 73 s (by norm_num ))
            · rcases le_or_gt s 2122 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 79 2122 3 5 79 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 s 3 5 79 2123 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 939 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 83 939 3 5 83 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 s 3 5 83 940 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 538 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 89 538 3 5 89 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 s 3 5 89 539 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 361 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 97 361 3 5 97 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 s 3 5 97 362 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 315 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 101 315 3 5 101 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 s 3 5 101 316 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 298 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 103 298 3 5 103 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 s 3 5 103 299 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 269 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 107 269 3 5 107 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 s 3 5 107 270 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 257 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 109 257 3 5 109 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 s 3 5 109 258 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 237 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 113 237 3 5 113 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 s 3 5 113 238 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 193 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 127 193 3 5 127 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 s 3 5 127 194 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 184 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 131 184 3 5 131 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 s 3 5 131 185 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 174 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 137 174 3 5 137 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 s 3 5 137 175 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 171 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 139 171 3 5 139 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 s 3 5 139 172 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 158 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 149 158 3 5 149 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 s 3 5 149 159 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 155 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 151 155 3 5 151 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 s 3 5 151 156 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 38 r with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 r s 3 7 38 40 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P8_38 r hr (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 7 11 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 13 s (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 17 s (by norm_num ))
            · rcases le_or_gt s 684 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 684 3 7 19 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 s 3 7 19 685 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 102 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 102 3 7 23 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 s 3 7 23 103 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 54 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 54 3 7 29 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 s 3 7 29 55 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 49 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 49 3 7 31 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 s 3 7 31 50 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 39 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 39 3 7 37 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 s 3 7 37 40 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 20 r with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 r s 3 11 20 22 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P12_20 r hr (by omega) h with rfl | rfl | rfl
            · rcases le_or_gt s 48 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 48 3 11 13 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 s 3 11 13 49 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 27 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 27 3 11 17 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 s 3 11 17 28 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 23 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 19 23 3 11 19 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 s 3 11 19 24 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 18 r with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 r s 3 13 18 20 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P14_18 r hr (by omega) h with rfl
            · rcases le_or_gt s 20 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 17 20 3 13 17 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 17 s 3 13 17 21 le_rfl le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 10 q with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 q r s 5 10 12 14 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P6_10 q hq (by omega) h with rfl
        · rcases le_or_gt 15 r with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 r s 5 7 15 17 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P8_15 r hr (by omega) h with rfl | rfl
            · rcases le_or_gt s 22 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 22 5 7 11 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 s 5 7 11 23 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt s 17 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 13 17 5 7 13 s le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 s 5 7 13 18 le_rfl le_rfl le_rfl h) (by norm_num ))

theorem not_int_of_four_odd_primes (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (tp : 2 < p) (tq : 2 < q) (tr : 2 < r) (ts : 2 < s) (npq : p ≠ q) (npr : p ≠ r) (nps : p ≠ s) (nqr : q ≠ r) (nqs : q ≠ s) (nrs : r ≠ s) (kq : p < q) (kr : q < r) (ks : r < s) (z : ℤ) :
    ∑ d ∈ ((p * q * r * s : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq p q r s hp hq hr hs tp tq tr ts npq npr nps nqr nqs nrs] at hz
  have mp : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have mq : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have mr : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have ms : s % 2 = 1 := Nat.odd_iff.mp (hs.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti p q r s 3 5 7 9 (by omega) (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 p q r s hp hq hr hs mp (by omega) mq kq npq mr kr npr nqr ms ks nps nqs nrs
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770F5

-- n = r ^ 2 * p * q with distinct odd primes (r:2:3,p:1:3,q:1:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (3 : ℚ) + 1) + 1 / ((3 : ℚ) * (3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (3 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (3 : ℚ) * (5 : ℚ) + 1)) : ℚ) < 2. ((1 / (1 + 1) + 1 / ((1 : ℚ) + 1) + 1 / ((never : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) * (1 : ℚ) + 1)) : ℚ):
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770F6



theorem lo0t1 (r p q : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1)
    + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1)
    + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (r p q : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1)
    + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1)
    + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1) := by positivity
  linarith


theorem lo2t1 (r p q : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1)
    + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1) := by positivity
  linarith

theorem anti (r p q r' p' q' : ℕ) (hr : r' ≤ r) (hp : p' ≤ p) (hq : q' ≤ q) :
    ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((q' : ℚ) + 1) + 1 / ((p' : ℚ) + 1) + 1 / ((p' : ℚ) * (q' : ℚ) + 1) + 1 / ((r' : ℚ) + 1) + 1 / ((r' : ℚ) * (q' : ℚ) + 1) + 1 / ((r' : ℚ) * (p' : ℚ) + 1) + 1 / ((r' : ℚ) * (p' : ℚ) * (q' : ℚ) + 1) + 1 / ((r' : ℚ) ^ 2 + 1) + 1 / ((r' : ℚ) ^ 2 * (q' : ℚ) + 1) + 1 / ((r' : ℚ) ^ 2 * (p' : ℚ) + 1) + 1 / ((r' : ℚ) ^ 2 * (p' : ℚ) * (q' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (r p q : ℕ) (hr : r.Prime) (hp : p.Prime) (hq : q.Prime) (tr : 2 < r) (tp : 2 < p) (tq : 2 < q) (nrp : r ≠ p) (nrq : r ≠ q) (npq : p ≠ q) :
    ∑ d ∈ ((r ^ 2 * p * q : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1)) : ℚ) := by
  have or := hr.one_lt
  have op := hp.one_lt
  have oq := hq.one_lt
  have crp : r.Coprime p := (Nat.coprime_primes hr hp).2 nrp
  have crq : r.Coprime q := (Nat.coprime_primes hr hq).2 nrq
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 npq
  rw [sum_div_mul (Nat.Coprime.mul (Nat.Coprime.pow_left 2 crq) cpq), sum_div_mul (Nat.Coprime.pow_left 2 crp)]
  rw [Nat.divisors_prime_pow hr 2, hp.divisors, hq.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ r by omega), Finset.sum_pair (show (1 : ℕ) ≠ p by omega), Finset.sum_pair (show (1 : ℕ) ≠ q by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_4 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 4) : v = 3 := by
  have key : ∀ w, 3 ≤ w → w < 4 → w.Prime → w = 3 := by decide +kernel
  exact key v h1 h2 hv

theorem P3_5 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 5) : v = 3 := by
  have key : ∀ w, 3 ≤ w → w < 5 → w.Prime → w = 3 := by decide +kernel
  exact key v h1 h2 hv

theorem P3_6 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 6) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 6 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P3_8 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 8) : v = 3 ∨ v = 5 ∨ v = 7 := by
  have key : ∀ w, 3 ≤ w → w < 8 → w.Prime → w = 3 ∨ w = 5 ∨ w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem P3_19 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 19) : v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 := by
  have key : ∀ w, 3 ≤ w → w < 19 → w.Prime → w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 := by decide +kernel
  exact key v h1 h2 hv

theorem P3_78 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 78) : v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 := by
  have key : ∀ w, 3 ≤ w → w < 78 → w.Prime → w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (r p q : ℕ) (hr : r.Prime) (hp : p.Prime) (hq : q.Prime) (mr : r % 2 = 1) (kr : 3 ≤ r) (mp : p % 2 = 1) (kp : 3 ≤ p) (drp : r ≠ p) (mq : q % 2 = 1) (kq : p < q) (drq : r ≠ q) (dpq : p ≠ q) :
    ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 78 r with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti r p q 78 3 5  h (by omega) (by omega)) (by norm_num ))
  · rcases P3_78 r hr (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases le_or_gt 19 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 p q 3 19 21 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_19 p hp (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · exact ne_of_gt (lo2t1 3 5 q (by norm_num ))
        · exact ne_of_gt (lo2t1 3 7 q (by norm_num ))
        · rcases le_or_gt q 57 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 57 3 11 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 q 3 11 58 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt q 33 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 33 3 13 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 q 3 13 34 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt q 21 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 21 3 17 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 q 3 17 22 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 8 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 p q 5 8 10 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_8 p hp (by omega) h with rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 5 3 q (by norm_num ))
        · omega
        · rcases le_or_gt q 9 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 9 5 7 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 q 5 7 10 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 6 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 7 p q 7 6 8 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_6 p hp (by omega) h with rfl | rfl
        · rcases le_or_gt q 28 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 7 3 28 7 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 7 3 q 7 3 29 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt q 8 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 7 5 8 7 5 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 7 5 q 7 5 9 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 5 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 11 p q 11 5 7 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_5 p hp (by omega) h with rfl
        · rcases le_or_gt q 10 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 11 3 10 11 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 11 3 q 11 3 11 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 13 p q 13 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 9 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 13 3 9 13 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 13 3 q 13 3 10 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 17 p q 17 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 7 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 17 3 7 17 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 17 3 q 17 3 8 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 19 p q 19 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 7 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 19 3 7 19 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 19 3 q 19 3 8 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 23 p q 23 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 6 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 23 3 6 23 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 23 3 q 23 3 7 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 29 p q 29 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 29 3 5 29 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 29 3 q 29 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 31 p q 31 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 31 3 5 31 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 31 3 q 31 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 37 p q 37 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 37 3 5 37 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 37 3 q 37 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 41 p q 41 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 41 3 5 41 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 41 3 q 41 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 43 p q 43 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 43 3 5 43 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 43 3 q 43 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 47 p q 47 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 47 3 5 47 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 47 3 q 47 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 53 p q 53 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 53 3 5 53 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 53 3 q 53 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 59 p q 59 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 59 3 5 59 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 59 3 q 59 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 61 p q 61 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 61 3 5 61 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 61 3 q 61 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 67 p q 67 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 67 3 5 67 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 67 3 q 67 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 71 p q 71 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 71 3 5 71 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 71 3 q 71 3 6 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 4 p with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 73 p q 73 4 6 le_rfl h (by omega)) (by norm_num ))
      · rcases P3_4 p hp (by omega) h with rfl
        · rcases le_or_gt q 5 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 73 3 5 73 3 q le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 73 3 q 73 3 6 le_rfl le_rfl h) (by norm_num ))

theorem not_int_of_odd_two_primes_mul_sq (r p q : ℕ) (hr : r.Prime) (hp : p.Prime) (hq : q.Prime) (tr : 2 < r) (tp : 2 < p) (tq : 2 < q) (nrp : r ≠ p) (nrq : r ≠ q) (npq : p ≠ q) (kq : p < q) (z : ℤ) :
    ∑ d ∈ ((r ^ 2 * p * q : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq r p q hr hp hq tr tp tq nrp nrq npq] at hz
  have mr : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have mp : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have mq : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) + 1) + 1 / ((r : ℚ) * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 + 1) + 1 / ((r : ℚ) ^ 2 * (q : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) + 1) + 1 / ((r : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti r p q 3 3 5 (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 r p q hr hp hq mr (by omega) mp (by omega) nrp mq kq nrq npq
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770F6

-- n = a * b ^ 2 * c ^ 2 with distinct odd primes (a:1:3,b:2:prev+2,c:2:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((7 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((5 : ℚ) ^ 2 * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 * (7 : ℚ) ^ 2 + 1)) : ℚ) < 2. ((1 / (1 + 1) + 1 / ((1 : ℚ) + 1) + 1 / ((1 : ℚ) ^ 2 + 1) + 1 / ((never : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / ((never : ℚ) ^ 2 + 1) + 1 / ((never : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / ((never : ℚ) ^ 2 * (1 : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) * (never : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) * (never : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) * (never : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) ^ 2 * (1 : ℚ) ^ 2 + 1)) : ℚ):
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P10a



theorem lo0t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) := by positivity
  linarith


theorem lo1t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) := by positivity
  linarith


theorem lo2t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) := by positivity
  linarith

theorem anti (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((c' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((b' : ℚ) ^ 2 * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 * (c' : ℚ) ^ 2 + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    ∑ d ∈ ((a * b ^ 2 * c ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  rw [sum_div_mul (Nat.Coprime.pow_right 2 (Nat.Coprime.mul cac (Nat.Coprime.pow_left 2 cbc))), sum_div_mul (Nat.Coprime.pow_right 2 cab)]
  rw [ha.divisors, Nat.divisors_prime_pow hb 2, Nat.divisors_prime_pow hc 2]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_6 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 6) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 6 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_11 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 11) : v = 5 ∨ v = 7 := by
  have key : ∀ w, 4 ≤ w → w < 11 → w.Prime → w = 5 ∨ w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_8 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 8) : v = 7 := by
  have key : ∀ w, 6 ≤ w → w < 8 → w.Prime → w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 6 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c 6 8 10  h (by omega) (by omega)) (by norm_num ))
  · rcases P3_6 a ha (by omega) h with rfl | rfl
    · rcases le_or_gt 11 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 b c 3 11 13 le_rfl h (by omega)) (by norm_num ))
      · rcases P4_11 b hb (by omega) h with rfl | rfl
        · exact ne_of_gt (lo2t1 3 5 c (by norm_num ))
        · rcases le_or_gt c 29 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 3 7 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 c 3 7 30 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 8 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 b c 5 8 10 le_rfl h (by omega)) (by norm_num ))
      · rcases P6_8 b hb (by omega) h with rfl
        · rcases le_or_gt c 9 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 9 5 7 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 c 5 7 10 le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (kb : a < b) (kc : b < c) (z : ℤ) :
    ∑ d ∈ ((a * b ^ 2 * c ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c ha hb hc ta tb tc nab nac nbc] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c 3 5 7 (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c ha hb hc ma (by omega) mb kb nab mc kc nac nbc
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770P10a

-- n = a ^ 2 * b * c ^ 2 with distinct odd primes (a:2:3,b:1:prev+2,c:2:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((7 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) * (7 : ℚ) ^ 2 + 1)) : ℚ) < 2. ((1 / (1 + 1) + 1 / ((1 : ℚ) + 1) + 1 / ((1 : ℚ) ^ 2 + 1) + 1 / ((never : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) * (never : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (1 : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) * (1 : ℚ) ^ 2 + 1)) : ℚ):
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P10b



theorem lo0t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) := by positivity
  linarith


theorem lo1t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) := by positivity
  linarith


theorem lo2t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1) := by positivity
  linarith

theorem anti (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((c' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) * (c' : ℚ) ^ 2 + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    ∑ d ∈ ((a ^ 2 * b * c ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  rw [sum_div_mul (Nat.Coprime.pow_right 2 (Nat.Coprime.mul (Nat.Coprime.pow_left 2 cac) cbc)), sum_div_mul (Nat.Coprime.pow_left 2 cab)]
  rw [Nat.divisors_prime_pow ha 2, hb.divisors, Nat.divisors_prime_pow hc 2]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_6 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 6) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 6 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_19 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 19) : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 := by
  have key : ∀ w, 4 ≤ w → w < 19 → w.Prime → w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_8 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 8) : v = 7 := by
  have key : ∀ w, 6 ≤ w → w < 8 → w.Prime → w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 6 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c 6 8 10  h (by omega) (by omega)) (by norm_num ))
  · rcases P3_6 a ha (by omega) h with rfl | rfl
    · rcases le_or_gt 19 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 b c 3 19 21 le_rfl h (by omega)) (by norm_num ))
      · rcases P4_19 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 3 5 c (by norm_num ))
        · exact ne_of_gt (lo2t1 3 7 c (by norm_num ))
        · rcases le_or_gt c 58 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 58 3 11 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 c 3 11 59 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 34 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 34 3 13 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 c 3 13 35 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 22 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 22 3 17 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 c 3 17 23 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 8 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 b c 5 8 10 le_rfl h (by omega)) (by norm_num ))
      · rcases P6_8 b hb (by omega) h with rfl
        · rcases le_or_gt c 10 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 10 5 7 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 c 5 7 11 le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (kb : a < b) (kc : b < c) (z : ℤ) :
    ∑ d ∈ ((a ^ 2 * b * c ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c ha hb hc ta tb tc nab nac nbc] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c 3 5 7 (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c ha hb hc ma (by omega) mb kb nab mc kc nac nbc
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770P10b

-- n = a ^ 2 * b ^ 2 * c with distinct odd primes (a:2:3,b:2:prev+2,c:1:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) ^ 2 * (7 : ℚ) + 1)) : ℚ) < 2. ((1 / (1 + 1) + 1 / ((1 : ℚ) + 1) + 1 / ((never : ℚ) + 1) + 1 / ((never : ℚ) * (1 : ℚ) + 1) + 1 / ((never : ℚ) ^ 2 + 1) + 1 / ((never : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / ((is : ℚ) + 1) + 1 / ((is : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) * (never : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) * (never : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) ^ 2 * (1 : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) * (1 : ℚ) + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) ^ 2 + 1) + 1 / ((is : ℚ) ^ 2 * (never : ℚ) ^ 2 * (1 : ℚ) + 1)) : ℚ):
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P10c



theorem lo0t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) := by positivity
  linarith


theorem lo2t1 (a b c : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1) := by positivity
  linarith

theorem anti (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) ^ 2 * (c' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    ∑ d ∈ ((a ^ 2 * b ^ 2 * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  rw [sum_div_mul (Nat.Coprime.mul (Nat.Coprime.pow_left 2 cac) (Nat.Coprime.pow_left 2 cbc)), sum_div_mul (Nat.Coprime.pow_right 2 (Nat.Coprime.pow_left 2 cab))]
  rw [Nat.divisors_prime_pow ha 2, Nat.divisors_prime_pow hb 2, hc.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_6 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 6) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 6 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_19 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 19) : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 := by
  have key : ∀ w, 4 ≤ w → w < 19 → w.Prime → w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_8 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 8) : v = 7 := by
  have key : ∀ w, 6 ≤ w → w < 8 → w.Prime → w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) :
    ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 6 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c 6 8 10  h (by omega) (by omega)) (by norm_num ))
  · rcases P3_6 a ha (by omega) h with rfl | rfl
    · rcases le_or_gt 19 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 b c 3 19 21 le_rfl h (by omega)) (by norm_num ))
      · rcases P4_19 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 3 5 c (by norm_num ))
        · exact ne_of_gt (lo2t1 3 7 c (by norm_num ))
        · rcases le_or_gt c 102 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 102 3 11 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 c 3 11 103 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 42 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 42 3 13 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 c 3 13 43 le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt c 23 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 23 3 17 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 c 3 17 24 le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 8 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 b c 5 8 10 le_rfl h (by omega)) (by norm_num ))
      · rcases P6_8 b hb (by omega) h with rfl
        · rcases le_or_gt c 12 with h | h
          · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 12 5 7 c le_rfl le_rfl h))
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 c 5 7 13 le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (kb : a < b) (kc : b < c) (z : ℤ) :
    ∑ d ∈ ((a ^ 2 * b ^ 2 * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c ha hb hc ta tb tc nab nac nbc] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c 3 5 7 (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c ha hb hc ma (by omega) mb kb nab mc kc nac nbc
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770P10c

-- n = a ^ 2 * b * c * d with distinct odd primes (a:2:3,b:1:prev+2,c:1:prev+2,d:1:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((9 : ℚ) + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((7 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) ^ 2 * (9 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) ^ 2 * (5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1)) : ℚ) < 2. F is never 1:
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P111



theorem lo0t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1)
    + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1)
    + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) := by positivity
  linarith


theorem lo2t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) := by positivity
  linarith


theorem lo3t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) := by positivity
  linarith

theorem anti (a b c d a' b' c' d' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) :
    ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((d' : ℚ) + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((c' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) ^ 2 * (d' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) ^ 2 * (b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d) :
    ∑ d ∈ ((a ^ 2 * b * c * d : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have od := hd.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cad : a.Coprime d := (Nat.coprime_primes ha hd).2 nad
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  have cbd : b.Coprime d := (Nat.coprime_primes hb hd).2 nbd
  have ccd : c.Coprime d := (Nat.coprime_primes hc hd).2 ncd
  rw [sum_div_mul (Nat.Coprime.mul (Nat.Coprime.mul (Nat.Coprime.pow_left 2 cad) cbd) ccd), sum_div_mul (Nat.Coprime.mul (Nat.Coprime.pow_left 2 cac) cbc), sum_div_mul (Nat.Coprime.pow_left 2 cab)]
  rw [Nat.divisors_prime_pow ha 2, hb.divisors, hc.divisors, hd.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega), Finset.sum_pair (show (1 : ℕ) ≠ d by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_7 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 7) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 7 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_28 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 28) : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 := by
  have key : ∀ w, 4 ≤ w → w < 28 → w.Prime → w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_12 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 12) : v = 7 ∨ v = 11 := by
  have key : ∀ w, 6 ≤ w → w < 12 → w.Prime → w = 7 ∨ w = 11 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_20 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 20) : v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 := by
  have key : ∀ w, 8 ≤ w → w < 20 → w.Prime → w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_14 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 14) : v = 13 := by
  have key : ∀ w, 12 ≤ w → w < 14 → w.Prime → w = 13 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_115 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 115) : v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 := by
  have key : ∀ w, 12 ≤ w → w < 115 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_68 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 68) : v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 := by
  have key : ∀ w, 14 ≤ w → w < 68 → w.Prime → w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 := by decide +kernel
  exact key v h1 h2 hv

theorem P18_44 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 44) : v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 := by
  have key : ∀ w, 18 ≤ w → w < 44 → w.Prime → w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 := by decide +kernel
  exact key v h1 h2 hv

theorem P20_39 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 39) : v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 := by
  have key : ∀ w, 20 ≤ w → w < 39 → w.Prime → w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 := by decide +kernel
  exact key v h1 h2 hv

theorem P24_33 (v : ℕ) (hv : v.Prime) (h1 : 24 ≤ v) (h2 : v < 33) : v = 29 ∨ v = 31 := by
  have key : ∀ w, 24 ≤ w → w < 33 → w.Prime → w = 29 ∨ w = 31 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) :
    ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 7 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c d 7 9 11 13  h (by omega) (by omega) (by omega)) (by norm_num ))
  · rcases P3_7 a ha (by omega) h with rfl | rfl
    · rcases le_or_gt 28 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 b c d 3 28 30 32 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P4_28 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 3 5 c d (by norm_num ))
        · exact ne_of_gt (lo2t1 3 7 c d (by norm_num ))
        · rcases le_or_gt 115 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 c d 3 11 115 117 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P12_115 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 11 13 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 17 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 19 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 23 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 29 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 31 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 37 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 41 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 43 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 47 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 11 53 d (by norm_num ))
            · rcases le_or_gt d 1846 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 59 1846 3 11 59 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 59 d 3 11 59 1847 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 928 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 61 928 3 11 61 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 61 d 3 11 61 929 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 400 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 67 400 3 11 67 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 67 d 3 11 67 401 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 301 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 71 301 3 11 71 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 71 d 3 11 71 302 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 270 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 73 270 3 11 73 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 73 d 3 11 73 271 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 212 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 79 212 3 11 79 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 79 d 3 11 79 213 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 188 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 83 188 3 11 83 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 83 d 3 11 83 189 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 163 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 89 163 3 11 89 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 89 d 3 11 89 164 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 142 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 97 142 3 11 97 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 97 d 3 11 97 143 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 134 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 101 134 3 11 101 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 101 d 3 11 101 135 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 131 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 103 131 3 11 103 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 103 d 3 11 103 132 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 125 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 107 125 3 11 107 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 107 d 3 11 107 126 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 122 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 109 122 3 11 109 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 109 d 3 11 109 123 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 117 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 113 117 3 11 113 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 113 d 3 11 113 118 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 68 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 c d 3 13 68 70 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P14_68 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 13 17 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 13 19 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 13 23 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 13 29 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 13 31 d (by norm_num ))
            · rcases le_or_gt d 413 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 37 413 3 13 37 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 37 d 3 13 37 414 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 203 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 41 203 3 13 41 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 41 d 3 13 41 204 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 166 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 43 166 3 13 43 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 43 d 3 13 43 167 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 126 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 47 126 3 13 47 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 47 d 3 13 47 127 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 97 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 53 97 3 13 53 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 53 d 3 13 53 98 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 82 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 59 82 3 13 59 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 59 d 3 13 59 83 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 78 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 61 78 3 13 61 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 61 d 3 13 61 79 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 70 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 67 70 3 13 67 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 67 d 3 13 67 71 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 44 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 c d 3 17 44 46 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P18_44 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 17 19 d (by norm_num ))
            · rcases le_or_gt d 372 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 23 372 3 17 23 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 23 d 3 17 23 373 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 90 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 29 90 3 17 29 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 29 d 3 17 29 91 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 76 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 31 76 3 17 31 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 31 d 3 17 31 77 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 55 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 37 55 3 17 37 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 37 d 3 17 37 56 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 48 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 41 48 3 17 41 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 41 d 3 17 41 49 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 45 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 17 43 45 3 17 43 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 17 43 d 3 17 43 46 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 39 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 19 c d 3 19 39 41 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P20_39 c hc (by omega) h with rfl | rfl | rfl | rfl
            · rcases le_or_gt d 122 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 19 23 122 3 19 23 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 19 23 d 3 19 23 123 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 60 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 19 29 60 3 19 29 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 19 29 d 3 19 29 61 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 53 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 19 31 53 3 19 31 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 19 31 d 3 19 31 54 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 41 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 19 37 41 3 19 37 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 19 37 d 3 19 37 42 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 33 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 23 c d 3 23 33 35 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P24_33 c hc (by omega) h with rfl | rfl
            · rcases le_or_gt d 39 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 23 29 39 3 23 29 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 23 29 d 3 23 29 40 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 36 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 23 31 36 3 23 31 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 23 31 d 3 23 31 37 le_rfl le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 12 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 b c d 5 12 14 16 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P6_12 b hb (by omega) h with rfl | rfl
        · rcases le_or_gt 20 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 c d 5 7 20 22 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P8_20 c hc (by omega) h with rfl | rfl | rfl | rfl
            · rcases le_or_gt d 97 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 97 5 7 11 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 d 5 7 11 98 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 45 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 13 45 5 7 13 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 d 5 7 13 46 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 25 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 17 25 5 7 17 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 17 d 5 7 17 26 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 22 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 19 22 5 7 19 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 19 d 5 7 19 23 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 14 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 11 c d 5 11 14 16 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P12_14 c hc (by omega) h with rfl
            · rcases le_or_gt d 15 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 11 13 15 5 11 13 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 11 13 d 5 11 13 16 le_rfl le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d) (kb : a < b) (kc : b < c) (kd : c < d) (z : ℤ) :
    ∑ d ∈ ((a ^ 2 * b * c * d : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c d ha hb hc hd ta tb tc td nab nac nad nbc nbd ncd] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have md : d % 2 = 1 := Nat.odd_iff.mp (hd.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) ^ 2 * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c d 3 5 7 9 (by omega) (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c d ha hb hc hd ma (by omega) mb kb nab mc kc nac nbc md kd nad nbd ncd
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770P111

-- n = a * b ^ 2 * c * d with distinct odd primes (a:1:3,b:2:prev+2,c:1:prev+2,d:1:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((9 : ℚ) + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((7 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) ^ 2 * (9 : ℚ) + 1) + 1 / ((5 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((5 : ℚ) ^ 2 * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) ^ 2 * (7 : ℚ) * (9 : ℚ) + 1)) : ℚ) < 2. F is never 1:
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P112



theorem lo0t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1)
    + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1)
    + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) := by positivity
  linarith


theorem lo2t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1)
    + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) := by positivity
  linarith


theorem lo3t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) := by positivity
  linarith

theorem anti (a b c d a' b' c' d' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) :
    ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((d' : ℚ) + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((c' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) ^ 2 * (d' : ℚ) + 1) + 1 / ((b' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((b' : ℚ) ^ 2 * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) ^ 2 * (c' : ℚ) * (d' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d) :
    ∑ d ∈ ((a * b ^ 2 * c * d : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have od := hd.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cad : a.Coprime d := (Nat.coprime_primes ha hd).2 nad
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  have cbd : b.Coprime d := (Nat.coprime_primes hb hd).2 nbd
  have ccd : c.Coprime d := (Nat.coprime_primes hc hd).2 ncd
  rw [sum_div_mul (Nat.Coprime.mul (Nat.Coprime.mul cad (Nat.Coprime.pow_left 2 cbd)) ccd), sum_div_mul (Nat.Coprime.mul cac (Nat.Coprime.pow_left 2 cbc)), sum_div_mul (Nat.Coprime.pow_right 2 cab)]
  rw [ha.divisors, Nat.divisors_prime_pow hb 2, hc.divisors, hd.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega), Finset.sum_pair (show (1 : ℕ) ≠ d by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_7 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 7) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 7 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_15 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 15) : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 := by
  have key : ∀ w, 4 ≤ w → w < 15 → w.Prime → w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_10 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 10) : v = 7 := by
  have key : ∀ w, 6 ≤ w → w < 10 → w.Prime → w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_17 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 17) : v = 11 ∨ v = 13 := by
  have key : ∀ w, 8 ≤ w → w < 17 → w.Prime → w = 11 ∨ w = 13 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_58 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 58) : v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 := by
  have key : ∀ w, 8 ≤ w → w < 58 → w.Prime → w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_23 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 23) : v = 13 ∨ v = 17 ∨ v = 19 := by
  have key : ∀ w, 12 ≤ w → w < 23 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_19 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 19) : v = 17 := by
  have key : ∀ w, 14 ≤ w → w < 19 → w.Prime → w = 17 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) :
    ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 7 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c d 7 9 11 13  h (by omega) (by omega) (by omega)) (by norm_num ))
  · rcases P3_7 a ha (by omega) h with rfl | rfl
    · rcases le_or_gt 15 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 b c d 3 15 17 19 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P4_15 b hb (by omega) h with rfl | rfl | rfl | rfl
        · exact ne_of_gt (lo2t1 3 5 c d (by norm_num ))
        · rcases le_or_gt 58 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 c d 3 7 58 60 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P8_58 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 7 11 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 13 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 17 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 19 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 23 d (by norm_num ))
            · rcases le_or_gt d 2618 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 2618 3 7 29 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 d 3 7 29 2619 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 409 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 409 3 7 31 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 d 3 7 31 410 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 135 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 135 3 7 37 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 d 3 7 37 136 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 101 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 41 101 3 7 41 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 41 d 3 7 41 102 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 90 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 43 90 3 7 43 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 43 d 3 7 43 91 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 77 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 47 77 3 7 47 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 47 d 3 7 47 78 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 65 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 53 65 3 7 53 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 53 d 3 7 53 66 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 23 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 c d 3 11 23 25 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P12_23 c hc (by omega) h with rfl | rfl | rfl
            · rcases le_or_gt d 79 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 79 3 11 13 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 d 3 11 13 80 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 34 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 34 3 11 17 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 d 3 11 17 35 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 28 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 19 28 3 11 19 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 d 3 11 19 29 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 19 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 c d 3 13 19 21 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P14_19 c hc (by omega) h with rfl
            · rcases le_or_gt d 22 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 17 22 3 13 17 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 17 d 3 13 17 23 le_rfl le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 10 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 b c d 5 10 12 14 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P6_10 b hb (by omega) h with rfl
        · rcases le_or_gt 17 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 c d 5 7 17 19 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P8_17 c hc (by omega) h with rfl | rfl
            · rcases le_or_gt d 39 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 39 5 7 11 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 d 5 7 11 40 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 26 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 13 26 5 7 13 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 d 5 7 13 27 le_rfl le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d) (kb : a < b) (kc : b < c) (kd : c < d) (z : ℤ) :
    ∑ d ∈ ((a * b ^ 2 * c * d : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c d ha hb hc hd ta tb tc td nab nac nad nbc nbd ncd] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have md : d % 2 = 1 := Nat.odd_iff.mp (hd.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) ^ 2 * (c : ℚ) * (d : ℚ) + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c d 3 5 7 9 (by omega) (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c d ha hb hc hd ma (by omega) mb kb nab mc kc nac nbc md kd nad nbd ncd
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770P112

-- n = a * b * c ^ 2 * d with distinct odd primes (a:1:3,b:1:prev+2,c:2:prev+2,d:1:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((9 : ℚ) + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((7 : ℚ) * (9 : ℚ) + 1) + 1 / ((7 : ℚ) ^ 2 + 1) + 1 / ((7 : ℚ) ^ 2 * (9 : ℚ) + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) * (7 : ℚ) ^ 2 * (9 : ℚ) + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (7 : ℚ) ^ 2 * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) ^ 2 * (9 : ℚ) + 1)) : ℚ) < 2. F is never 1:
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P113



theorem lo0t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1)
    + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) := by positivity
  linarith


theorem lo1t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1)
    + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) := by positivity
  linarith


theorem lo2t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1)
    + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) := by positivity
  linarith


theorem lo3t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) := by positivity
  linarith

theorem anti (a b c d a' b' c' d' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) :
    ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((d' : ℚ) + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((c' : ℚ) * (d' : ℚ) + 1) + 1 / ((c' : ℚ) ^ 2 + 1) + 1 / ((c' : ℚ) ^ 2 * (d' : ℚ) + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) * (c' : ℚ) ^ 2 * (d' : ℚ) + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (c' : ℚ) ^ 2 * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) ^ 2 * (d' : ℚ) + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d) :
    ∑ d ∈ ((a * b * c ^ 2 * d : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have od := hd.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cad : a.Coprime d := (Nat.coprime_primes ha hd).2 nad
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  have cbd : b.Coprime d := (Nat.coprime_primes hb hd).2 nbd
  have ccd : c.Coprime d := (Nat.coprime_primes hc hd).2 ncd
  rw [sum_div_mul (Nat.Coprime.mul (Nat.Coprime.mul cad cbd) (Nat.Coprime.pow_left 2 ccd)), sum_div_mul (Nat.Coprime.pow_right 2 (Nat.Coprime.mul cac cbc)), sum_div_mul cab]
  rw [ha.divisors, hb.divisors, Nat.divisors_prime_pow hc 2, hd.divisors]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega), Finset.sum_pair (show (1 : ℕ) ≠ d by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_7 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 7) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 7 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_15 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 15) : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 := by
  have key : ∀ w, 4 ≤ w → w < 15 → w.Prime → w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_10 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 10) : v = 7 := by
  have key : ∀ w, 6 ≤ w → w < 10 → w.Prime → w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_153 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 153) : v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 := by
  have key : ∀ w, 6 ≤ w → w < 153 → w.Prime → w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_15 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 15) : v = 11 ∨ v = 13 := by
  have key : ∀ w, 8 ≤ w → w < 15 → w.Prime → w = 11 ∨ w = 13 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_38 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 38) : v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 := by
  have key : ∀ w, 8 ≤ w → w < 38 → w.Prime → w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_21 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 21) : v = 13 ∨ v = 17 ∨ v = 19 := by
  have key : ∀ w, 12 ≤ w → w < 21 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_19 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 19) : v = 17 := by
  have key : ∀ w, 14 ≤ w → w < 19 → w.Prime → w = 17 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) :
    ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 7 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c d 7 9 11 13  h (by omega) (by omega) (by omega)) (by norm_num ))
  · rcases P3_7 a ha (by omega) h with rfl | rfl
    · rcases le_or_gt 15 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 b c d 3 15 17 19 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P4_15 b hb (by omega) h with rfl | rfl | rfl | rfl
        · rcases le_or_gt 153 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 c d 3 5 153 155 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P6_153 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 5 7 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 11 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 13 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 17 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 19 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 23 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 29 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 31 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 37 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 41 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 43 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 47 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 53 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 59 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 61 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 67 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 71 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 73 d (by norm_num ))
            · rcases le_or_gt d 3196 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 79 3196 3 5 79 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 d 3 5 79 3197 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 1086 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 83 1086 3 5 83 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 d 3 5 83 1087 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 577 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 89 577 3 5 89 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 d 3 5 89 578 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 376 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 97 376 3 5 97 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 d 3 5 97 377 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 325 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 101 325 3 5 101 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 d 3 5 101 326 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 306 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 103 306 3 5 103 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 d 3 5 103 307 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 275 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 107 275 3 5 107 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 d 3 5 107 276 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 263 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 109 263 3 5 109 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 d 3 5 109 264 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 242 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 113 242 3 5 113 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 d 3 5 113 243 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 195 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 127 195 3 5 127 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 d 3 5 127 196 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 186 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 131 186 3 5 131 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 d 3 5 131 187 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 175 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 137 175 3 5 137 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 d 3 5 137 176 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 172 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 139 172 3 5 139 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 d 3 5 139 173 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 159 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 149 159 3 5 149 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 d 3 5 149 160 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 156 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 151 156 3 5 151 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 d 3 5 151 157 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 38 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 c d 3 7 38 40 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P8_38 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 7 11 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 13 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 17 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 19 d (by norm_num ))
            · rcases le_or_gt d 126 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 126 3 7 23 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 d 3 7 23 127 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 58 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 58 3 7 29 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 d 3 7 29 59 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 51 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 51 3 7 31 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 d 3 7 31 52 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 40 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 40 3 7 37 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 d 3 7 37 41 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 21 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 c d 3 11 21 23 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P12_21 c hc (by omega) h with rfl | rfl | rfl
            · rcases le_or_gt d 67 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 67 3 11 13 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 d 3 11 13 68 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 29 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 29 3 11 17 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 d 3 11 17 30 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 25 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 19 25 3 11 19 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 d 3 11 19 26 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 19 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 c d 3 13 19 21 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P14_19 c hc (by omega) h with rfl
            · rcases le_or_gt d 21 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 17 21 3 13 17 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 17 d 3 13 17 22 le_rfl le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 10 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 b c d 5 10 12 14 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P6_10 b hb (by omega) h with rfl
        · rcases le_or_gt 15 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 c d 5 7 15 17 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P8_15 c hc (by omega) h with rfl | rfl
            · rcases le_or_gt d 27 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 27 5 7 11 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 d 5 7 11 28 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 19 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 13 19 5 7 13 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 d 5 7 13 20 le_rfl le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d) (kb : a < b) (kc : b < c) (kd : c < d) (z : ℤ) :
    ∑ d ∈ ((a * b * c ^ 2 * d : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c d ha hb hc hd ta tb tc td nab nac nad nbc nbd ncd] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have md : d % 2 = 1 := Nat.odd_iff.mp (hd.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) ^ 2 * (d : ℚ) + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c d 3 5 7 9 (by omega) (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c d ha hb hc hd ma (by omega) mb kb nab mc kc nac nbc md kd nad nbd ncd
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770P113

-- n = a * b * c * d ^ 2 with distinct odd primes (a:1:3,b:1:prev+2,c:1:prev+2,d:2:prev+2): the sum of 1/(d+1) over the divisors of n is not an
-- integer. The sum is ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) (explicit), antitone in each variable, 0 < F <= ((1 / (1 + 1) + 1 / ((9 : ℚ) + 1) + 1 / ((9 : ℚ) ^ 2 + 1) + 1 / ((7 : ℚ) + 1) + 1 / ((7 : ℚ) * (9 : ℚ) + 1) + 1 / ((7 : ℚ) * (9 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) + 1) + 1 / ((5 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) * (9 : ℚ) ^ 2 + 1) + 1 / ((5 : ℚ) * (7 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((5 : ℚ) * (7 : ℚ) * (9 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) + 1) + 1 / ((3 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (9 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (7 : ℚ) * (9 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (9 : ℚ) ^ 2 + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) * (9 : ℚ) + 1) + 1 / ((3 : ℚ) * (5 : ℚ) * (7 : ℚ) * (9 : ℚ) ^ 2 + 1)) : ℚ) < 2. F is never 1:
-- a case tree over prime prefixes (theorem c and its children c_<prefix>): either the terms in the
-- fixed primes already reach 1 (lo_k), or beyond an explicit bound F < 1 (anti), or an exact threshold
-- in the last prime. Bounds found by exact fractions (gentree.py, genfam.py), rechecked by norm_num.

namespace OMA315770P114



theorem lo0t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1)
    + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) := by positivity
  linarith


theorem lo1t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((a : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1)
    + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) := by positivity
  linarith


theorem lo2t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1)
    + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1)
    + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) := by positivity
  linarith


theorem lo3t1 (a b c d : ℕ) (h : 1 ≤ ((1 / (1 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1)) : ℚ)) : 1 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) := by
  have hpos : (0 : ℚ) < 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1)
    + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)
    + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) := by positivity
  linarith

theorem anti (a b c d a' b' c' d' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) :
    ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) ≤ ((1 / (1 + 1) + 1 / ((d' : ℚ) + 1) + 1 / ((d' : ℚ) ^ 2 + 1) + 1 / ((c' : ℚ) + 1) + 1 / ((c' : ℚ) * (d' : ℚ) + 1) + 1 / ((c' : ℚ) * (d' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) + 1) + 1 / ((b' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) * (d' : ℚ) ^ 2 + 1) + 1 / ((b' : ℚ) * (c' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((b' : ℚ) * (c' : ℚ) * (d' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) + 1) + 1 / ((a' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (d' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (c' : ℚ) * (d' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (d' : ℚ) ^ 2 + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) * (d' : ℚ) + 1) + 1 / ((a' : ℚ) * (b' : ℚ) * (c' : ℚ) * (d' : ℚ) ^ 2 + 1)) : ℚ) := by
  gcongr

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d) :
    ∑ d ∈ ((a * b * c * d ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) := by
  have oa := ha.one_lt
  have ob := hb.one_lt
  have oc := hc.one_lt
  have od := hd.one_lt
  have cab : a.Coprime b := (Nat.coprime_primes ha hb).2 nab
  have cac : a.Coprime c := (Nat.coprime_primes ha hc).2 nac
  have cad : a.Coprime d := (Nat.coprime_primes ha hd).2 nad
  have cbc : b.Coprime c := (Nat.coprime_primes hb hc).2 nbc
  have cbd : b.Coprime d := (Nat.coprime_primes hb hd).2 nbd
  have ccd : c.Coprime d := (Nat.coprime_primes hc hd).2 ncd
  rw [sum_div_mul (Nat.Coprime.pow_right 2 (Nat.Coprime.mul (Nat.Coprime.mul cad cbd) ccd)), sum_div_mul (Nat.Coprime.mul cac cbc), sum_div_mul cab]
  rw [ha.divisors, hb.divisors, hc.divisors, Nat.divisors_prime_pow hd 2]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega), Finset.sum_pair (show (1 : ℕ) ≠ d by omega)]
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

theorem P3_7 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 7) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 7 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_15 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 15) : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 := by
  have key : ∀ w, 4 ≤ w → w < 15 → w.Prime → w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_10 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 10) : v = 7 := by
  have key : ∀ w, 6 ≤ w → w < 10 → w.Prime → w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_153 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 153) : v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 := by
  have key : ∀ w, 6 ≤ w → w < 153 → w.Prime → w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_15 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 15) : v = 11 ∨ v = 13 := by
  have key : ∀ w, 8 ≤ w → w < 15 → w.Prime → w = 11 ∨ w = 13 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_38 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 38) : v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 := by
  have key : ∀ w, 8 ≤ w → w < 38 → w.Prime → w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_21 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 21) : v = 13 ∨ v = 17 ∨ v = 19 := by
  have key : ∀ w, 12 ≤ w → w < 21 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_18 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 18) : v = 17 := by
  have key : ∀ w, 14 ≤ w → w < 18 → w.Prime → w = 17 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (md : d % 2 = 1) (kd : c < d) (dad : a ≠ d) (dbd : b ≠ d) (dcd : c ≠ d) :
    ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) ≠ 1 := by
  rcases le_or_gt 7 a with h | h
  · exact ne_of_lt (lt_of_le_of_lt (anti a b c d 7 9 11 13  h (by omega) (by omega) (by omega)) (by norm_num ))
  · rcases P3_7 a ha (by omega) h with rfl | rfl
    · rcases le_or_gt 15 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 3 b c d 3 15 17 19 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P4_15 b hb (by omega) h with rfl | rfl | rfl | rfl
        · rcases le_or_gt 153 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 c d 3 5 153 155 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P6_153 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 5 7 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 11 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 13 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 17 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 19 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 23 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 29 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 31 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 37 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 41 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 43 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 47 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 53 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 59 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 61 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 67 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 71 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 5 73 d (by norm_num ))
            · rcases le_or_gt d 2123 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 79 2123 3 5 79 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 79 d 3 5 79 2124 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 940 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 83 940 3 5 83 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 83 d 3 5 83 941 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 539 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 89 539 3 5 89 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 89 d 3 5 89 540 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 362 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 97 362 3 5 97 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 97 d 3 5 97 363 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 316 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 101 316 3 5 101 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 101 d 3 5 101 317 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 299 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 103 299 3 5 103 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 103 d 3 5 103 300 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 270 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 107 270 3 5 107 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 107 d 3 5 107 271 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 258 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 109 258 3 5 109 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 109 d 3 5 109 259 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 238 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 113 238 3 5 113 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 113 d 3 5 113 239 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 194 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 127 194 3 5 127 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 127 d 3 5 127 195 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 185 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 131 185 3 5 131 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 131 d 3 5 131 186 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 175 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 137 175 3 5 137 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 137 d 3 5 137 176 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 172 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 139 172 3 5 139 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 139 d 3 5 139 173 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 159 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 149 159 3 5 149 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 149 d 3 5 149 160 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 156 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 5 151 156 3 5 151 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 5 151 d 3 5 151 157 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 38 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 c d 3 7 38 40 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P8_38 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ne_of_gt (lo3t1 3 7 11 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 13 d (by norm_num ))
            · exact ne_of_gt (lo3t1 3 7 17 d (by norm_num ))
            · rcases le_or_gt d 685 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 19 685 3 7 19 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 19 d 3 7 19 686 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 103 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 23 103 3 7 23 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 23 d 3 7 23 104 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 55 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 29 55 3 7 29 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 29 d 3 7 29 56 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 50 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 31 50 3 7 31 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 31 d 3 7 31 51 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 40 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 7 37 40 3 7 37 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 7 37 d 3 7 37 41 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 21 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 c d 3 11 21 23 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P12_21 c hc (by omega) h with rfl | rfl | rfl
            · rcases le_or_gt d 49 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 13 49 3 11 13 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 13 d 3 11 13 50 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 28 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 17 28 3 11 17 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 17 d 3 11 17 29 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 24 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 11 19 24 3 11 19 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 11 19 d 3 11 19 25 le_rfl le_rfl le_rfl h) (by norm_num ))
        · rcases le_or_gt 18 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 c d 3 13 18 20 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P14_18 c hc (by omega) h with rfl
            · rcases le_or_gt d 21 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 3 13 17 21 3 13 17 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 3 13 17 d 3 13 17 22 le_rfl le_rfl le_rfl h) (by norm_num ))
    · rcases le_or_gt 10 b with h | h
      · exact ne_of_lt (lt_of_le_of_lt (anti 5 b c d 5 10 12 14 le_rfl h (by omega) (by omega)) (by norm_num ))
      · rcases P6_10 b hb (by omega) h with rfl
        · rcases le_or_gt 15 c with h | h
          · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 c d 5 7 15 17 le_rfl le_rfl h (by omega)) (by norm_num ))
          · rcases P8_15 c hc (by omega) h with rfl | rfl
            · rcases le_or_gt d 23 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 11 23 5 7 11 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 11 d 5 7 11 24 le_rfl le_rfl le_rfl h) (by norm_num ))
            · rcases le_or_gt d 18 with h | h
              · exact ne_of_gt (lt_of_lt_of_le (by norm_num ) (anti 5 7 13 18 5 7 13 d le_rfl le_rfl le_rfl h))
              · exact ne_of_lt (lt_of_le_of_lt (anti 5 7 13 d 5 7 13 19 le_rfl le_rfl le_rfl h) (by norm_num ))

theorem pat (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (td : 2 < d) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d) (kb : a < b) (kc : b < c) (kd : c < d) (z : ℤ) :
    ∑ d ∈ ((a * b * c * d ^ 2 : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c d ha hb hc hd ta tb tc td nab nac nad nbc nbd ncd] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have md : d % 2 = 1 := Nat.odd_iff.mp (hd.odd_of_ne_two (by omega))
  have h0 : 0 < ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) := by
    positivity
  have h2' : ((1 / (1 + 1) + 1 / ((d : ℚ) + 1) + 1 / ((d : ℚ) ^ 2 + 1) + 1 / ((c : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) + 1) + 1 / ((c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((b : ℚ) * (c : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (d : ℚ) ^ 2 + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) + 1) + 1 / ((a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) ^ 2 + 1)) : ℚ) < 2 :=
    lt_of_le_of_lt (anti a b c d 3 5 7 9 (by omega) (by omega) (by omega) (by omega)) (by norm_num )
  have hne1 := c1 a b c d ha hb hc hd ma (by omega) mb kb nab mc kc nac nbc md kd nad nbd ncd
  rw [hz] at h0 h2' hne1
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2'
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne1 (by norm_num)
  omega

end OMA315770P114

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1

-- Odd n in the remaining hard case, outside the odd families proved in main.
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 2 * p * q * r) →
    (¬ ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
      n < (q ^ e + k) * (q ^ e - 1)) →
    Odd n →
    (¬ ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = p * q * r * s) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ 2 < r ∧ p ≠ r ∧ q ≠ r ∧
      n = p * q * r ^ 2) →
    (¬ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = a * b ^ 2 * c ^ 2 ∨ n = a ^ 2 * b * c ^ 2 ∨ n = a ^ 2 * b ^ 2 * c)) →
    (¬ ∃ a b c e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ e.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < e ∧
      (n = a ^ 2 * b * c * e ∨ n = a * b ^ 2 * c * e ∨ n = a * b * c ^ 2 * e ∨ n = a * b * c * e ^ 2)) →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

-- Even n in the remaining hard case, outside the even families proved in main.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 2 * p * q * r) →
    (¬ ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
      n < (q ^ e + k) * (q ^ e - 1)) →
    Even n →
    (¬ ∃ a p q : ℕ, 3 ≤ a ∧ p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 ^ a * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 4 * p * q * r) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 2 * p * q ^ 2) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 4 * p * q ^ 2) →
    (¬ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = 2 * a ^ 2 * b * c ∨ n = 2 * a * b ^ 2 * c ∨ n = 2 * a * b * c ^ 2)) →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R1.H2 := by
  intro h1 h2 n hn hcard h2pq h4pq h2pqr hcof z
  rcases Nat.even_or_odd n with hpar | hpar
  · skip
    by_cases e1 : ∃ a p q : ℕ, 3 ≤ a ∧ p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 ^ a * p * q
    · obtain ⟨a, p, q, ha, hp, hq, h3, hpq, rfl⟩ := e1
      exact OMA315770F1.not_int_of_two_pow_mul_prime_mul_prime a p q ha hp hq h3 hpq z
    by_cases e2 : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 4 * p * q * r
    · obtain ⟨p, q, r, hp, hq, hr, h2, hpq, hqr, rfl⟩ := e2
      exact OMA315770F3.not_int_of_four_mul_three_primes p q r hp hq hr h2 hpq hqr z
    by_cases e3 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 2 * p * q ^ 2
    · obtain ⟨p, q, hp, hq, tp, tq, hpq, rfl⟩ := e3
      exact OMA315770F4.not_int_of_two_mul_prime_mul_sq p q hp hq (by omega) (by omega) hpq z
    by_cases e4 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 4 * p * q ^ 2
    · obtain ⟨p, q, hp, hq, tp, tq, hpq, rfl⟩ := e4
      rw [show 4 * p * q ^ 2 = 4 * q ^ 2 * p by ring]
      exact OMA315770F8.not_int_of_four_mul_prime_mul_sq q p hq hp tq tp (Ne.symm hpq) z
    by_cases e5 : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = 2 * a ^ 2 * b * c ∨ n = 2 * a * b ^ 2 * c ∨ n = 2 * a * b * c ^ 2)
    · obtain ⟨a, b, c, ha, hb, hc, ta, kb, kc, h | h | h⟩ := e5
      · subst h
        exact OMA315770P7a.pat a b c ha hb hc ta (by omega) (by omega) (by omega) (by omega) (by omega) kb kc z
      · subst h
        exact OMA315770P7b.pat a b c ha hb hc ta (by omega) (by omega) (by omega) (by omega) (by omega) kb kc z
      · subst h
        exact OMA315770P7c.pat a b c ha hb hc ta (by omega) (by omega) (by omega) (by omega) (by omega) kb kc z
    exact h2 n hn hcard h2pq h4pq h2pqr hcof hpar e1 e2 e3 e4 e5 z
  · skip
    by_cases o1 : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = p * q * r * s
    · obtain ⟨p, q, r, s, hp, hq, hr, hs, h2, hpq, hqr, hrs, rfl⟩ := o1
      exact OMA315770F5.not_int_of_four_odd_primes p q r s hp hq hr hs h2 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hpq hqr hrs z
    by_cases o2 : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ 2 < r ∧ p ≠ r ∧ q ≠ r ∧
      n = p * q * r ^ 2
    · obtain ⟨p, q, r, hp, hq, hr, h2, hpq, h2r, hpr, hqr, rfl⟩ := o2
      rw [show p * q * r ^ 2 = r ^ 2 * p * q by ring]
      exact OMA315770F6.not_int_of_odd_two_primes_mul_sq r p q hr hp hq h2r h2 (by omega) (Ne.symm hpr)
        (Ne.symm hqr) (by omega) hpq z
    by_cases o3 : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = a * b ^ 2 * c ^ 2 ∨ n = a ^ 2 * b * c ^ 2 ∨ n = a ^ 2 * b ^ 2 * c)
    · obtain ⟨a, b, c, ha, hb, hc, ta, kb, kc, h | h | h⟩ := o3
      · subst h
        exact OMA315770P10a.pat a b c ha hb hc ta (by omega) (by omega) (by omega) (by omega) (by omega) kb kc z
      · subst h
        exact OMA315770P10b.pat a b c ha hb hc ta (by omega) (by omega) (by omega) (by omega) (by omega) kb kc z
      · subst h
        exact OMA315770P10c.pat a b c ha hb hc ta (by omega) (by omega) (by omega) (by omega) (by omega) kb kc z
    by_cases o4 : ∃ a b c e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ e.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < e ∧
      (n = a ^ 2 * b * c * e ∨ n = a * b ^ 2 * c * e ∨ n = a * b * c ^ 2 * e ∨ n = a * b * c * e ^ 2)
    · obtain ⟨a, b, c, e, ha, hb, hc, he, ta, kb, kc, ke, h | h | h | h⟩ := o4
      · subst h
        exact OMA315770P111.pat a b c e ha hb hc he ta (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) kb kc ke z
      · subst h
        exact OMA315770P112.pat a b c e ha hb hc he ta (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) kb kc ke z
      · subst h
        exact OMA315770P113.pat a b c e ha hb hc he ta (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) kb kc ke z
      · subst h
        exact OMA315770P114.pat a b c e ha hb hc he ta (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) kb kc ke z
    exact h1 n hn hcard h2pq h4pq h2pqr hcof hpar o1 o2 o3 o4 z

end OMA.R_mo_315770_R1_H2_R1_H2_R1
