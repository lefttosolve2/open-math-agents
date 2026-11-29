import OMAReductions.R_mse_5049175_R1_H2_R1

/-!
# Common factors with the second and third Faulhaber polynomials

The mixed-parity cases are controlled by the roots at `0`, `-1`, and `-1/2`.
Even Bernoulli numbers are nonzero, and even Bernoulli polynomials have
different values at zero and one half. Both facts follow from the cosine series.
-/

namespace OMA.FaulhaberSmallIndex

open Polynomial OMA.S_mse_5049175

private lemma nat_mul_C (a : ℕ) (b c : ℚ) (h : (a : ℚ) * b = c) :
    (a : ℚ[X]) * C b = C c := by
  rw [← C_eq_natCast, ← C_mul, h]

private lemma nat_mul_C_nat (a : ℕ) (b : ℚ) (c : ℕ) (h : (a : ℚ) * b = (c : ℚ)) :
    (a : ℚ[X]) * C b = (c : ℚ[X]) := by
  rw [← C_eq_natCast, ← C_mul, h, C_eq_natCast]

private lemma bernoulli_two_poly : Polynomial.bernoulli 2 = X ^ 2 - X + C (1 / 6 : ℚ) := by
  have h := Polynomial.bernoulli_eq_sub_sum 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Polynomial.bernoulli_zero, Polynomial.bernoulli_one] at h
  have hchoose0 : Nat.choose 3 0 = 1 := by decide
  have hchoose1 : Nat.choose 3 1 = 3 := by decide
  rw [hchoose0, hchoose1, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at h
  have h3 : (3 : ℚ[X]) * Polynomial.bernoulli 2 = (3 : ℚ[X]) * (X ^ 2 - X + C (1 / 6 : ℚ)) := by
    have h' : (3 : ℚ[X]) * Polynomial.bernoulli 2 =
        (3 : ℚ[X]) * X ^ 2 - ((1 : ℚ[X]) + (3 : ℚ[X]) * (X - C (2⁻¹ : ℚ))) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (2 : ℚ[X]) + 1 = 3 by norm_num,
        one_mul] using h
    rw [h']
    have hC1 : (3 : ℚ[X]) * C (1 / 6 : ℚ) = C (1 / 2 : ℚ) := nat_mul_C 3 (1 / 6) (1 / 2) (by norm_num)
    have hC2 : (3 : ℚ[X]) * C (2⁻¹ : ℚ) = C (3 / 2 : ℚ) := nat_mul_C 3 (2⁻¹) (3 / 2) (by norm_num)
    have hC3 : (1 : ℚ[X]) - C (3 / 2 : ℚ) = -C (1 / 2 : ℚ) := by
      rw [← map_one C, ← C_sub, ← C_neg]; norm_num
    linear_combination hC2 - hC1 - hC3
  exact mul_left_cancel₀ (by norm_num : (3 : ℚ[X]) ≠ 0) h3

private lemma bernoulli_three_poly :
    Polynomial.bernoulli 3 = X ^ 3 - C (3 / 2 : ℚ) * X ^ 2 + C (1 / 2 : ℚ) * X := by
  have h := Polynomial.bernoulli_eq_sub_sum 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Polynomial.bernoulli_zero, Polynomial.bernoulli_one, bernoulli_two_poly] at h
  have hchoose0 : Nat.choose 4 0 = 1 := by decide
  have hchoose1 : Nat.choose 4 1 = 4 := by decide
  have hchoose2 : Nat.choose 4 2 = 6 := by decide
  rw [hchoose0, hchoose1, hchoose2, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
    nsmul_eq_mul] at h
  have h4 : (4 : ℚ[X]) * Polynomial.bernoulli 3 =
      (4 : ℚ[X]) * (X ^ 3 - C (3 / 2 : ℚ) * X ^ 2 + C (1 / 2 : ℚ) * X) := by
    have h' : (4 : ℚ[X]) * Polynomial.bernoulli 3 =
        (4 : ℚ[X]) * X ^ 3 - ((1 : ℚ[X]) + (4 : ℚ[X]) * (X - C (2⁻¹ : ℚ)) +
          (6 : ℚ[X]) * (X ^ 2 - X + C (1 / 6 : ℚ))) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (3 : ℚ[X]) + 1 = 4 by norm_num,
        one_mul] using h
    rw [h']
    have hC1 : (4 : ℚ[X]) * C (2⁻¹ : ℚ) = 2 := nat_mul_C_nat 4 (2⁻¹) 2 (by norm_num)
    have hC2 : (6 : ℚ[X]) * C (1 / 6 : ℚ) = 1 := nat_mul_C_nat 6 (1 / 6) 1 (by norm_num)
    have hC3 : (4 : ℚ[X]) * C (3 / 2 : ℚ) = 6 := nat_mul_C_nat 4 (3 / 2) 6 (by norm_num)
    have hC4 : (4 : ℚ[X]) * C (1 / 2 : ℚ) = 2 := nat_mul_C_nat 4 (1 / 2) 2 (by norm_num)
    linear_combination hC1 - hC2 + hC3 * X ^ 2 - hC4 * X
  exact mul_left_cancel₀ (by norm_num : (4 : ℚ[X]) ≠ 0) h4

private lemma bernoulli_four_poly :
    Polynomial.bernoulli 4 = X ^ 4 - 2 * X ^ 3 + X ^ 2 - C (1 / 30 : ℚ) := by
  have h := Polynomial.bernoulli_eq_sub_sum 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Polynomial.bernoulli_zero, Polynomial.bernoulli_one,
    bernoulli_two_poly, bernoulli_three_poly] at h
  have hchoose0 : Nat.choose 5 0 = 1 := by decide
  have hchoose1 : Nat.choose 5 1 = 5 := by decide
  have hchoose2 : Nat.choose 5 2 = 10 := by decide
  have hchoose3 : Nat.choose 5 3 = 10 := by decide
  rw [hchoose0, hchoose1, hchoose2, hchoose3, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at h
  have h5 : (5 : ℚ[X]) * Polynomial.bernoulli 4 =
      (5 : ℚ[X]) * (X ^ 4 - 2 * X ^ 3 + X ^ 2 - C (1 / 30 : ℚ)) := by
    have h' : (5 : ℚ[X]) * Polynomial.bernoulli 4 =
        (5 : ℚ[X]) * X ^ 4 - ((1 : ℚ[X]) + (5 : ℚ[X]) * (X - C (2⁻¹ : ℚ)) +
          (10 : ℚ[X]) * (X ^ 2 - X + C (1 / 6 : ℚ)) +
          (10 : ℚ[X]) * (X ^ 3 - C (3 / 2 : ℚ) * X ^ 2 + C (1 / 2 : ℚ) * X)) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (4 : ℚ[X]) + 1 = 5 by norm_num,
        one_mul] using h
    rw [h']
    have hC1 : (5 : ℚ[X]) * C (2⁻¹ : ℚ) = C (5 / 2 : ℚ) := nat_mul_C 5 (2⁻¹) (5 / 2) (by norm_num)
    have hC2 : (10 : ℚ[X]) * C (1 / 6 : ℚ) = C (5 / 3 : ℚ) := nat_mul_C 10 (1 / 6) (5 / 3) (by norm_num)
    have hC3 : (10 : ℚ[X]) * C (3 / 2 : ℚ) = 15 := nat_mul_C_nat 10 (3 / 2) 15 (by norm_num)
    have hC4 : (10 : ℚ[X]) * C (1 / 2 : ℚ) = 5 := nat_mul_C_nat 10 (1 / 2) 5 (by norm_num)
    have hC5 : (5 : ℚ[X]) * C (1 / 30 : ℚ) = C (1 / 6 : ℚ) := nat_mul_C 5 (1 / 30) (1 / 6) (by norm_num)
    have hC6 : (1 : ℚ[X]) - C (5 / 2 : ℚ) + C (5 / 3 : ℚ) = C (1 / 6 : ℚ) := by
      rw [← map_one C, ← C_sub, ← C_add]; norm_num
    linear_combination hC1 - hC2 + hC3 * X ^ 2 - hC4 * X + hC5 - hC6
  exact mul_left_cancel₀ (by norm_num : (5 : ℚ[X]) ≠ 0) h5

private lemma f_one_eq : f 1 = C (1 / 2 : ℚ) * (X * (X + 1)) := by
  unfold f
  rw [bernoulli_two_poly]
  simp only [Nat.cast_one, show (1 : ℚ) + 1 = 2 by norm_num, smul_eq_C_mul]
  simp [sub_comp, add_comp, pow_comp, X_comp, C_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  ring

private lemma f_two_eq : f 2 = C (1 / 6 : ℚ) * (X * (X + 1) * (2 * X + 1)) := by
  have h6 : (6 : ℚ[X]) * f 2 = (6 : ℚ[X]) * (C (1 / 6 : ℚ) * (X * (X + 1) * (2 * X + 1))) := by
    unfold f
    rw [bernoulli_three_poly]
    simp only [Nat.cast_ofNat, show (2 : ℚ) + 1 = 3 by norm_num, smul_eq_C_mul]
    simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp, eval_add, eval_sub, eval_mul,
      eval_pow, eval_X, eval_C]
    have h0 : (0 : ℚ) ^ 3 - 3 / 2 * 0 ^ 2 + 1 / 2 * 0 = 0 := by norm_num
    rw [h0, map_zero, sub_zero, ← mul_assoc, ← mul_assoc]
    have h63 : (6 : ℚ[X]) * C (1 / 3 : ℚ) = 2 := nat_mul_C_nat 6 (1 / 3) 2 (by norm_num)
    have h66 : (6 : ℚ[X]) * C (1 / 6 : ℚ) = 1 := nat_mul_C_nat 6 (1 / 6) 1 (by norm_num)
    have h23 : (2 : ℚ[X]) * C (3 / 2 : ℚ) = 3 := nat_mul_C_nat 2 (3 / 2) 3 (by norm_num)
    have h22 : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := nat_mul_C_nat 2 (1 / 2) 1 (by norm_num)
    rw [h63, h66, one_mul]
    linear_combination -(X + 1) ^ 2 * h23 + (X + 1) * h22
  exact mul_left_cancel₀ (by norm_num : (6 : ℚ[X]) ≠ 0) h6

private lemma f_three_eq : f 3 = C (1 / 4 : ℚ) * (X ^ 2 * (X + 1) ^ 2) := by
  unfold f
  rw [bernoulli_four_poly]
  simp only [Nat.cast_ofNat, show (3 : ℚ) + 1 = 4 by norm_num, smul_eq_C_mul]
  simp [sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp, eval_add, eval_sub, eval_mul,
    eval_pow, eval_X, eval_C]
  ring
private lemma derivative_f (n : ℕ) :
    Polynomial.derivative (f n) = (Polynomial.bernoulli n).comp (X + 1) := by
  unfold f
  rw [derivative_smul, derivative_sub, derivative_C, sub_zero, derivative_comp,
    Polynomial.derivative_bernoulli_add_one, derivative_add, derivative_X, derivative_one,
    add_zero, one_mul, mul_comp]
  have hC : ((n : ℚ[X]) + 1).comp (X + 1) = C ((n : ℚ) + 1) := by
    rw [show (n : ℚ[X]) + 1 = C ((n : ℚ) + 1) by simp, C_comp]
  rw [hC, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, map_one, one_mul]

private theorem bernoulli_even_ne_zero {k : ℕ} (hk : k ≠ 0) : _root_.bernoulli (2 * k) ≠ 0 := by
  have hs := hasSum_one_div_nat_pow_mul_cos hk (x := 0) (by norm_num)
  simp only [mul_zero, Real.cos_zero, mul_one] at hs
  have hp := hs.summable.tsum_pos (fun n => by positivity) 1 (by norm_num)
  intro h
  rw [hs.tsum_eq, eval_zero_map, Polynomial.bernoulli_eval_zero, h, map_zero, mul_zero] at hp
  exact (lt_irrefl _) hp

private theorem bernoulli_even_half_ne_zero_value {k : ℕ} (hk : k ≠ 0) :
    (Polynomial.bernoulli (2 * k)).eval (1 / 2) ≠ (Polynomial.bernoulli (2 * k)).eval 0 := by
  have hzero := hasSum_one_div_nat_pow_mul_cos hk (x := 0) (by norm_num)
  have hhalf := hasSum_one_div_nat_pow_mul_cos hk (x := 1 / 2) (by norm_num)
  simp only [mul_zero, Real.cos_zero, mul_one] at hzero
  have hlt := hasSum_lt (i := 1)
    (fun n => mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))
    (by
      norm_num only [Nat.cast_one, one_pow, div_one, mul_one]
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      norm_num) hhalf hzero
  intro h
  have hcast : (algebraMap ℚ ℝ) (1 / 2 : ℚ) = (1 / 2 : ℝ) := by norm_num
  have hval : ((Polynomial.bernoulli (2 * k)).map (algebraMap ℚ ℝ)).eval (1 / 2) =
      ((Polynomial.bernoulli (2 * k)).map (algebraMap ℚ ℝ)).eval 0 := by
    rw [← hcast, eval_map_apply, eval_zero_map, h]
  rw [hval] at hlt
  exact (lt_irrefl _) hlt

private theorem derivative_even_values {n : ℕ} (hn : 1 < n) (he : Even n) :
    (derivative (f n)).eval 0 ≠ 0 ∧ (derivative (f n)).eval (-1) ≠ 0 := by
  obtain ⟨k, hk⟩ := he
  have hne : k ≠ 0 := by omega
  have hval : _root_.bernoulli n ≠ 0 := by
    rw [show n = 2 * k by omega]
    exact bernoulli_even_ne_zero hne
  constructor
  · rw [derivative_f, eval_comp, eval_add, eval_X, eval_one, zero_add, Polynomial.bernoulli_eval_one,
      ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    exact hval
  · rw [derivative_f, eval_comp, eval_add, eval_X, eval_one, neg_add_cancel,
      Polynomial.bernoulli_eval_zero]
    exact hval

private theorem odd_eval_half {n : ℕ} (ho : Odd n) : (f n).eval (-1 / 2) ≠ 0 := by
  obtain ⟨k, hk⟩ := ho
  have hn : n + 1 = 2 * (k + 1) := by omega
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C,
    show (-1 / 2 : ℚ) + 1 = 1 / 2 by norm_num, hn, smul_eq_mul]
  exact mul_ne_zero (by positivity)
    (sub_ne_zero.mpr (bernoulli_even_half_ne_zero_value (by omega)))

private theorem gcd_linear_dvd_one {p : ℚ[X]} {a : ℚ} (h : p.eval a ≠ 0) :
    gcd p (X - C a) ∣ 1 := by
  have hpr := (irreducible_X_sub_C a).prime
  have hd : gcd p (X - C a) ∣ (X - C a) ^ 1 := by simpa using gcd_dvd_right p (X - C a)
  obtain ⟨i, hi, ha⟩ := (dvd_prime_pow hpr 1).mp hd
  have hi0 : i = 0 := by
    by_contra hne
    have hi1 : i = 1 := by omega
    rw [hi1, pow_one] at ha
    exact h (Polynomial.dvd_iff_isRoot.mp (ha.dvd'.trans (gcd_dvd_left _ _)))
  simpa [hi0] using ha.dvd

private theorem gcd_square_linear_dvd {p : ℚ[X]} {a : ℚ} (h : p.derivative.eval a ≠ 0) :
    gcd p ((X - C a) ^ 2) ∣ X - C a := by
  obtain ⟨i, hi, ha⟩ := (dvd_prime_pow (irreducible_X_sub_C a).prime 2).mp
    (gcd_dvd_right p ((X - C a) ^ 2))
  have hi1 : i ≤ 1 := by
    by_contra hne
    have hi2 : i = 2 := by omega
    rw [hi2] at ha
    have hd := pow_sub_one_dvd_derivative_of_pow_dvd (ha.dvd'.trans (gcd_dvd_left _ _))
    have hd' : X - C a ∣ p.derivative := by simpa using hd
    exact h (Polynomial.dvd_iff_isRoot.mp hd')
  exact ha.dvd.trans (by simpa using pow_dvd_pow (X - C a) hi1)

private theorem leading_two : f 2 ∣ X * (X + 1) * (X - C (-1 / 2 : ℚ)) := by
  have htwo : (2 : ℚ[X]) = C (2 : ℚ) := by
    exact (C_eq_natCast (R := ℚ) 2).symm
  have hc : (2 : ℚ[X]) * C (-1 / 2 : ℚ) = -1 := by
    rw [htwo, ← C_mul]
    norm_num
  have hL : (2 : ℚ[X]) * (X - C (-1 / 2 : ℚ)) = 2 * X + 1 := by
    rw [mul_sub, hc, sub_neg_eq_add]
  have hCL : C (1 / 6 : ℚ) * (2 : ℚ[X]) = C (1 / 3 : ℚ) := by
    rw [htwo, ← C_mul]
    norm_num
  have hEq : f 2 = C (1 / 3 : ℚ) * (X * (X + 1) * (X - C (-1 / 2 : ℚ))) := by
    rw [f_two_eq, ← hL, ← hCL]
    ring
  rw [hEq]
  refine ⟨C (3 : ℚ), ?_⟩
  have hu : C (1 / 3 : ℚ) * C (3 : ℚ) = (1 : ℚ[X]) := by rw [← C_mul]; norm_num
  calc _ = (C (1 / 3 : ℚ) * C (3 : ℚ)) * (X * (X + 1) * (X - C (-1 / 2 : ℚ))) := by rw [hu, one_mul]
    _ = _ := by ring

private theorem f_one_dvd_right (p : ℚ[X]) (h : p ∣ X * (X + 1)) : p ∣ f 1 := by
  rw [f_one_eq]
  exact dvd_mul_of_dvd_right h _

private theorem mixed_two {n : ℕ} (ho : Odd n) : gcd (f n) (f 2) ∣ f 1 := by
  apply f_one_dvd_right
  have hd : gcd (f n) (f 2) ∣ gcd (f n) (X * (X + 1) * (X - C (-1 / 2 : ℚ))) :=
    dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right _ _).trans leading_two)
  apply hd.trans ((gcd_mul_dvd_mul_gcd (f n) (X * (X + 1)) (X - C (-1 / 2 : ℚ))).trans ?_)
  have hg := gcd_linear_dvd_one (odd_eval_half ho)
  simpa only [mul_one] using mul_dvd_mul (gcd_dvd_right (f n) (X * (X + 1))) hg

private theorem mixed_three {n : ℕ} (hn : 1 < n) (he : Even n) : gcd (f n) (f 3) ∣ f 1 := by
  apply f_one_dvd_right
  have hf3 : f 3 ∣ X ^ 2 * (X + 1) ^ 2 := by
    rw [f_three_eq]
    refine ⟨C (4 : ℚ), ?_⟩
    have hu : C (1 / 4 : ℚ) * C (4 : ℚ) = (1 : ℚ[X]) := by rw [← C_mul]; norm_num
    calc _ = (C (1 / 4 : ℚ) * C (4 : ℚ)) * (X ^ 2 * (X + 1) ^ 2) := by rw [hu, one_mul]
      _ = _ := by ring
  have hd : gcd (f n) (f 3) ∣ gcd (f n) (X ^ 2 * (X + 1) ^ 2) :=
    dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right _ _).trans hf3)
  obtain ⟨hzero, hone⟩ := derivative_even_values hn he
  have hX : gcd (f n) (X ^ 2) ∣ X := by simpa using gcd_square_linear_dvd hzero
  have hX1 : gcd (f n) ((X + 1) ^ 2) ∣ X + 1 := by simpa using gcd_square_linear_dvd hone
  exact hd.trans ((gcd_mul_dvd_mul_gcd (f n) (X ^ 2) ((X + 1) ^ 2)).trans (mul_dvd_mul hX hX1))

private theorem small_left (n m : ℕ) (hn : 1 < n) (hm : 1 < m) (hs : n ≤ 3) :
    gcd (f n) (f m) ∣
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1) := by
  interval_cases n
  · rcases Nat.even_or_odd m with he | ho
    · simpa [show ¬ Odd (2 : ℕ) by decide, show Even (2 : ℕ) by decide, he] using
        (gcd_dvd_left (f 2) (f m))
    · simpa [show ¬ Odd (2 : ℕ) by decide, show ¬ Even m from Nat.not_even_iff_odd.mpr ho] using
        (gcd_comm' (f 2) (f m)).dvd.trans (mixed_two ho)
  · rcases Nat.even_or_odd m with he | ho
    · simpa [show ¬ Even (3 : ℕ) by decide, show ¬ Odd m from Nat.not_odd_iff_even.mpr he] using
        (gcd_comm' (f 3) (f m)).dvd.trans (mixed_three hm he)
    · simpa [show Odd (3 : ℕ) by decide, ho] using (gcd_dvd_left (f 3) (f m))

theorem small (n m : ℕ) (hn : 1 < n) (hm : 1 < m) (hs : min n m ≤ 3) :
    gcd (f n) (f m) ∣
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1) := by
  by_cases hn3 : n ≤ 3
  · exact small_left n m hn hm hn3
  · have hm3 : m ≤ 3 := by omega
    exact (gcd_comm' (f n) (f m)).dvd.trans (by
      simpa only [and_comm] using small_left m n hm hn hm3)

end OMA.FaulhaberSmallIndex

theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R1.H1 := OMA.FaulhaberSmallIndex.small
