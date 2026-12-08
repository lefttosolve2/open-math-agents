import OMAReductions.R_oeis_a225053_R1

-- Step oeis-a225053.R1.H2: e^e^e is not an integer.
-- Credit: @GoodBadBitcoin
-- e^e^e = 3814279.104..., so it is enough to show 3814279 < e^e^e < 3814280.
-- From Mathlib's bounds 2.7182818283 < e < 2.7182818286 and e^e = e^2 * exp (e - 2), with the
-- exponential series to 14 terms: 15.154262236 < e^e < 15.154262247. Then
-- e^e^e = e^15 * exp (e^e - 15), with the series to 9 terms, gives 3814279.08 < e^e^e < 3814279.13.

open Real OMA.S_oeis_a225053

namespace OMA.Tower

theorem ee_lower : (15.154262236 : ℝ) < exp (exp 1) := by
  have e1 := exp_one_gt_d9
  have h : exp ((1 : ℝ) + 1 + 0.7182818283) < exp (exp 1) := exp_lt_exp.mpr (by linarith)
  rw [exp_add, exp_add] at h
  have s : (2.05090637236 : ℝ) ≤ exp 0.7182818283 := by
    have := sum_le_exp_of_nonneg (x := (0.7182818283 : ℝ)) (by norm_num) 14
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  have a : (2.7182818283 : ℝ) * 2.7182818283 < exp 1 * exp 1 := by nlinarith
  calc (15.154262236 : ℝ) < 2.7182818283 * 2.7182818283 * 2.05090637236 := by norm_num
    _ ≤ 2.7182818283 * 2.7182818283 * exp 0.7182818283 :=
      mul_le_mul_of_nonneg_left s (by norm_num)
    _ < exp 1 * exp 1 * exp 0.7182818283 := mul_lt_mul_of_pos_right a (exp_pos _)
    _ < exp (exp 1) := h

theorem ee_upper : exp (exp 1) < (15.154262247 : ℝ) := by
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  have h : exp (exp 1) < exp ((1 : ℝ) + 1 + 0.7182818286) := exp_lt_exp.mpr (by linarith)
  rw [exp_add, exp_add] at h
  have s : exp 0.7182818286 ≤ (2.05090637299 : ℝ) := by
    have := exp_bound' (x := (0.7182818286 : ℝ)) (by norm_num) (by norm_num) (n := 14) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  have a : exp 1 * exp 1 < (2.7182818286 : ℝ) * 2.7182818286 := by nlinarith
  calc exp (exp 1) < exp 1 * exp 1 * exp 0.7182818286 := h
    _ < 2.7182818286 * 2.7182818286 * exp 0.7182818286 := mul_lt_mul_of_pos_right a (exp_pos _)
    _ ≤ 2.7182818286 * 2.7182818286 * 2.05090637299 := mul_le_mul_of_nonneg_left s (by norm_num)
    _ < 15.154262247 := by norm_num

theorem exp15 : exp (15 : ℝ) = exp 1 ^ 15 := by
  rw [← exp_nat_mul]
  norm_num

theorem eee_lower : (3814279 : ℝ) < exp (exp (exp 1)) := by
  have e1 := exp_one_gt_d9
  have h : exp ((15 : ℝ) + 0.154262236) < exp (exp (exp 1)) :=
    exp_lt_exp.mpr (by linarith [ee_lower])
  rw [exp_add, exp15] at h
  have s : (1.1667968227 : ℝ) ≤ exp 0.154262236 := by
    have := sum_le_exp_of_nonneg (x := (0.154262236 : ℝ)) (by norm_num) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  have a : (2.7182818283 : ℝ) ^ 15 < exp 1 ^ 15 := pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
  calc (3814279 : ℝ) < 2.7182818283 ^ 15 * 1.1667968227 := by norm_num
    _ ≤ 2.7182818283 ^ 15 * exp 0.154262236 := mul_le_mul_of_nonneg_left s (by norm_num)
    _ < exp 1 ^ 15 * exp 0.154262236 := mul_lt_mul_of_pos_right a (exp_pos _)
    _ < exp (exp (exp 1)) := h

theorem eee_upper : exp (exp (exp 1)) < (3814280 : ℝ) := by
  have e2 := exp_one_lt_d9
  have h : exp (exp (exp 1)) < exp ((15 : ℝ) + 0.154262247) :=
    exp_lt_exp.mpr (by linarith [ee_upper])
  rw [exp_add, exp15] at h
  have s : exp 0.154262247 ≤ (1.1667968357 : ℝ) := by
    have := exp_bound' (x := (0.154262247 : ℝ)) (by norm_num) (by norm_num) (n := 9) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  have a : exp 1 ^ 15 < (2.7182818286 : ℝ) ^ 15 :=
    pow_lt_pow_left₀ e2 (exp_pos _).le (by norm_num)
  calc exp (exp (exp 1)) < exp 1 ^ 15 * exp 0.154262247 := h
    _ < 2.7182818286 ^ 15 * exp 0.154262247 := mul_lt_mul_of_pos_right a (exp_pos _)
    _ ≤ 2.7182818286 ^ 15 * 1.1667968357 := mul_le_mul_of_nonneg_left s (by norm_num)
    _ < 3814280 := by norm_num

end OMA.Tower

theorem OMA.solution : OMA.R_oeis_a225053_R1.H2 := by
  intro z
  have t3 : tower 3 = exp (exp (exp 1)) := by simp [tower]
  rw [t3]
  intro h
  have h2 : ((3814279 : ℤ) : ℝ) < z := by rw [← h]; exact_mod_cast OMA.Tower.eee_lower
  have h3 : (z : ℝ) < ((3814280 : ℤ) : ℝ) := by rw [← h]; exact_mod_cast OMA.Tower.eee_upper
  have := Int.cast_lt.mp h2
  have := Int.cast_lt.mp h3
  omega
