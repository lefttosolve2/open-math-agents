import OMAStatements.S_mse_753593
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_753593.main := by
  intro a b ha hb n
  have hu0 : 0 < 1 + a / b := by positivity
  have hv0 : 0 < 1 + b / a := by positivity
  have hab1 : a / b * (b / a) = 1 := by rw [div_mul_div_comm, mul_comm b a, div_self (by positivity)]
  have e : (1 + a / b) * (1 + b / a) = 2 + a / b + b / a := by linear_combination hab1
  have h2 : 2 ≤ a / b + b / a := by
    rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - b)]
  have huv : (2 : ℝ) ^ 2 ≤ (1 + a / b) * (1 + b / a) := by rw [e]; linarith
  have h4 : ((2 : ℝ) ^ 2) ^ n ≤ ((1 + a / b) * (1 + b / a)) ^ n := pow_le_pow_left₀ (by norm_num) huv n
  have e2 : ((2 : ℝ) ^ 2) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [e2, mul_pow] at h4
  have hp : 0 ≤ (1 + a / b) ^ n := by positivity
  have hq : 0 ≤ (1 + b / a) ^ n := by positivity
  have hT : 0 ≤ (2 : ℝ) ^ n := by positivity
  rw [pow_succ]
  nlinarith [sq_nonneg ((1 + a / b) ^ n - (1 + b / a) ^ n)]
